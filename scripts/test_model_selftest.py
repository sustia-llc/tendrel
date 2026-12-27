#!/usr/bin/env python3
"""Unit tests for model_selftest (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import itertools
import os
import signal
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model_selftest as ms  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_script, tree_bytes  # noqa: E402
from test_probe_selftest import GEN_ROOT_SOURCE, model_root  # noqa: E402

LIB = "Demo"
GEN = "DemoGen"
MODULE = "DemoGen.ModelSelfTest"
IMPORT = "public import DemoGen.ModelSelfTest\n"
CACHE_CHECK = ["build", "--no-build", "Mathlib"]
BUILD = ["build", "DemoGen", "Demo"]
BUILD_CHECK = ["build", "--no-build", "DemoGen", "Demo", "DemoLint"]
PROBE = ["env", "lean"]
CALLS = [CACHE_CHECK, BUILD, BUILD_CHECK, PROBE, BUILD]
OK = "model_selftest: ok (4 one-type plants reported, 1 control kept)\n"
NO_FORMC = "planted with the value `Classical.arbitrary _`, expected a `FORMC` row of the probe, and it printed none"
NO_SAME = "planted with one type, expected a `SAME` row of the probe, and it printed none"
ONE_SAME = "planted with two types, expected no `SAME` row of the probe, and it printed one"
RECORDED = """\
DECL\talloc.collections.TryReserveError.noConfusionType\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.mk.sizeOf_spec\tDemoModelGen.TypesExternal\ttrue
DECL\talloc.collections.TryReserveError.rec\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.recOn\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.noConfusion\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError._sizeOf_1\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.ctorIdx\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError._sizeOf_inst\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.mk._flat_ctor\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.casesOn\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.collections.TryReserveError.mk\tDemoModelGen.TypesExternal\tfalse
DECL\talloc.vec.Vec.try_reserve_exact._proof_1\tDemoModelGen.FunsExternal\ttrue
DECL\tcore.option.Option.map.match_1\tDemoModelGen.FunsExternal\tfalse
DECL\talloc.vec.Vec.try_reserve_exact\tDemoModelGen.FunsExternal\tfalse
FORMC\talloc.vec.Vec.try_reserve_exact
DECL\tcore.option.Option.map\tDemoModelGen.FunsExternal\tfalse
DECL\tlean_bridge_fixture.double\tDemoModelGen.Funs\tfalse
DECL\tlean_bridge_fixture.reserve_then\tDemoModelGen.Funs\tfalse
DECL\tlean_bridge_fixture.one\tDemoModelGen.Funs\tfalse
DECL\tDemoModelGen.ModelSelfTest.same\tDemoModelGen.ModelSelfTest\tfalse
FORMC\tDemoModelGen.ModelSelfTest.same
DECL\tDemoModelGen.ModelSelfTest.other._proof_1\tDemoModelGen.ModelSelfTest\ttrue
DECL\tDemoModelGen.ModelSelfTest.other\tDemoModelGen.ModelSelfTest\tfalse
FORMC\tDemoModelGen.ModelSelfTest.other
DECL\tDemoModelGen.ModelSelfTest.renamed\tDemoModelGen.ModelSelfTest\tfalse
FORMC\tDemoModelGen.ModelSelfTest.renamed
DECL\tDemoModelGen.ModelSelfTest.poly\tDemoModelGen.ModelSelfTest\tfalse
FORMC\tDemoModelGen.ModelSelfTest.poly
DECL\tDemoModelGen.ModelSelfTest.explicit._proof_1\tDemoModelGen.ModelSelfTest\ttrue
DECL\tDemoModelGen.ModelSelfTest.explicit\tDemoModelGen.ModelSelfTest\tfalse
FORMC\tDemoModelGen.ModelSelfTest.explicit
DECL\tDemoModelGen.ModelSelfTest.poly._proof_1\tDemoModelGen.ModelSelfTest\ttrue
DECL\tDemoModelGen.ModelSelfTest.same._proof_1\tDemoModelGen.ModelSelfTest\ttrue
DECL\tDemoModel.double_spec\tDemoModel\ttrue
DECL\tDemoModel.HReserve\tDemoModel\tfalse
DECL\tDemoModel.hreserve_model\tDemoModel\ttrue
DECL\tDemoModel.reserve_then_spec\tDemoModel\ttrue
DECL\tDemoModel.add_self\tDemoModel\ttrue
DECL\tDemoModel.one_spec\tDemoModel\ttrue
SAME\tDemoModelGen.ModelSelfTest.same\tDemoModelGen.ModelSelfTest.renamed
SAME\tDemoModelGen.ModelSelfTest.same\tDemoModelGen.ModelSelfTest.poly
SAME\tDemoModelGen.ModelSelfTest.same\tDemoModelGen.ModelSelfTest.explicit
SAME\tDemoModelGen.ModelSelfTest.renamed\tDemoModelGen.ModelSelfTest.poly
SAME\tDemoModelGen.ModelSelfTest.renamed\tDemoModelGen.ModelSelfTest.explicit
SAME\tDemoModelGen.ModelSelfTest.poly\tDemoModelGen.ModelSelfTest.explicit
DONE\t34\t6
"""
OUTPUT = RECORDED.replace("DemoModel", "Demo")
PAIRS = list(itertools.combinations(("same", "renamed", "explicit", "poly"), 2))


def plant(name: str) -> str:
    """The name of the plant `name` of the module `DemoGen.ModelSelfTest`."""
    return f"{MODULE}.{name}"


def without(output: str, *lines: str) -> str:
    """`output` without each line of `lines`, which it holds one time each."""
    for line in lines:
        assert output.count(f"{line}\n") == 1, line
        output = output.replace(f"{line}\n", "")
    return output


class FakeLake:
    """A `run_lake` that records each call, without the path of the probe, the text of each probe and the tree
    of the Lake project at each call. Call `k` exits with `codes[k]`, or with 0, and raises `errors[k]` when
    it holds one; a probe run gives `stdout`."""

    def __init__(self, stdout: str = OUTPUT, codes: dict[int, int] | None = None, errors: dict[int, BaseException] | None = None) -> None:
        self.stdout, self.codes, self.errors = stdout, codes or {}, errors or {}
        self.calls: list[list[str]] = []
        self.probes: list[str] = []
        self.trees: list[dict[str, bytes | None]] = []
        self.folders: list[Path] = []

    def __call__(self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        index = len(self.calls)
        probe = args[0] == "env"
        self.calls.append(args[:-1] if probe else args)
        self.folders.append(lean_dir)
        self.trees.append(tree_bytes(lean_dir))
        if index in self.errors:
            raise self.errors[index]
        if probe:
            self.probes.append(Path(args[2]).read_text(encoding="utf-8"))
        code = self.codes.get(index, 0)
        return subprocess.CompletedProcess(["lake", *args], code, self.stdout if probe else "out", "err" if code else "")


def ran(root: Path, lake: FakeLake, barred: Path | None = None, link: bool = False) -> tuple[list[str], list[list[str]], bool]:
    """`ms.run(root)` with `pa.run_lake` = `lake`: the problems with the path of `root` and a `/` left out, the
    lake calls, and whether the tree afterwards is the tree of before. With `barred`, the run is inside
    `denied(barred, link=link)`."""
    before = tree_bytes(root)
    with mock.patch.object(ms.pa, "run_lake", lake), contextlib.nullcontext() if barred is None else denied(barred, link=link):
        found = ms.run(root)
    return [line.replace(f"{root}/", "") for line in found], lake.calls, tree_bytes(root) == before


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `ms.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = ms.main(argv)
    return code, out.getvalue(), err.getvalue()


class Fixture(unittest.TestCase):
    def test_fixture_holds_the_five_definitions_of_the_value_classical_arbitrary_in_the_namespace_of_the_module(self) -> None:
        body = "".join(
            f"noncomputable def {name} : {kind} :=\n  Classical.arbitrary _\n\n"
            for name, kind in (
                ("same", "∀ {α : Type}, α → Bool → Option (Bool × α)"),
                ("renamed", "∀ {β : Type}, β → Bool → Option (Bool × β)"),
                ("explicit", "∀ (α : Type), α → Bool → Option (Bool × α)"),
                ("poly", "∀ {α : Type _}, α → Bool → Option (Bool × α)"),
                ("other", "∀ {α : Type}, α → Bool → Option (α × Bool)"),
            )
        )
        expected = (
            "module\n\npublic import Mathlib.Basic.Nonempty\n\n@[expose] public section\n\n"
            f"namespace @L@Gen.ModelSelfTest\n\n{body}end @L@Gen.ModelSelfTest\n\nend\n"
        )
        self.assertEqual(ms.FIXTURE, expected, f"expected {expected!r}, observed {ms.FIXTURE!r}")
        names = (ms.ONE_TYPE, ms.CONTROL, ms.MODULE, ms.IMPORT)
        wanted = (("same", "renamed", "explicit", "poly"), "other", "ModelSelfTest", "public import @L@Gen.ModelSelfTest\n")
        self.assertEqual(names, wanted, f"expected {wanted!r}, observed {names!r}")


class Problems(unittest.TestCase):
    def lines(self, output: str) -> list[str]:
        """`ms.problems` of the rows of the probe output `output` for the module `DemoGen.ModelSelfTest`."""
        return ms.problems(ms.cm.parse_output(output), MODULE)

    def test_recorded_rows_of_the_model_fixture_give_no_problem(self) -> None:
        """`RECORDED` holds the rows that the probe printed for the Lake project `DemoModel` of the plugin with
        the module `DemoModelGen.ModelSelfTest` planted (Lean `v4.37.1`)."""
        result = ms.cm.parse_output(RECORDED)
        got = (ms.problems(result, "DemoModelGen.ModelSelfTest"), len(result.formc), len(result.same), result.done)
        self.assertEqual(got, ([], 6, 6, ("34", "6")), f"observed {got!r}")
        self.assertEqual(self.lines(OUTPUT), [], f"with the library name Demo: observed {self.lines(OUTPUT)!r}")

    def test_output_with_no_same_row_is_one_problem_per_pair_of_the_four_one_type_plants(self) -> None:
        output = "".join(f"{line}\n" for line in OUTPUT.split("\n")[:-1] if not line.startswith("SAME\t"))
        got = self.lines(output)
        expected = [f"`{plant(a)}` and `{plant(b)}`: {NO_SAME}" for a, b in PAIRS]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertEqual(len(got), 6, f"expected 6 problems, observed {len(got)}")

    def test_pair_with_no_same_row_is_one_problem_and_a_row_names_its_pair_in_either_order(self) -> None:
        for a, b in PAIRS:
            row = next(line for line in OUTPUT.split("\n") if line in (f"SAME\t{plant(a)}\t{plant(b)}", f"SAME\t{plant(b)}\t{plant(a)}"))
            with self.subTest(pair=(a, b)):
                got = self.lines(without(OUTPUT, row))
                expected = [f"`{plant(a)}` and `{plant(b)}`: {NO_SAME}"]
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                first, second = row.split("\t")[1:]
                swapped = self.lines(OUTPUT.replace(row, f"SAME\t{second}\t{first}"))
                self.assertEqual(swapped, [], f"the row with its two names swapped: observed {swapped!r}")

    def test_same_row_of_the_control_and_a_one_type_plant_is_one_problem(self) -> None:
        done = "DONE\t34\t6\n"
        for names in (("same",), ("poly", "same", "renamed", "explicit")):
            rows = "".join(f"SAME\t{plant(name)}\t{plant('other')}\n" if at % 2 else f"SAME\t{plant('other')}\t{plant(name)}\n" for at, name in enumerate(names))
            with self.subTest(names=names):
                got = self.lines(OUTPUT.replace(done, rows + done))
                expected = [f"`{plant('other')}` and `{plant(name)}`: {ONE_SAME}" for name in ("same", "renamed", "explicit", "poly") if name in names]
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_same_row_with_a_constant_that_is_no_plant_is_not_read(self) -> None:
        done = "DONE\t34\t6\n"
        entry = "alloc.vec.Vec.try_reserve_exact"
        rows = "".join(f"SAME\t{entry}\t{plant(name)}\n" for name in ("other", "same", "poly")) + f"SAME\t{plant('other')}\t{entry}\nSAME\t{entry}\text.more\n"
        got = self.lines(OUTPUT.replace(done, rows + done))
        self.assertEqual(got, [], f"expected [], observed {got!r}")

    def test_plant_with_no_formc_row_is_one_problem_in_the_order_of_the_plants(self) -> None:
        formc = [f"FORMC\t{plant(name)}" for name in ("other", "poly", "same")]
        counted = OUTPUT.replace("DONE\t34\t6\n", "DONE\t34\t3\n")
        got = self.lines(without(counted, *formc))
        expected = [f"`{plant(name)}`: {NO_FORMC}" for name in ("same", "poly", "other")]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        private = OUTPUT.replace(f"FORMC\t{plant('same')}\n", f"FORMC\t_private.{MODULE}.0.{plant('same')}\n")
        self.assertEqual(self.lines(private), [], f"a private name: observed {self.lines(private)!r}")

    def test_lines_of_the_probe_output_come_first(self) -> None:
        output = without(OUTPUT, "DONE\t34\t6", f"SAME\t{plant('same')}\t{plant('renamed')}") + f"SKIP\t{plant('gone')}\t{MODULE}\nSAME\ta\n"
        got = self.lines(output)
        expected = [
            "probe printed a `SAME` row with the wrong field count: 'SAME\\ta'",
            f"`{plant('gone')}`: constant of module `{MODULE}` that the environment of the probe does not hold",
            "probe printed no DONE row",
            f"`{plant('same')}` and `{plant('renamed')}`: {NO_SAME}",
        ]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        got = self.lines(OUTPUT.replace("DONE\t34\t6\n", "DONE\t34\t5\n"))
        expected = ["probe printed 34 DECL row(s) and 6 FORMC row(s), and its DONE row counts 34 and 5"]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class Run(unittest.TestCase):
    def test_model_root_gets_the_module_and_the_import_at_the_build_and_the_probe_and_is_restored(self) -> None:
        lake = FakeLake()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            got = ran(root, lake)
            folders = lake.folders == [root / "lean"] * 5
        self.assertEqual(got, ([], CALLS, True), f"expected {([], CALLS, True)!r}, observed {got!r}")
        self.assertIs(folders, True, f"lake ran in {lake.folders}")
        expected = [ms.cm.probe_source(LIB, [MODULE])]
        self.assertEqual(lake.probes, expected, f"expected the probes {expected!r}, observed {lake.probes!r}")
        self.assertEqual(lake.probes[0].count(f" || m == `{MODULE}"), 2, f"observed the probe {lake.probes[0]!r}")
        planted = {"DemoGen.lean": (GEN_ROOT_SOURCE + IMPORT).encode("utf-8"), "DemoGen/ModelSelfTest.lean": ms.FIXTURE.replace("@L@", LIB).encode("utf-8")}
        plain = {"DemoGen.lean": GEN_ROOT_SOURCE.encode("utf-8"), "DemoGen/ModelSelfTest.lean": None}
        seen = [{name: tree.get(name) for name in planted} for tree in lake.trees]
        wanted = [plain, planted, planted, planted, plain]
        self.assertEqual(seen, wanted, f"the two files at each lake call: expected {wanted!r}, observed {seen!r}")
        others = [sorted(set(tree) - {"DemoGen/ModelSelfTest.lean"}) for tree in lake.trees]
        self.assertEqual(others, [others[0]] * 5, f"expected no other path at a lake call, observed {others!r}")

    def test_root_that_is_no_model_root_is_the_line_of_check_model_and_no_file_is_written_and_no_lake_runs(self) -> None:
        for kind, line in (
            ("absent", "MODEL_MAP.md: missing"),
            ("folder", "MODEL_MAP.md: missing"),
            ("dangling symlink", "MODEL_MAP.md: missing"),
            ("denied", "MODEL_MAP.md: cannot be read (PermissionError)"),
            ("lakefile", "lean/lakefile.lean: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
            ("no gen line", "lean/lakefile.lean: 0 lean_lib line(s) with the name `DemoGen`, expected exactly 1"),
            ("two gen lines", "lean/lakefile.lean: 2 lean_lib line(s) with the name `DemoGen`, expected exactly 1"),
        ):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root, model_map=kind not in ("absent", "folder", "dangling symlink"), gen_lines={"no gen line": 0, "two gen lines": 2}.get(kind, 1))
                if kind == "folder":
                    (root / "MODEL_MAP.md").mkdir()
                elif kind == "dangling symlink":
                    os.symlink(root / "nothing.md", root / "MODEL_MAP.md")
                elif kind == "lakefile":
                    (root / "lean" / "lakefile.lean").write_text("lean_lib «DemoTest»\n", encoding="utf-8")
                got = ran(root, FakeLake(), root / "MODEL_MAP.md" if kind == "denied" else None)
                self.assertEqual(got, ([line], [], True), f"expected {([line], [], True)!r}, observed {got!r}")

    def test_line_of_a_root_that_is_no_model_root_is_the_line_that_check_model_gives_for_it(self) -> None:
        for kind in ("absent", "lakefile", "no gen line"):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root, model_map=kind != "absent", gen_lines=0 if kind == "no gen line" else 1)
                if kind == "lakefile":
                    (root / "lean" / "lakefile.lean").write_text("lean_lib «DemoTest»\n", encoding="utf-8")
                with mock.patch.object(ms.pa, "run_lake", FakeLake()):
                    got, checked = ms.run(root), ms.cm.check(root)[0]
                self.assertEqual(len(got), 1, f"expected one line, observed {got!r}")
                self.assertIn(got[0], checked, f"expected a line of check_model {checked!r}, observed {got!r}")

    def test_path_of_the_plant_that_does_not_fit_is_one_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        no_anchor = "the root file has no `public import` line and no `module` line"
        fixture = "lean/DemoGen/ModelSelfTest.lean"
        for kind, line in (
            ("file", f"{fixture} already exists; refusing to overwrite it"),
            ("folder", f"{fixture} already exists; refusing to overwrite it"),
            ("dangling symlink", f"{fixture} already exists; refusing to overwrite it"),
            ("fixture denied", f"{fixture}: cannot be read (PermissionError)"),
            ("no root file", "lean/DemoGen.lean: missing"),
            ("root denied", "lean/DemoGen.lean: cannot be read (PermissionError)"),
            ("no anchor", f"lean/DemoGen.lean: {no_anchor}"),
            ("bytes", "lean/DemoGen.lean: is not UTF-8"),
        ):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
                root = Path(tmp).resolve()
                model_root(root)
                path = root / "lean" / "DemoGen" / "ModelSelfTest.lean"
                target = Path(other).resolve() / "target.lean"
                if kind == "file":
                    path.write_text("-- kept\n", encoding="utf-8")
                elif kind == "folder":
                    path.mkdir()
                elif kind == "dangling symlink":
                    os.symlink(target, path)
                elif kind == "no root file":
                    (root / "lean" / "DemoGen.lean").unlink()
                elif kind == "no anchor":
                    (root / "lean" / "DemoGen.lean").write_text("/-! doc -/\n", encoding="utf-8")
                elif kind == "bytes":
                    (root / "lean" / "DemoGen.lean").write_bytes(b"module\n\xff")
                barred = {"fixture denied": path, "root denied": root / "lean" / "DemoGen.lean"}.get(kind)
                got = ran(root, FakeLake(), barred, link=kind == "fixture denied")
                self.assertEqual(got, ([line], [], True), f"expected {([line], [], True)!r}, observed {got!r}")
                self.assertFalse(os.path.lexists(target), "a file appeared at the target of the symlink")

    def test_cache_check_that_does_not_exit_0_is_one_line_and_no_file_is_written_and_no_other_lake_call_runs(self) -> None:
        for lake, line in (
            (FakeLake(codes={0: 3}), "lake build --no-build Mathlib failed (3):\nouterr"),
            (FakeLake(errors={0: OSError("no lake")}), "lake build --no-build Mathlib could not run: no lake"),
        ):
            with self.subTest(line=line), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root)
                got = ran(root, lake)
                self.assertEqual(got, ([line], [CACHE_CHECK], True), f"expected {([line], [CACHE_CHECK], True)!r}, observed {got!r}")
                planted = [name for tree in lake.trees for name in tree if name.endswith("ModelSelfTest.lean")]
                self.assertEqual(planted, [], f"expected no fixture at the lake call, observed {planted!r}")

    def test_build_or_probe_that_fails_is_its_line_and_the_tree_is_restored(self) -> None:
        timeout = subprocess.TimeoutExpired(["lake"], 900)
        for lake, lines, calls in (
            (FakeLake(codes={1: 1}), ["lake build (with the fixture) failed (1):\nouterr"], [CACHE_CHECK, BUILD, BUILD]),
            (FakeLake(errors={1: timeout}), [f"lake build (with the fixture) could not run: {timeout}"], [CACHE_CHECK, BUILD, BUILD]),
            (FakeLake(codes={2: 3}), ["lean build is stale or missing; run `env -C lean lake build DemoGen Demo DemoLint`:\nouterr"], [CACHE_CHECK, BUILD, BUILD_CHECK, BUILD]),
            (FakeLake(stdout="boom\n", codes={3: 1}), ["lean exited 1:\nboom\nerr"], CALLS),
            (FakeLake(errors={3: OSError("no lake")}), ["could not run `lake` in lean: no lake"], CALLS),
            (FakeLake(codes={4: 1}), ["lake build (after restoring) failed (1):\nouterr"], CALLS),
            (
                FakeLake(codes={1: 1, 2: 1}),
                ["lake build (with the fixture) failed (1):\nouterr", "lake build (after restoring) failed (1):\nouterr"],
                [CACHE_CHECK, BUILD, BUILD],
            ),
        ):
            with self.subTest(lines=lines), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root)
                got = ran(root, lake)
                self.assertEqual(got, (lines, calls, True), f"expected {(lines, calls, True)!r}, observed {got!r}")

    def test_problems_of_the_rows_of_the_probe_are_the_problems_of_the_run(self) -> None:
        output = "".join(f"{line}\n" for line in OUTPUT.split("\n")[:-1] if not line.startswith("SAME\t"))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            got = ran(root, FakeLake(stdout=output))
        lines = [f"`{plant(a)}` and `{plant(b)}`: {NO_SAME}" for a, b in PAIRS]
        self.assertEqual(got, (lines, CALLS, True), f"expected {(lines, CALLS, True)!r}, observed {got!r}")

    def test_library_name_of_the_lakefile_names_the_module_the_targets_and_the_plants(self) -> None:
        lake = FakeLake(stdout=RECORDED)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            lean = root / "lean"
            for old, new in (("Demo.lean", "DemoModel.lean"), ("DemoGen.lean", "DemoModelGen.lean"), ("DemoGen", "DemoModelGen")):
                os.rename(lean / old, lean / new)
            lakefile = lean / "lakefile.lean"
            lakefile.write_text(lakefile.read_text(encoding="utf-8").replace("Demo", "DemoModel"), encoding="utf-8")
            got = ran(root, lake)
        calls = [[word.replace("Demo", "DemoModel") for word in call] if call != CACHE_CHECK else call for call in CALLS]
        self.assertEqual(got, ([], calls, True), f"expected {([], calls, True)!r}, observed {got!r}")
        fixture = lake.trees[1].get("DemoModelGen/ModelSelfTest.lean")
        expected = ms.FIXTURE.replace("@L@", "DemoModel").encode("utf-8")
        self.assertEqual(fixture, expected, f"expected the fixture {expected!r}, observed {fixture!r}")
        self.assertEqual(lake.probes, [ms.cm.probe_source("DemoModel", ["DemoModelGen.ModelSelfTest"])], f"observed {lake.probes!r}")


SIGNAL_CHILD = """\
import os
import signal
import subprocess
import sys
from pathlib import Path
from unittest import mock

sys.path.insert(0, sys.argv[1])
import model_selftest as ms

root, signum = Path(sys.argv[2]), getattr(signal, sys.argv[3])
calls = []


def lake(args, lean_dir, env=None):
    calls.append(args)
    if len(calls) == 2:
        os.kill(os.getpid(), signum)
    return subprocess.CompletedProcess(["lake", *args], 0, "out", "err")


with mock.patch.object(ms.pa, "run_lake", lake):
    sys.exit(ms.main(["model_selftest.py", str(root)]))
"""


class Signals(unittest.TestCase):
    def test_signal_at_the_build_with_the_fixture_restores_the_tree(self) -> None:
        """A child process runs `ms.main` with a `run_lake` that sends the signal to that process at its second
        call, the build with the fixture."""
        scripts = str(Path(ms.__file__).resolve().parent)
        for signum in (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT):
            with self.subTest(signal=signum.name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root)
                before = tree_bytes(root)
                done = subprocess.run(
                    [sys.executable, "-I", "-B", "-c", SIGNAL_CHILD, scripts, str(root), signum.name],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    check=False,
                )
                after = tree_bytes(root)
                changed = sorted(path for path in set(before) | set(after) if before.get(path, b"-") != after.get(path, b"-"))
                got = (done.returncode, done.stdout, changed)
                expected = (128 + signum, b"", [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}, stderr {done.stderr!r}")


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        with mock.patch.object(ms, "run", side_effect=AssertionError("run ran")):
            got = main_output(["model_selftest.py", "root", "more"])
        expected = (2, "", "Usage: model_selftest.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_run_with_no_problem_exits_0_with_the_pass_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            with mock.patch.object(ms.pa, "run_lake", FakeLake()):
                got = main_output(["model_selftest.py", str(root)])
        self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")

    def test_each_problem_is_printed_before_the_count_line_and_the_run_exits_1(self) -> None:
        output = "".join(f"{line}\n" for line in OUTPUT.split("\n")[:-1] if not line.startswith("SAME\t"))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            with mock.patch.object(ms.pa, "run_lake", FakeLake(stdout=output)):
                got = main_output(["model_selftest.py", str(root)])
        out = "".join(f"`{plant(a)}` and `{plant(b)}`: {NO_SAME}\n" for a, b in PAIRS) + "model_selftest: 6 problem(s)\n"
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(ms.__file__).resolve())
            for script in scripts:
                run = mock.Mock(return_value=[])
                with self.subTest(script=script), mock.patch.object(ms, "__file__", script), mock.patch.object(ms, "run", run):
                    got = (main_output(["model_selftest.py"]), run.call_args_list)
                    expected = ((0, OK, ""), [mock.call(root)])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        run = mock.Mock(return_value=["x", "y"])
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(ms, "run", run):
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = (main_output(["model_selftest.py", str(link)]), run.call_args_list)
        expected = ((1, "x\ny\nmodel_selftest: 2 problem(s)\n", ""), [mock.call(real)])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with mock.patch.object(ms, "run", return_value=["unused ∀ binder"]), contextlib.redirect_stdout(out):
            code = ms.main(["model_selftest.py", "root"])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"unused \\u2200 binder\nmodel_selftest: 1 problem(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
