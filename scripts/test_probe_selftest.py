#!/usr/bin/env python3
"""Unit tests for probe_selftest (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import os
import signal
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe_selftest as ps  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_lean, linked_script, tree_bytes, write_lakefile  # noqa: E402
from test_print_axioms import model_lakefile, model_tree  # noqa: E402

LIB = "Demo"
IMPORT = ps.IMPORT.replace("@L@", LIB)
AXIOM_NAMES = ("defSorry", "instInhabitedBox", "nativeThm", "outsideSorry", "privSorry", "pubSorry")
PLANTED = [f"{LIB}.ProbeSelfTest.{name}" for name in AXIOM_NAMES]
ROOT_SOURCE = "module\n\npublic import Demo.Sub.Leaf\n"
AXIOM_FAILURES = [f"`{name}`: depends on sorryAx (allowed: propext)" for name in PLANTED]
NO_KIND = "module has none of: opaque, unsafe, partial, implemented_by, extern)"
KIND_ROWS = (
    ("plantExtern", "extern"),
    ("plantOpaque", "opaque"),
    ("plantPartial", "opaque, partial"),
    ("plantSpec", "implemented_by"),
    ("plantUnsafe", "unsafe"),
    ("pubPartial", "opaque, partial"),
)
CONTROL_ROWS = (
    ("plantRec", "partial"),
    ("plantRec._unsafe_rec", "partial"),
    ("PlantTree", "opaque"),
    ("PlantTree.ctorIdx", "implemented_by"),
    ("PlantTree.ctorIdx._impl", "unsafe"),
    ("instBEqPlantTree.beq._unsafe_rec", "partial"),
    ("pubRec._unsafe_rec", "partial"),
    ("PubTree.ctorIdx", "implemented_by"),
    ("PubTree.ctorIdx._impl", "unsafe"),
    ("instBEqPubTree.beq._unsafe_rec", "partial"),
)
KIND_NAMES = ("plantExtern", "plantOpaque", "plantPartial", "plantSpec", "plantUnsafe", "pubPartial")
KIND_TEXTS = {
    "plantExtern": "extern",
    "plantOpaque": "opaque",
    "plantPartial": "opaque, partial",
    "plantSpec": "implemented_by",
    "plantUnsafe": "unsafe",
    "pubPartial": "opaque, partial",
}


def kind_line(name: str, kinds: str, lib: str = LIB) -> str:
    """The kind failure line of print_axioms for the constant `<lib>.ProbeSelfTest.<name>` and the kinds text
    `kinds`."""
    return f"`{lib}.ProbeSelfTest.{name}`: has the kind {kinds} (a constant of a `{lib}` / `{lib}.*` {NO_KIND}"


def not_reported(name: str, reported: str, lib: str = LIB) -> str:
    """The problem line of the kind plant `name` of the library `lib` for which print_axioms reported the
    kinds text `reported`."""
    return f"`{lib}.ProbeSelfTest.{name}`: planted with the kind {KIND_TEXTS[name]}, print_axioms reported {reported}"


def not_planted(name: str, kinds: str, lib: str = LIB) -> str:
    """The problem line of a kind line for the constant `<lib>.ProbeSelfTest.<name>` that belongs to no kind
    plant."""
    return f"`{lib}.ProbeSelfTest.{name}`: kind {kinds} reported by print_axioms but not planted"


KIND_FAILURES = [kind_line(name, kinds) for name, kinds in KIND_ROWS]
PLANTED_FAILURES = AXIOM_FAILURES + KIND_FAILURES
LEAN_FILES = ["Demo.lean", "lakefile.lean"]
CACHE_CHECK = ["build", "--no-build", "Mathlib"]


class FakeLake:
    """A `run_lake` that records each call and returns `returncode`, or `returncodes[k]` for call `k`."""

    def __init__(self, returncode: int, returncodes: dict[int, int] | None = None) -> None:
        self.returncode = returncode
        self.returncodes = returncodes or {}
        self.calls: list[list[str]] = []

    def __call__(
        self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None
    ) -> subprocess.CompletedProcess[str]:
        self.calls.append(args)
        code = self.returncodes.get(len(self.calls) - 1, self.returncode)
        return subprocess.CompletedProcess(["lake", *args], code, "out", "err")


class Build(unittest.TestCase):
    def test_builds_the_library_target(self) -> None:
        lake = FakeLake(0)
        with mock.patch.object(ps.pa, "run_lake", lake):
            failures = ps.build(Path("lean"), "x", LIB)
        self.assertEqual(lake.calls, [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assertEqual(failures, [], f"failures: {failures}")

    def test_failed_build_is_reported(self) -> None:
        with mock.patch.object(ps.pa, "run_lake", FakeLake(1)):
            failures = ps.build(Path("lean"), "x", LIB)
        self.assertEqual(failures, ["lake build (x) failed (1):\nouterr"], f"failures: {failures}")


class CacheFailure(unittest.TestCase):
    def test_check_is_no_line_for_the_exit_code_0_and_one_line_for_another_code_and_for_a_lake_that_cannot_run(self) -> None:
        lean = Path("some") / "lean"
        calls: list[tuple[list[str], Path]] = []
        timeout = subprocess.TimeoutExpired(["lake"], 900)
        for result, expected in (
            (0, []),
            (1, ["lake build --no-build Mathlib failed (1):\nout\nerr"]),
            (3, ["lake build --no-build Mathlib failed (3):\nout\nerr"]),
            (OSError("no lake"), ["lake build --no-build Mathlib could not run: no lake"]),
            (timeout, [f"lake build --no-build Mathlib could not run: {timeout}"]),
        ):

            def run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None, result: object = result) -> subprocess.CompletedProcess[str]:
                calls.append((args, lean_dir))
                if isinstance(result, BaseException):
                    raise result
                return subprocess.CompletedProcess(["lake", *args], result, "out\n", "err\n\n")

            with self.subTest(result=result), mock.patch.object(ps.pa, "run_lake", run_lake):
                got = ps.cache_failure(lean)
                self.assertEqual(got, expected, f"a check that gives {result!r}: expected {expected!r}, observed {got!r}")
        expected_calls = [(CACHE_CHECK, lean)] * 5
        self.assertEqual(calls, expected_calls, f"lake calls: expected {expected_calls!r}, observed {calls!r}")


class WithImport(unittest.TestCase):
    def test_import_goes_after_the_last_public_import_line(self) -> None:
        got = ps.with_import("module\n\npublic import A\npublic import B\n\n/-! doc -/\n", LIB)
        expected = "module\n\npublic import A\npublic import B\n" + IMPORT + "\n/-! doc -/\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_root_with_no_import_line_gets_the_import_after_the_module_line(self) -> None:
        got = ps.with_import("/-\nheader\n-/\nmodule\n\n/-!\n# Demo\n-/\n", LIB)
        expected = "/-\nheader\n-/\nmodule\n" + IMPORT + "\n/-!\n# Demo\n-/\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_import_goes_after_the_last_line_that_is_exactly_module(self) -> None:
        got = ps.with_import("/-\nmodule\nthis module header\n-/\nmodule\n\n/-! the module doc -/\n", LIB)
        expected = "/-\nmodule\nthis module header\n-/\nmodule\n" + IMPORT + "\n/-! the module doc -/\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        for source, expected in (
            ("module\n\n/-!\nmodule docs of Demo\n-/\n", "module\n" + IMPORT + "\n/-!\nmodule docs of Demo\n-/\n"),
            ("module\n\nmodule_doc\nmodules\n", "module\n" + IMPORT + "\nmodule_doc\nmodules\n"),
            ("-- a\n  module \t\n\nmodule.x\n", "-- a\n  module \t\n" + IMPORT + "\nmodule.x\n"),
        ):
            with self.subTest(source=source):
                got = ps.with_import(source, LIB)
                self.assertEqual(got, expected, f"{source!r}: expected {expected!r}, observed {got!r}")

    def test_anchor_on_a_last_line_with_no_line_break_gets_the_import_on_its_own_line(self) -> None:
        for source, expected in (
            ("module", "module\n" + IMPORT),
            ("module\n\npublic import A", "module\n\npublic import A\n" + IMPORT),
            ("/-! doc -/\nmodule\r", "/-! doc -/\nmodule\r\n" + IMPORT),
            ("module\n", "module\n" + IMPORT),
        ):
            with self.subTest(source=source):
                got = ps.with_import(source, LIB)
                self.assertEqual(got, expected, f"{source!r}: expected {expected!r}, observed {got!r}")

    def test_lines_are_the_texts_between_newline_characters(self) -> None:
        for source, expected in (
            ("/- a\x0cpublic import X -/\nmodule\n", "/- a\x0cpublic import X -/\nmodule\n" + IMPORT),
            ("module\n-- a module\x85public import X\n", "module\n" + IMPORT + "-- a module\x85public import X\n"),
            ("module\r\npublic import A\r\n\r\n", "module\r\npublic import A\r\n" + IMPORT + "\r\n"),
        ):
            with self.subTest(source=source):
                got = ps.with_import(source, LIB)
                self.assertEqual(got, expected, f"{source!r}: expected {expected!r}, observed {got!r}")

    def test_root_with_no_import_line_and_no_module_line_raises(self) -> None:
        with self.assertRaisesRegex(ValueError, "no `public import` line and no `module` line"):
            ps.with_import("/-! doc -/\n", LIB)


class ReplaceText(unittest.TestCase):
    def test_text_goes_through_a_temporary_file_in_the_same_directory(self) -> None:
        calls: list[tuple[Path, str, Path, str]] = []
        real = os.replace

        def replace(src: str, dst: Path) -> None:
            calls.append((Path(src).parent, Path(src).read_text(encoding="utf-8"), Path(dst), Path(dst).read_text(encoding="utf-8")))
            real(src, dst)

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text("old\n", encoding="utf-8")
            path.chmod(0o640)
            with mock.patch.object(ps.os, "replace", replace):
                ps.replace_text(path, "new\n")
            after = (path.read_text(encoding="utf-8"), stat.S_IMODE(path.stat().st_mode), sorted(p.name for p in Path(tmp).iterdir()))
            expected_calls = [(Path(tmp), "new\n", path, "old\n")]
        self.assertEqual(calls, expected_calls, f"os.replace calls: expected {expected_calls}, observed {calls}")
        expected = ("new\n", 0o640, ["Demo.lean"])
        self.assertEqual(after, expected, f"text, mode and directory after: expected {expected}, observed {after}")

    def test_text_is_written_in_binary_mode_with_each_line_end_as_given(self) -> None:
        modes: list[str] = []
        real = os.fdopen

        def fdopen(fd: int, mode: str = "r", *args: object, **kwargs: object) -> object:
            modes.append(mode)
            return real(fd, mode, *args, **kwargs)

        text = "a\r\nb\nc\rd\r\r\né\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_bytes(b"old\r\n")
            with mock.patch.object(ps.os, "fdopen", fdopen):
                ps.replace_text(path, text)
            got = (modes, path.read_bytes())
        expected = (["wb"], b"a\r\nb\nc\rd\r\r\n\xc3\xa9\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_failed_replace_keeps_the_file_and_removes_the_temporary_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text("old\n", encoding="utf-8")
            with mock.patch.object(ps.os, "replace", side_effect=OSError("replace broke")):
                with self.assertRaisesRegex(OSError, "replace broke"):
                    ps.replace_text(path, "new\n")
            after = (path.read_text(encoding="utf-8"), sorted(p.name for p in Path(tmp).iterdir()))
        expected = ("old\n", ["Demo.lean"])
        self.assertEqual(after, expected, f"text and directory after: expected {expected}, observed {after}")


class Flagged(unittest.TestCase):
    def test_axiom_plants_of_the_module_are_the_six_declarations(self) -> None:
        got = {name.replace("@L@", LIB) for name in ps.PLANTED}
        self.assertEqual(got, set(PLANTED), f"expected {sorted(PLANTED)}, observed {sorted(got)}")

    def test_names_of_disallowed_axiom_failures(self) -> None:
        failures = [
            "`Demo.a`: depends on sorryAx (allowed: propext)",
            "`_x.y`: depends on sorryAx (allowed: propext)",
            "`Demo.n._native.native_decide.ax_1_1`: depends on Demo.n._native.native_decide.ax_1_1 (allowed: propext)",
            "`Demo.Orphan`: library file is not imported (transitively) by lean/Demo.lean",
        ]
        got = ps.flagged(failures)
        expected = {"Demo.a", "_x.y", "Demo.n"}
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_failure_that_does_not_start_with_a_backtick_names_no_constant(self) -> None:
        for failure in (
            "lean exited 1:\nerror: depends on `sorryAx`",
            "THEOREM_MAP.md:3: `Demo.a`: depends on a row",
            "note: depends on sorryAx",
        ):
            with self.subTest(failure=failure):
                got = ps.flagged([failure, "`Demo.b`: depends on sorryAx (allowed: propext)"])
                self.assertEqual(got, {"Demo.b"}, f"{failure!r}: expected {{'Demo.b'}}, observed {got}")

    def test_failure_with_no_backtick_directly_before_the_depends_on_text_names_no_constant(self) -> None:
        for failure in (
            "`Demo.a: depends on sorryAx (allowed: propext)",
            "`Demo.a: depends on `sorryAx`",
            "`Demo.a` is unused: depends on sorryAx",
            "``: depends on sorryAx",
        ):
            with self.subTest(failure=failure):
                got = ps.flagged([failure, "`Demo.b`: depends on sorryAx (allowed: propext)"])
                self.assertEqual(got, {"Demo.b"}, f"{failure!r}: expected {{'Demo.b'}}, observed {got}")


class Kinds(unittest.TestCase):
    PLANTS = {f"Demo.ProbeSelfTest.{name}": frozenset(text.split(", ")) for name, text in KIND_TEXTS.items()}

    def problems(self, rows: tuple[tuple[str, str], ...]) -> list[str]:
        """The problems of `ps.kind_problems` for the kind lines of `rows`, pairs of a name after
        `Demo.ProbeSelfTest.` and a kinds text, against the six kind plants of the library `Demo`."""
        return ps.kind_problems(ps.kinds([kind_line(name, kinds) for name, kinds in rows]), self.PLANTS)

    def test_kind_plants_of_the_module_are_the_six_declarations_with_their_kinds(self) -> None:
        got = {name.replace("@L@", LIB): kinds for name, kinds in ps.KIND_PLANTED.items()}
        self.assertEqual(got, self.PLANTS, f"expected {self.PLANTS}, observed {got}")

    def test_names_and_kinds_of_kind_failures(self) -> None:
        failures = [
            kind_line("a", "opaque"),
            kind_line("b", "unsafe, implemented_by, extern"),
            kind_line("a", "partial"),
            "`Demo.c`: depends on sorryAx (allowed: propext)",
            "`Demo.Orphan`: library file is not imported (transitively) by lean/Demo.lean",
        ]
        got = ps.kinds(failures)
        expected = {
            "Demo.ProbeSelfTest.a": {"opaque", "partial"},
            "Demo.ProbeSelfTest.b": {"unsafe", "implemented_by", "extern"},
        }
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_failure_that_is_not_of_the_kind_form_names_no_constant(self) -> None:
        for failure in (
            "lean exited 1:\n`Demo.a`: has the kind opaque (x)",
            "THEOREM_MAP.md:3: `Demo.a`: has the kind opaque (x)",
            "`Demo.a: has the kind opaque (x)",
            "``: has the kind opaque (x)",
            "`Demo.a` has the kind opaque (x)",
            "`Demo.a`: has the kind  (x)",
            "`Demo.a`: has the kind opaque",
            "`Demo.a`: has the kinds opaque (x)",
            "`Demo.a`: has the kind opaque,partial (x)",
        ):
            with self.subTest(failure=failure):
                got = ps.kinds([failure, kind_line("b", "unsafe")])
                expected = {"Demo.ProbeSelfTest.b": {"unsafe"}}
                self.assertEqual(got, expected, f"{failure!r}: expected {expected}, observed {got}")

    def test_kinds_of_the_six_plants_are_no_problem(self) -> None:
        got = self.problems(KIND_ROWS)
        self.assertEqual(got, [], f"expected [], observed {got}")

    def test_kinds_of_a_declaration_are_taken_together_over_its_constants(self) -> None:
        one = tuple(row for row in KIND_ROWS if not row[0].startswith("plantPartial"))
        for rows in (
            (("plantPartial", "opaque, partial"),),
            (("plantPartial", "opaque"), ("plantPartial.rec_1", "partial")),
            (("plantPartial._unsafe_rec", "opaque, partial"),),
            (("plantPartial.a", "partial"), ("plantPartial.b.c", "opaque"), ("plantPartial", "opaque")),
        ):
            with self.subTest(rows=rows):
                got = self.problems(one + rows)
                self.assertEqual(got, [], f"{rows}: expected [], observed {got}")

    def test_declaration_whose_kinds_are_not_its_planted_kinds_is_one_problem(self) -> None:
        for name, rows, reported in (
            ("plantPartial", (("plantPartial", "opaque"),), "opaque"),
            ("plantPartial", (("plantPartial._unsafe_rec", "partial"),), "partial"),
            ("plantPartial", (), "no kind"),
            ("pubPartial", (("pubPartial._unsafe_rec", "partial"),), "partial"),
            ("plantOpaque", (), "no kind"),
            ("plantOpaque", (("plantOpaque", "opaque, unsafe"),), "opaque, unsafe"),
            ("plantOpaque", (("plantOpaque", "extern"),), "extern"),
            ("plantUnsafe", (("plantUnsafe", "unsafe, opaque"),), "opaque, unsafe"),
            ("plantSpec", (("plantSpec", "implemented_by"), ("plantSpec.aux", "partial")), "partial, implemented_by"),
            ("plantExtern", (("plantExtern", "extern, zeta, alpha"),), "extern, alpha, zeta"),
            ("plantExtern", (), "no kind"),
        ):
            with self.subTest(name=name, rows=rows):
                rest = tuple(row for row in KIND_ROWS if row[0] != name and not row[0].startswith(name + "."))
                got = self.problems(rest + rows)
                expected = [not_reported(name, reported)]
                self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_kind_line_of_a_constant_of_no_kind_plant_is_one_problem(self) -> None:
        for name, kinds in (
            ("plantImpl", "implemented_by"),
            ("defSorry", "opaque"),
            ("clean", "unsafe"),
            ("plantOpaqueX", "opaque"),
            ("plantPartial_unsafe_rec", "partial"),
            ("x.plantOpaque", "opaque"),
            ("PlantOpaque", "opaque"),
        ):
            with self.subTest(name=name):
                got = self.problems(KIND_ROWS + ((name, kinds),))
                expected = [not_planted(name, kinds)]
                self.assertEqual(got, expected, f"expected {expected}, observed {got}")
        got = ps.kind_problems(ps.kinds([*KIND_FAILURES, kind_line("plantOpaque", "opaque", "Other")]), self.PLANTS)
        expected = [not_planted("plantOpaque", "opaque", "Other")]
        self.assertEqual(got, expected, f"a constant of another library: expected {expected}, observed {got}")

    def test_kind_line_of_a_control_or_of_a_constant_below_it_is_one_problem(self) -> None:
        for name, kinds in CONTROL_ROWS:
            with self.subTest(name=name):
                got = self.problems(KIND_ROWS + ((name, kinds),))
                expected = [not_planted(name, kinds)]
                self.assertEqual(got, expected, f"expected {expected}, observed {got}")
        got = self.problems(KIND_ROWS + CONTROL_ROWS)
        expected = [not_planted(name, kinds) for name, kinds in sorted(CONTROL_ROWS)]
        self.assertEqual(got, expected, f"the ten lines together: expected {expected}, observed {got}")

    def test_problems_are_the_declarations_in_sorted_order_and_then_the_other_constants(self) -> None:
        rows = (("zeta", "unsafe"), ("pubPartial", "opaque"), ("alpha", "extern, opaque"), ("plantExtern", "extern"))
        got = self.problems(rows)
        expected = [
            not_reported("plantOpaque", "no kind"),
            not_reported("plantPartial", "no kind"),
            not_reported("plantSpec", "no kind"),
            not_reported("plantUnsafe", "no kind"),
            not_reported("pubPartial", "opaque"),
            not_planted("alpha", "opaque, extern"),
            not_planted("zeta", "unsafe"),
        ]
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_fixture_holds_six_kind_plants_outside_the_public_section_and_one_partial_def_inside_it(self) -> None:
        outside, section, rest = ps.FIXTURE.partition("\npublic section\n")
        self.assertEqual(section, "\npublic section\n", "expected one line `public section` in the fixture, observed none")
        inside, _, after = rest.rpartition("\nend\n")
        self.assertEqual(after, "", f"expected no text after the line `end` of the public section, observed {after!r}")
        lines = (
            "opaque plantOpaque : Nat",
            "partial def plantPartial (n : Nat) : Nat := plantPartial (n + 1)",
            "unsafe def plantUnsafe : Nat := 0",
            "def plantImpl (n : Nat) : Nat := n + 1",
            "@[implemented_by plantImpl] def plantSpec (n : Nat) : Nat := n",
            '@[extern "lean_nat_add"] def plantExtern (a b : Nat) : Nat := a + b',
        )
        public = "partial def pubPartial (n : Nat) : Nat := pubPartial (n + 1)"
        got = ([outside.split("\n").count(line) for line in lines], [inside.split("\n").count(line) for line in lines])
        self.assertEqual(got, ([1] * 6, [0] * 6), f"the six lines outside and inside: expected {([1] * 6, [0] * 6)}, observed {got}")
        got = (outside.split("\n").count(public), inside.split("\n").count(public))
        self.assertEqual(got, (0, 1), f"{public!r} outside and inside: expected (0, 1), observed {got}")

    def test_fixture_holds_two_controls_outside_the_public_section_and_two_inside_it(self) -> None:
        outside, _, rest = ps.FIXTURE.partition("\npublic section\n")
        inside = rest.rpartition("\nend\n")[0]
        control = (
            "\ndef @R@ : Nat → Nat\n  | 0 => 0\n  | n + 1 => @R@ n + 2\n"
            "\ninductive @T@ where\n  | leaf : @T@\n  | node : @T@ → @T@ → @T@\n  deriving BEq\n"
        )
        plant = control.replace("@R@", "plantRec").replace("@T@", "PlantTree")
        public = control.replace("@R@", "pubRec").replace("@T@", "PubTree")
        got = (outside.count(plant), inside.count(plant), outside.count(public), inside.count(public))
        self.assertEqual(got, (1, 0, 0, 1), f"the two control texts outside and inside: expected (1, 0, 0, 1), observed {got}")
        names = ("plantRec", "PlantTree", "pubRec", "PubTree")
        planted = [name for name in names if any(key.endswith(f".{name}") for key in ps.KIND_PLANTED)]
        self.assertEqual(planted, [], f"expected no control among the kind plants, observed {planted}")


class Run(unittest.TestCase):
    def test_kind_line_that_is_missing_or_names_another_constant_is_a_problem_and_no_unexpected_failure(self) -> None:
        extra = kind_line("plantImpl", "implemented_by")
        missing = kind_line("plantUnsafe", "unsafe")
        failures = [f for f in PLANTED_FAILURES if f != missing] + [extra]
        outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), mock.Mock(return_value=(0, failures)))
        expected = [not_reported("plantUnsafe", "no kind"), not_planted("plantImpl", "implemented_by")]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome!r}")
        self.assert_restored(restored, leftovers, handler)

    def test_axiom_line_of_a_kind_plant_is_reported_as_not_planted(self) -> None:
        for name in ("plantOpaque", "plantPartial._unsafe_rec", "plantUnsafe", "plantSpec", "plantExtern", "pubPartial"):
            with self.subTest(name=name):
                line = f"`Demo.ProbeSelfTest.{name}`: depends on sorryAx (allowed: propext)"
                check = mock.Mock(return_value=(0, [*PLANTED_FAILURES, line]))
                outcome, _, _, _ = self.run_in_tree(FakeLake(0), check)
                expected = [f"`Demo.ProbeSelfTest.{name}`: reported by print_axioms but not planted"]
                self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome!r}")

    def test_kind_line_of_a_control_or_of_a_constant_below_it_is_reported_as_not_planted(self) -> None:
        for name, kinds in CONTROL_ROWS:
            with self.subTest(name=name):
                check = mock.Mock(return_value=(0, [*PLANTED_FAILURES, kind_line(name, kinds)]))
                outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), check)
                expected = [not_planted(name, kinds)]
                self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome!r}")
                self.assert_restored(restored, leftovers, handler)

    def test_axiom_plants_with_no_kind_line_give_one_problem_per_kind_plant(self) -> None:
        outcome, _, _, _ = self.run_in_tree(FakeLake(0), mock.Mock(return_value=(0, AXIOM_FAILURES)))
        expected = [not_reported(name, "no kind") for name in KIND_NAMES]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome!r}")

    def test_kind_plants_with_no_axiom_line_give_one_problem_per_axiom_plant(self) -> None:
        outcome, _, _, _ = self.run_in_tree(FakeLake(0), mock.Mock(return_value=(0, KIND_FAILURES)))
        expected = [f"`Demo.ProbeSelfTest.{name}`: planted but not reported by print_axioms" for name in AXIOM_NAMES]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome!r}")

    def test_planted_lines_of_print_axioms_give_no_problem(self) -> None:
        outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), mock.Mock(return_value=(0, PLANTED_FAILURES)))
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        self.assert_restored(restored, leftovers, handler)

    def test_root_with_no_import_line_is_built_with_the_import_and_restored(self) -> None:
        source = "module\n\n/-! doc -/\n"
        seen: list[str] = []
        with tempfile.TemporaryDirectory() as tmp:
            lean = write_lakefile(Path(tmp)).parent
            root_file = lean / "Demo.lean"
            root_file.write_text(source, encoding="utf-8")

            def lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                seen.append(root_file.read_text(encoding="utf-8"))
                return subprocess.CompletedProcess(["lake", *args], 0, "", "")

            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", return_value=(0, [])):
                ps.run(Path(tmp))
            restored = root_file.read_text(encoding="utf-8")
        planted = "module\n" + IMPORT + "\n/-! doc -/\n"
        self.assertEqual(seen, [source, source, planted, source], f"lean/Demo.lean at each lake call: {seen}")
        self.assertEqual(restored, source, f"lean/Demo.lean after run: {restored!r}")

    def test_checks_the_cache_then_builds_linter_then_library_twice_and_restores_the_tree(self) -> None:
        lake = FakeLake(0)
        with tempfile.TemporaryDirectory() as tmp:
            lean = write_lakefile(Path(tmp)).parent
            root_file = lean / "Demo.lean"
            root_file.write_text(ROOT_SOURCE, encoding="utf-8")
            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", return_value=(0, [])):
                ps.run(Path(tmp))
            restored = root_file.read_text(encoding="utf-8")
            leftovers = sorted(p.name for p in lean.iterdir())
        expected = [CACHE_CHECK, ["build", "DemoLint"], ["build", "Demo"], ["build", "Demo"]]
        self.assertEqual(lake.calls, expected, f"expected the lake calls {expected}, observed {lake.calls}")
        self.assertEqual(restored, ROOT_SOURCE, f"lean/Demo.lean after run: {restored!r}")
        self.assertEqual(leftovers, LEAN_FILES, f"lean/ after run: {leftovers}")

    def run_in_tree(self, lake: object, check: object) -> tuple[object, str, list[str], object]:
        """`ps.run` on a tree holding `lean/Demo.lean` = `ROOT_SOURCE`, with `pa.run_lake` = `lake` and
        `pa.check` = `check`: what it returned or raised, `lean/Demo.lean` and the names under `lean/`
        afterwards, and the SIGTERM handler afterwards."""
        before = signal.getsignal(signal.SIGTERM)
        with tempfile.TemporaryDirectory() as tmp:
            lean = write_lakefile(Path(tmp)).parent
            root_file = lean / "Demo.lean"
            root_file.write_text(ROOT_SOURCE, encoding="utf-8")
            try:
                with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                    outcome: object = ps.run(Path(tmp))
            except BaseException as e:
                outcome = e
            finally:
                handler = signal.getsignal(signal.SIGTERM)
                signal.signal(signal.SIGTERM, before)
            restored = root_file.read_text(encoding="utf-8")
            leftovers = sorted(p.name for p in lean.iterdir())
        return outcome, restored, leftovers, handler == before

    def assert_restored(self, restored: str, leftovers: list[str], handler: object) -> None:
        self.assertEqual(restored, ROOT_SOURCE, f"lean/Demo.lean after run: {restored!r}")
        self.assertEqual(leftovers, LEAN_FILES, f"lean/ after run: {leftovers}")
        self.assertIs(handler, True, "the SIGTERM handler after run is not the one before it")

    def test_failure_that_is_not_an_axiom_failure_is_unexpected(self) -> None:
        check = mock.Mock(return_value=(0, [*PLANTED_FAILURES, "boom"]))
        outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), check)
        expected = ["unexpected print_axioms failure: boom"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")
        self.assert_restored(restored, leftovers, handler)

    def test_failure_that_gives_flagged_no_constant_is_unexpected_and_a_flagged_one_is_not(self) -> None:
        unplanted = "`Demo.z`: depends on sorryAx (allowed: propext)"
        for failure in (
            "lean exited 1:\nerror: depends on `sorryAx`",
            "note: depends on sorryAx",
            "`Demo.a: depends on sorryAx (allowed: propext)",
            "`Demo.a: depends on `sorryAx`",
        ):
            with self.subTest(failure=failure):
                check = mock.Mock(return_value=(0, [failure, *PLANTED_FAILURES, unplanted]))
                outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), check)
                expected = [
                    "`Demo.z`: reported by print_axioms but not planted",
                    f"unexpected print_axioms failure: {failure}",
                ]
                self.assertEqual(outcome, expected, f"{failure!r}: expected {expected}, observed {outcome!r}")
                self.assert_restored(restored, leftovers, handler)

    def test_flagged_name_starting_with_an_underscore_is_reported(self) -> None:
        check = mock.Mock(return_value=(0, [*PLANTED_FAILURES, "`_x.y`: depends on sorryAx (allowed: propext)"]))
        outcome, _, _, _ = self.run_in_tree(FakeLake(0), check)
        expected = ["`_x.y`: reported by print_axioms but not planted"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")

    def test_failed_planted_build_restores_the_tree(self) -> None:
        lake = FakeLake(0, {2: 1})
        check = mock.Mock(return_value=(0, []))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        expected = ["lake build (with the fixture) failed (1):\nouterr"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")
        self.assertEqual(check.call_count, 0, f"pa.check ran {check.call_count} time(s) after a failed planted build")
        self.assertEqual(lake.calls[3:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_raising_check_restores_the_tree(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(side_effect=RuntimeError("probe broke"))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, RuntimeError, f"run returned or raised {outcome!r}")
        self.assertEqual(str(outcome), "probe broke", f"run raised {outcome!r}")
        self.assertEqual(lake.calls[3:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_sigterm_during_the_planted_build_restores_the_tree(self) -> None:
        lake = FakeLake(0)

        def killing(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            result = lake(args, lean_dir, env)
            if len(lake.calls) == 3:
                os.kill(os.getpid(), signal.SIGTERM)
            return result

        check = mock.Mock(return_value=(0, []))
        outcome, restored, leftovers, handler = self.run_in_tree(killing, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        self.assertEqual(outcome.code, 128 + signal.SIGTERM, f"run raised {outcome!r}")
        self.assertEqual(lake.calls[3:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def killing_unlink(self, signum: int = signal.SIGTERM) -> object:
        """A `Path.unlink` that sends the signal `signum` to this process before it unlinks the fixture."""
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "ProbeSelfTest.lean":
                os.kill(os.getpid(), signum)
            real_unlink(self, missing_ok=missing_ok)

        return unlink

    def test_sigterm_during_a_restoring_step_is_raised_after_the_steps(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        with mock.patch.object(Path, "unlink", self.killing_unlink()):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        self.assertEqual(outcome.code, 128 + signal.SIGTERM, f"run raised {outcome!r}")
        self.assertEqual(lake.calls[3:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_build_is_a_note_on_the_deferred_exit_of_a_signal(self) -> None:
        """Each signal of `SIGNALS` has a handler of this test around the run."""
        for signum in SIGNALS:
            with self.subTest(signal=signum.name):
                lake = FakeLake(0, {3: 1})
                check = mock.Mock(return_value=(0, PLANTED_FAILURES))
                unhandled: list[int] = []
                before = {number: signal.signal(number, lambda got, frame: unhandled.append(got)) for number in SIGNALS}
                try:
                    with mock.patch.object(Path, "unlink", self.killing_unlink(signum)):
                        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
                finally:
                    for number, was in before.items():
                        signal.signal(number, was)
                got = (type(outcome).__name__, getattr(outcome, "code", None), getattr(outcome, "__notes__", []), unhandled)
                note = "while restoring the tree: lake build (after restoring) failed (1):\nouterr"
                expected = ("SystemExit", 128 + signum, [note], [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_build_is_a_note_on_the_raised_exception(self) -> None:
        lake = FakeLake(0, {3: 1})
        check = mock.Mock(side_effect=RuntimeError("probe broke"))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, RuntimeError, f"run returned or raised {outcome!r}")
        notes = getattr(outcome, "__notes__", [])
        expected = ["while restoring the tree: lake build (after restoring) failed (1):\nouterr"]
        self.assertEqual(notes, expected, f"notes on {outcome!r}: expected {expected}, observed {notes}")
        self.assert_restored(restored, leftovers, handler)

    def test_root_file_is_written_through_replace_text(self) -> None:
        writes: list[tuple[str, str]] = []
        real = ps.replace_text

        def recording(path: Path, text: str) -> None:
            writes.append((path.name, text))
            real(path, text)

        with mock.patch.object(ps, "replace_text", recording):
            outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), mock.Mock(return_value=(0, PLANTED_FAILURES)))
        expected = [("Demo.lean", ROOT_SOURCE + IMPORT), ("Demo.lean", ROOT_SOURCE)]
        self.assertEqual(writes, expected, f"replace_text calls: expected {expected}, observed {writes}")
        self.assertEqual(outcome, [], f"run returned or raised {outcome!r}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_step_does_not_skip_the_later_steps(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "ProbeSelfTest.lean":
                real_unlink(self, missing_ok=missing_ok)
                raise OSError("unlink broke")
            real_unlink(self, missing_ok=missing_ok)

        with mock.patch.object(Path, "unlink", unlink):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, OSError, f"run returned or raised {outcome!r}")
        self.assertEqual(str(outcome), "unlink broke", f"run raised {outcome!r}")
        self.assertEqual(lake.calls[3:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)


class LibraryName(unittest.TestCase):
    def test_lakefile_that_does_not_fit_gives_the_line_of_library_names_and_no_file_is_written(self) -> None:
        for lakefile, line in (
            (None, "LAKEFILE: missing"),
            ("lean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
            ("lean_lib «Demo»\nlean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `DemoLint`, expected exactly 1"),
        ):
            with self.subTest(lakefile=lakefile), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "lean").mkdir()
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                path = root / "lean" / "lakefile.lean"
                if lakefile is not None:
                    path.write_text(lakefile, encoding="utf-8")
                before = tree_bytes(root)
                lake = FakeLake(0)
                check = mock.Mock(return_value=(0, PLANTED_FAILURES))
                with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                    problems = ps.run(root)
                after = tree_bytes(root)
                got = ([p.replace(str(path), "LAKEFILE") for p in problems], lake.calls, check.call_count)
                expected = ([line], [], 0)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_nothing_behind_it_is_read_or_written(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            line = linked_lean(root, Path(other))
            before = tree_bytes(Path(other))
            lake = FakeLake(0)
            check = mock.Mock(return_value=(0, PLANTED_FAILURES))
            with (
                mock.patch.object(ps.pa, "run_lake", lake),
                mock.patch.object(ps.pa, "check", check),
                mock.patch.object(ps, "read_source", side_effect=AssertionError("the root file was read")),
                mock.patch.object(ps.lakefile_names, "read", side_effect=AssertionError("the lakefile was read")),
            ):
                code, out, err = main_output(["probe_selftest.py", str(root)])
            after = tree_bytes(Path(other))
        got = (code, out, err, lake.calls, check.call_count)
        expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_root_file_that_does_not_fit_is_one_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        no_anchor = "the root file has no `public import` line and no `module` line"
        for source, line in (
            (b"/-! doc -/\n", f"ROOT: {no_anchor}"),
            (b"import Demo.Sub\n\ndef module := 1\n", f"ROOT: {no_anchor}"),
            (None, "ROOT: missing"),
            (b"module\n\xff", "ROOT: is not UTF-8"),
        ):
            with self.subTest(source=source), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                write_lakefile(root)
                path = root / "lean" / "Demo.lean"
                if source is not None:
                    path.write_bytes(source)
                before = tree_bytes(root)
                lake = FakeLake(0)
                check = mock.Mock(return_value=(0, PLANTED_FAILURES))
                with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                    code, out, err = main_output(["probe_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out.replace(str(path), "ROOT"), err, lake.calls, check.call_count)
                expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_fixture_path_that_exists_is_one_refusal_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        for folder in (False, True):
            with self.subTest(folder=folder), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                fixture = root / "lean" / "Demo" / "ProbeSelfTest.lean"
                fixture.parent.mkdir()
                if folder:
                    fixture.mkdir()
                else:
                    fixture.write_text("-- kept\n", encoding="utf-8")
                before = tree_bytes(root)
                lake = FakeLake(0)
                check = mock.Mock(return_value=(0, PLANTED_FAILURES))
                with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                    code, out, err = main_output(["probe_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out, err, lake.calls, check.call_count)
                line = f"{fixture} already exists; refusing to overwrite it"
                expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_fixture_path_that_is_a_dangling_symlink_is_one_refusal_line_and_no_file_appears_at_its_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            fixture = root / "lean" / "Demo" / "ProbeSelfTest.lean"
            fixture.parent.mkdir()
            target = Path(other).resolve() / "target.lean"
            os.symlink(target, fixture)
            before = tree_bytes(root)
            lake = FakeLake(0)
            check = mock.Mock(return_value=(0, PLANTED_FAILURES))
            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                code, out, err = main_output(["probe_selftest.py", str(root)])
            after = tree_bytes(root)
            got = (code, out, err, lake.calls, check.call_count, os.path.lexists(target), os.path.islink(fixture))
            line = f"{fixture} already exists; refusing to overwrite it"
            expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0, False, True)
            self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
            self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_path_that_cannot_be_examined_is_one_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on the fixture path, then `os.stat` on
        lean/Demo.lean."""
        for name, link in (("Demo/ProbeSelfTest.lean", True), ("Demo.lean", False)):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                path = root / "lean" / name
                before = tree_bytes(root)
                lake = FakeLake(0)
                check = mock.Mock(return_value=(0, PLANTED_FAILURES))
                with denied(path, link=link), mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                    code, out, err = main_output(["probe_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out, err, lake.calls, check.call_count)
                line = f"{path}: cannot be read (PermissionError)"
                expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_cache_check_that_does_not_exit_0_is_one_line_and_no_file_is_written_and_no_other_lake_call_runs(self) -> None:
        for code_or_error, line in (
            (3, "lake build --no-build Mathlib failed (3):\nouterr"),
            (OSError("no lake"), "lake build --no-build Mathlib could not run: no lake"),
        ):
            with self.subTest(result=code_or_error), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                before = tree_bytes(root)
                lake = FakeLake(0, {0: code_or_error} if isinstance(code_or_error, int) else None)
                folders: list[Path] = []

                def run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                    folders.append(lean_dir)
                    result = lake(args, lean_dir, env)
                    if isinstance(code_or_error, BaseException):
                        raise code_or_error
                    return result

                check = mock.Mock(return_value=(0, PLANTED_FAILURES))
                with mock.patch.object(ps.pa, "run_lake", run_lake), mock.patch.object(ps.pa, "check", check):
                    code, out, err = main_output(["probe_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out, err, lake.calls, folders, check.call_count)
                expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [CACHE_CHECK], [root / "lean"], 0)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_root_file_with_carriage_returns_is_restored_with_them(self) -> None:
        source = b"module\r\n\r\npublic import Demo.Sub\r\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_bytes(source)
            before = tree_bytes(root)
            with mock.patch.object(ps.pa, "run_lake", FakeLake(0)), mock.patch.object(ps.pa, "check", return_value=(0, PLANTED_FAILURES)):
                outcome = ps.run(root)
            after = tree_bytes(root)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def run_other(self, failures: list[str]) -> tuple[object, list[list[str]], list[tuple[str, str]], dict[str, bytes | None]]:
        """`ps.run` on a tree whose lakefile names the library `Other` and whose `lean/Other.lean` holds
        `ROOT_SOURCE`, with `pa.check` giving `failures`: what it returned, the lake calls, the texts of the
        fixture and of the root file at the third lake call, and the tree afterwards."""
        seen: list[tuple[str, str]] = []
        lake = FakeLake(0)

        def recording(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if len(lake.calls) == 2:
                fixture = lean_dir / "Other" / "ProbeSelfTest.lean"
                seen.append((fixture.read_text(encoding="utf-8"), (lean_dir / "Other.lean").read_text(encoding="utf-8")))
            return lake(args, lean_dir, env)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root, "Other")
            (root / "lean" / "Other.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            with mock.patch.object(ps.pa, "run_lake", recording), mock.patch.object(ps.pa, "check", return_value=(0, failures)):
                outcome = ps.run(root)
            return outcome, lake.calls, seen, tree_bytes(root)

    def test_library_name_of_the_lakefile_names_the_files_the_targets_and_the_planted_constants(self) -> None:
        planted = [f"Other.ProbeSelfTest.{name}" for name in AXIOM_NAMES]
        reported = [f"`{name}`: depends on sorryAx (allowed: propext)" for name in planted]
        reported += [kind_line(name, kinds, "Other") for name, kinds in KIND_ROWS]
        outcome, calls, seen, tree = self.run_other(reported)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        expected_calls = [CACHE_CHECK, ["build", "OtherLint"], ["build", "Other"], ["build", "Other"]]
        self.assertEqual(calls, expected_calls, f"expected {expected_calls}, observed {calls}")
        self.assertEqual(len(seen), 1, f"expected 1 read at the third lake call, observed {len(seen)}")
        fixture, root_text = seen[0]
        marks = (fixture.count("@L@"), fixture.count("namespace Other.ProbeSelfTest\n"), fixture.count("end Other.ProbeSelfTest\n"))
        self.assertEqual(marks, (0, 2, 2), f"expected (0, 2, 2), observed {marks} in {fixture!r}")
        expected_root = ROOT_SOURCE + "public import Other.ProbeSelfTest\n"
        self.assertEqual(root_text, expected_root, f"expected {expected_root!r}, observed {root_text!r}")
        expected_tree = {"lean": None, "lean/Other.lean": ROOT_SOURCE.encode("utf-8"), "lean/lakefile.lean": tree["lean/lakefile.lean"]}
        self.assertEqual(tree, expected_tree, f"expected the tree {expected_tree!r}, observed {tree!r}")

    def test_planted_constants_of_another_library_name_are_not_the_planted_ones(self) -> None:
        outcome, _, _, _ = self.run_other(PLANTED_FAILURES)
        expected = [f"`Other.ProbeSelfTest.{name}`: planted but not reported by print_axioms" for name in AXIOM_NAMES]
        expected += [f"`Demo.ProbeSelfTest.{name}`: reported by print_axioms but not planted" for name in AXIOM_NAMES]
        expected += [not_reported(name, "no kind", "Other") for name in KIND_NAMES]
        expected += [not_planted(name, kinds) for name, kinds in KIND_ROWS]
        self.assertEqual(outcome, expected, f"expected {expected!r}, observed {outcome!r}")


GEN_ROOT_SOURCE = "module\n\npublic import DemoGen.Funs\n"
GEN_IMPORT = "public import DemoGen.ProbeSelfTest\n"
GEN_AXIOM_NAMES = ("genSorry", "genThm")
GEN_KIND_ROWS = (("genOpaque", "opaque"), ("genPartial", "opaque, partial"))


def gen_kind_line(name: str, kinds: str) -> str:
    """The kind failure line of print_axioms for the constant `DemoGen.ProbeSelfTest.<name>` and the kinds text
    `kinds`."""
    return f"`DemoGen.ProbeSelfTest.{name}`: has the kind {kinds} (a constant of a `DemoGen` / `DemoGen.*` {NO_KIND}"


GEN_AXIOM_FAILURES = [f"`DemoGen.ProbeSelfTest.{name}`: depends on sorryAx (allowed: propext)" for name in GEN_AXIOM_NAMES]
GEN_KIND_FAILURES = [gen_kind_line(name, kinds) for name, kinds in GEN_KIND_ROWS]
MODEL_FAILURES = PLANTED_FAILURES + GEN_AXIOM_FAILURES + GEN_KIND_FAILURES
MODEL_BUILD = ["build", "DemoGen", "Demo"]


def model_root(root: Path, model_map: bool = True, gen_lines: int = 1) -> None:
    """Writes into `root` the tree of `model_tree`, with `ROOT_SOURCE` in `lean/Demo.lean` and
    `GEN_ROOT_SOURCE` in `lean/DemoGen.lean`, and the folder `lean/DemoGen` with an empty `Funs.lean`."""
    model_tree(root, gen_lines=gen_lines, model_map=model_map)
    (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
    (root / "lean" / "DemoGen.lean").write_text(GEN_ROOT_SOURCE, encoding="utf-8")
    (root / "lean" / "DemoGen").mkdir()
    (root / "lean" / "DemoGen" / "Funs.lean").write_text("", encoding="utf-8")


class ModelRoot(unittest.TestCase):
    def run_model(self, failures: list[str], model_map: bool = True) -> tuple[object, list[list[str]], list[dict[str, bytes | None]], bool]:
        """`ps.run` on the tree of `model_root`, with `pa.check` giving `failures`: what it returned, the lake
        calls, the tree at the third lake call, and whether the tree afterwards is the tree of before."""
        seen: list[dict[str, bytes | None]] = []
        lake = FakeLake(0)

        def recording(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if len(lake.calls) == 2:
                seen.append(tree_bytes(lean_dir))
            return lake(args, lean_dir, env)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root, model_map)
            before = tree_bytes(root)
            with mock.patch.object(ps.pa, "run_lake", recording), mock.patch.object(ps.pa, "check", return_value=(0, failures)):
                outcome = ps.run(root)
            return outcome, lake.calls, seen, tree_bytes(root) == before

    def test_model_root_plants_a_module_in_each_library_builds_both_and_restores_the_tree(self) -> None:
        outcome, calls, seen, restored = self.run_model(MODEL_FAILURES)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        expected_calls = [CACHE_CHECK, ["build", "DemoLint"], MODEL_BUILD, MODEL_BUILD]
        self.assertEqual(calls, expected_calls, f"expected the lake calls {expected_calls!r}, observed {calls!r}")
        self.assertEqual(len(seen), 1, f"expected 1 read at the third lake call, observed {len(seen)}")
        planted = seen[0]
        texts = {name: planted.get(name) for name in ("Demo.lean", "DemoGen.lean", "Demo/ProbeSelfTest.lean", "DemoGen/ProbeSelfTest.lean")}
        expected_texts = {
            "Demo.lean": (ROOT_SOURCE + IMPORT).encode("utf-8"),
            "DemoGen.lean": (GEN_ROOT_SOURCE + GEN_IMPORT).encode("utf-8"),
            "Demo/ProbeSelfTest.lean": ps.FIXTURE.replace("@L@", LIB).encode("utf-8"),
            "DemoGen/ProbeSelfTest.lean": ps.GEN_FIXTURE.replace("@L@", LIB).encode("utf-8"),
        }
        self.assertEqual(texts, expected_texts, f"the four files at the planted build: expected {expected_texts!r}, observed {texts!r}")
        self.assertIs(restored, True, "the tree after the run is not the tree of before")

    def test_library_root_with_a_generated_library_line_plants_one_module_and_builds_the_library_alone(self) -> None:
        outcome, calls, seen, restored = self.run_model(PLANTED_FAILURES, model_map=False)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        expected_calls = [CACHE_CHECK, ["build", "DemoLint"], ["build", "Demo"], ["build", "Demo"]]
        self.assertEqual(calls, expected_calls, f"expected the lake calls {expected_calls!r}, observed {calls!r}")
        got = (seen[0].get("DemoGen.lean"), "DemoGen/ProbeSelfTest.lean" in seen[0], "Demo/ProbeSelfTest.lean" in seen[0])
        expected = (GEN_ROOT_SOURCE.encode("utf-8"), False, True)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertIs(restored, True, "the tree after the run is not the tree of before")

    def test_generated_plant_that_print_axioms_does_not_report_is_a_problem_in_a_model_root(self) -> None:
        outcome, _, _, _ = self.run_model(PLANTED_FAILURES)
        expected = [f"`DemoGen.ProbeSelfTest.{name}`: planted but not reported by print_axioms" for name in GEN_AXIOM_NAMES]
        expected += [
            "`DemoGen.ProbeSelfTest.genOpaque`: planted with the kind opaque, print_axioms reported no kind",
            "`DemoGen.ProbeSelfTest.genPartial`: planted with the kind opaque, partial, print_axioms reported no kind",
        ]
        self.assertEqual(outcome, expected, f"expected {expected!r}, observed {outcome!r}")

    def test_generated_lines_of_print_axioms_are_not_planted_in_a_library_root(self) -> None:
        outcome, _, _, _ = self.run_model(MODEL_FAILURES, model_map=False)
        expected = [f"`DemoGen.ProbeSelfTest.{name}`: reported by print_axioms but not planted" for name in GEN_AXIOM_NAMES]
        expected += [f"`DemoGen.ProbeSelfTest.{name}`: kind {kinds} reported by print_axioms but not planted" for name, kinds in GEN_KIND_ROWS]
        self.assertEqual(outcome, expected, f"expected {expected!r}, observed {outcome!r}")

    def test_line_of_the_generated_control_or_another_failure_is_a_problem(self) -> None:
        mismatch = "`DemoGen.ProbeSelfTest.genThm`: source theorem of the library that check_theorem_map does not scan"
        for line, problem in (
            (gen_kind_line("genRec", "partial"), "`DemoGen.ProbeSelfTest.genRec`: kind partial reported by print_axioms but not planted"),
            (gen_kind_line("genRec._unsafe_rec", "partial"), "`DemoGen.ProbeSelfTest.genRec._unsafe_rec`: kind partial reported by print_axioms but not planted"),
            (mismatch, f"unexpected print_axioms failure: {mismatch}"),
        ):
            with self.subTest(line=line):
                outcome, _, _, restored = self.run_model([*MODEL_FAILURES, line])
                self.assertEqual(outcome, [problem], f"expected {[problem]!r}, observed {outcome!r}")
                self.assertIs(restored, True, "the tree after the run is not the tree of before")

    def test_generated_fixture_holds_two_axiom_plants_two_kind_plants_and_one_control(self) -> None:
        text = ps.GEN_FIXTURE
        lines = (
            "namespace @L@Gen.ProbeSelfTest\n",
            "def genSorry : Nat := sorry\n",
            "theorem genThm : (1 : Nat) = 2 := sorry\n",
            "opaque genOpaque : Nat\n",
            "partial def genPartial (n : Nat) : Nat := genPartial (n + 1)\n",
            "def genRec : Nat → Nat\n",
            "end @L@Gen.ProbeSelfTest\n",
        )
        counts = [text.count(line) for line in lines]
        self.assertEqual(counts, [1] * len(lines), f"expected each line one time, observed {counts} in {text!r}")
        got = (sorted(ps.GEN_PLANTED), sorted((name, sorted(kinds)) for name, kinds in ps.GEN_KIND_PLANTED.items()), ps.GEN_IMPORT)
        expected = (
            ["@L@Gen.ProbeSelfTest.genSorry", "@L@Gen.ProbeSelfTest.genThm"],
            [("@L@Gen.ProbeSelfTest.genOpaque", ["opaque"]), ("@L@Gen.ProbeSelfTest.genPartial", ["opaque", "partial"])],
            "public import @L@Gen.ProbeSelfTest\n",
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def refused(self, prepare: object, patch: object = None) -> tuple[int, str, str, list[list[str]], int, bool]:
        """`ps.main` on the tree of `model_root` after `prepare(root)`, inside the context manager
        `patch(root)` when it is given: the exit code, stdout with the path of `root` as `ROOT`, stderr, the
        lake calls, the number of `pa.check` calls, and whether the tree afterwards is the tree of before."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            prepare(root)
            before = tree_bytes(root)
            lake = FakeLake(0)
            check = mock.Mock(return_value=(0, MODEL_FAILURES))
            with contextlib.ExitStack() as stack:
                if patch is not None:
                    stack.enter_context(patch(root))
                stack.enter_context(mock.patch.object(ps.pa, "run_lake", lake))
                stack.enter_context(mock.patch.object(ps.pa, "check", check))
                code, out, err = main_output(["probe_selftest.py", str(root)])
            return code, out.replace(str(root), "ROOT"), err, lake.calls, check.call_count, tree_bytes(root) == before

    def test_path_of_the_generated_plant_that_does_not_fit_is_one_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        no_anchor = "the root file has no `public import` line and no `module` line"
        gen_fixture = "ROOT/lean/DemoGen/ProbeSelfTest.lean"
        cases = (
            ("a fixture file", lambda root: (root / "lean" / "DemoGen" / "ProbeSelfTest.lean").write_text("-- kept\n", encoding="utf-8"), f"{gen_fixture} already exists; refusing to overwrite it"),
            ("a fixture folder", lambda root: (root / "lean" / "DemoGen" / "ProbeSelfTest.lean").mkdir(), f"{gen_fixture} already exists; refusing to overwrite it"),
            ("a fixture symlink", lambda root: os.symlink(root / "nothing.lean", root / "lean" / "DemoGen" / "ProbeSelfTest.lean"), f"{gen_fixture} already exists; refusing to overwrite it"),
            ("no root file", lambda root: (root / "lean" / "DemoGen.lean").unlink(), "ROOT/lean/DemoGen.lean: missing"),
            ("a root file that is not UTF-8", lambda root: (root / "lean" / "DemoGen.lean").write_bytes(b"module\n\xff"), "ROOT/lean/DemoGen.lean: is not UTF-8"),
            ("a root file with no anchor", lambda root: (root / "lean" / "DemoGen.lean").write_text("/-! doc -/\n", encoding="utf-8"), f"ROOT/lean/DemoGen.lean: {no_anchor}"),
        )
        for case, prepare, line in cases:
            with self.subTest(case=case):
                got = self.refused(prepare)
                expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0, True)
                self.assertEqual(got, expected, f"{case}: expected {expected!r}, observed {got!r}")

    def test_line_of_the_library_plant_comes_before_the_line_of_the_generated_plant(self) -> None:
        def prepare(root: Path) -> None:
            (root / "lean" / "Demo").mkdir()
            (root / "lean" / "Demo" / "ProbeSelfTest.lean").write_text("-- kept\n", encoding="utf-8")
            (root / "lean" / "DemoGen" / "ProbeSelfTest.lean").write_text("-- kept\n", encoding="utf-8")

        got = self.refused(prepare)
        line = "ROOT/lean/Demo/ProbeSelfTest.lean already exists; refusing to overwrite it"
        expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0, True)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_path_of_the_generated_plant_that_cannot_be_examined_is_one_line(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on the fixture path of the generated library, then
        `os.stat` on lean/DemoGen.lean, then `os.stat` on MODEL_MAP.md."""
        for name, link in (("lean/DemoGen/ProbeSelfTest.lean", True), ("lean/DemoGen.lean", False), ("MODEL_MAP.md", False)):
            with self.subTest(name=name):
                got = self.refused(lambda root: None, lambda root, name=name, link=link: denied(root / name, link=link))
                expected = (1, f"ROOT/{name}: cannot be read (PermissionError)\nprobe_selftest: 1 problem(s)\n", "", [], 0, True)
                self.assertEqual(got, expected, f"{name}: expected {expected!r}, observed {got!r}")

    def test_model_root_with_no_one_library_line_of_the_generated_library_is_one_line(self) -> None:
        for gen_lines in (0, 2):
            with self.subTest(gen_lines=gen_lines):
                text = model_lakefile("Demo", gen_lines)
                got = self.refused(lambda root, text=text: (root / "lean" / "lakefile.lean").write_text(text, encoding="utf-8"))
                line = f"ROOT/lean/lakefile.lean: {gen_lines} lean_lib line(s) with the name `DemoGen`, expected exactly 1"
                expected = (1, f"{line}\nprobe_selftest: 1 problem(s)\n", "", [], 0, True)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_failed_restoring_step_of_one_plant_does_not_skip_the_steps_of_the_other_or_the_build(self) -> None:
        real_unlink = Path.unlink
        for folder in ("Demo", "DemoGen"):

            def unlink(self: Path, missing_ok: bool = False, folder: str = folder) -> None:
                real_unlink(self, missing_ok=missing_ok)
                if self.name == "ProbeSelfTest.lean" and self.parent.name == folder:
                    raise OSError("unlink broke")

            lake = FakeLake(0)
            with self.subTest(folder=folder), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root)
                before = tree_bytes(root)
                with (
                    mock.patch.object(ps.pa, "run_lake", lake),
                    mock.patch.object(ps.pa, "check", return_value=(0, MODEL_FAILURES)),
                    mock.patch.object(Path, "unlink", unlink),
                    self.assertRaises(OSError) as raised,
                ):
                    ps.run(root)
                got = (str(raised.exception), lake.calls[3:], tree_bytes(root) == before)
                expected = ("unlink broke", [MODEL_BUILD], True)
                self.assertEqual(got, expected, f"{folder}: expected {expected!r}, observed {got!r}")

    def test_failed_build_with_the_fixtures_restores_both_plants(self) -> None:
        lake = FakeLake(0, {2: 1})
        check = mock.Mock(return_value=(0, MODEL_FAILURES))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_root(root)
            before = tree_bytes(root)
            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                outcome = ps.run(root)
            got = (outcome, check.call_count, lake.calls[2:], tree_bytes(root) == before)
        expected = (["lake build (with the fixture) failed (1):\nouterr"], 0, [MODEL_BUILD, MODEL_BUILD], True)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_build_takes_each_target_in_one_lake_call(self) -> None:
        lake = FakeLake(0)
        with mock.patch.object(ps.pa, "run_lake", lake):
            failures = ps.build(Path("lean"), "x", "DemoGen", "Demo")
        self.assertEqual((lake.calls, failures), ([MODEL_BUILD], []), f"observed {(lake.calls, failures)!r}")

    def test_line_of_exit_0_counts_the_plants_of_a_model_root_and_of_a_library_root(self) -> None:
        for model_map, line in ((True, "probe_selftest: ok (8 axiom plants, 8 kind plants reported)\n"), (False, "probe_selftest: ok (6 axiom plants, 6 kind plants reported)\n")):
            with self.subTest(model_map=model_map), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root, model_map)
                with mock.patch.object(ps, "run", return_value=[]):
                    got = main_output(["probe_selftest.py", str(root)])
                self.assertEqual(got, (0, line, ""), f"MODEL_MAP.md {model_map}: expected {(0, line, '')!r}, observed {got!r}")


SIGNAL_CHILD = """\
import os
import signal
import subprocess
import sys
from pathlib import Path
from unittest import mock

sys.path.insert(0, sys.argv[1])
import probe_selftest as ps

root, signum = Path(sys.argv[2]), getattr(signal, sys.argv[3])
calls = []


def lake(args, lean_dir, env=None):
    calls.append(args)
    if len(calls) == 3:
        os.kill(os.getpid(), signum)
    return subprocess.CompletedProcess(["lake", *args], 0, "out", "err")


with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", return_value=(0, [])):
    sys.exit(ps.main(["probe_selftest.py", str(root)]))
"""
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT)


class Signals(unittest.TestCase):
    def test_signal_at_the_build_with_the_fixtures_restores_the_tree_of_a_library_root_and_of_a_model_root(self) -> None:
        """A child process runs `ps.main` with a `run_lake` that sends the signal to that process at its third
        call, the build with the fixtures."""
        scripts = str(Path(ps.__file__).resolve().parent)
        for model_map in (False, True):
            for signum in SIGNALS:
                with self.subTest(model_map=model_map, signal=signum.name), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp).resolve()
                    model_root(root, model_map)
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

    def run_marked(self, lake: object, unlink: object = Path.unlink) -> tuple[object, list[int], list[bool], bool]:
        """`ps.run` on the tree of `model_root` with `pa.run_lake` = `lake`, `Path.unlink` = `unlink` and a
        handler of this test for each signal of `SIGNALS`: what it returned or raised, the signals that the
        handlers of this test got, whether each signal has that handler afterwards, and whether the tree
        afterwards is the tree of before."""
        unhandled: list[int] = []
        marks = {signum: (lambda number, frame: unhandled.append(number)) for signum in SIGNALS}
        before = {signum: signal.signal(signum, marks[signum]) for signum in SIGNALS}
        try:
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_root(root)
                tree = tree_bytes(root)
                try:
                    with (
                        mock.patch.object(ps.pa, "run_lake", lake),
                        mock.patch.object(ps.pa, "check", return_value=(0, MODEL_FAILURES)),
                        mock.patch.object(Path, "unlink", unlink),
                    ):
                        outcome: object = ps.run(root)
                except BaseException as e:
                    outcome = e
                kept = [signal.getsignal(signum) is marks[signum] for signum in SIGNALS]
                return outcome, unhandled, kept, tree_bytes(root) == tree
        finally:
            for signum, handler in before.items():
                signal.signal(signum, handler)

    def test_three_signals_have_the_handler_of_with_plants_at_the_build_with_the_fixtures_and_their_own_after_the_run(self) -> None:
        lake = FakeLake(0)
        during: list[list[object]] = []

        def recording(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if len(lake.calls) == 2:
                during.append([signal.getsignal(signum) for signum in SIGNALS])
            return lake(args, lean_dir, env)

        got = (*self.run_marked(recording), during)
        expected = ([], [], [True, True, True], True, [[ps.terminate] * 3])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_signal_during_a_restoring_step_is_raised_after_the_steps_with_the_number_of_the_first_one(self) -> None:
        real_unlink = Path.unlink
        for first, second in ((signal.SIGHUP, signal.SIGQUIT), (signal.SIGQUIT, signal.SIGTERM), (signal.SIGTERM, signal.SIGHUP)):
            lake = FakeLake(0)

            def unlink(self: Path, missing_ok: bool = False, first: int = first, second: int = second) -> None:
                if self.name == "ProbeSelfTest.lean":
                    os.kill(os.getpid(), first if self.parent.name == "Demo" else second)
                real_unlink(self, missing_ok=missing_ok)

            with self.subTest(first=first.name):
                outcome, unhandled, kept, restored = self.run_marked(lake, unlink)
                got = (type(outcome).__name__, getattr(outcome, "code", None), unhandled, kept, restored, lake.calls[3:])
                expected = ("SystemExit", 128 + first, [], [True, True, True], True, [MODEL_BUILD])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `ps.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = ps.main(argv)
    return code, out.getvalue(), err.getvalue()


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        with mock.patch.object(ps, "run", side_effect=AssertionError("run ran")):
            got = main_output(["probe_selftest.py", "root", "more"])
        expected = (2, "", "Usage: probe_selftest.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(ps.__file__).resolve())
            for script in scripts:
                run = mock.Mock(return_value=[])
                with self.subTest(script=script), mock.patch.object(ps, "__file__", script), mock.patch.object(ps, "run", run):
                    got = (main_output(["probe_selftest.py"]), run.call_args_list)
                    expected = ((0, "probe_selftest: ok (6 axiom plants, 6 kind plants reported)\n", ""), [mock.call(root)])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        run = mock.Mock(return_value=["x"])
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(ps, "run", run):
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = (main_output(["probe_selftest.py", str(link)]), run.call_args_list)
        expected = ((1, "x\nprobe_selftest: 1 problem(s)\n", ""), [mock.call(real)])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with mock.patch.object(ps, "run", return_value=["unused ∀ binder"]), contextlib.redirect_stdout(out):
            code = ps.main(["probe_selftest.py", "root"])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"unused \\u2200 binder\nprobe_selftest: 1 problem(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
