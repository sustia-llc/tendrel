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
from test_lakefile_names import ascii_stdout, linked_lean, linked_script, tree_bytes, write_lakefile  # noqa: E402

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
        self.assertEqual(seen, [source, planted, source], f"lean/Demo.lean at each lake call: {seen}")
        self.assertEqual(restored, source, f"lean/Demo.lean after run: {restored!r}")

    def test_builds_linter_then_library_twice_and_restores_the_tree(self) -> None:
        lake = FakeLake(0)
        with tempfile.TemporaryDirectory() as tmp:
            lean = write_lakefile(Path(tmp)).parent
            root_file = lean / "Demo.lean"
            root_file.write_text(ROOT_SOURCE, encoding="utf-8")
            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", return_value=(0, [])):
                ps.run(Path(tmp))
            restored = root_file.read_text(encoding="utf-8")
            leftovers = sorted(p.name for p in lean.iterdir())
        self.assertEqual(
            lake.calls, [["build", "DemoLint"], ["build", "Demo"], ["build", "Demo"]], f"lake calls were {lake.calls}"
        )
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
        lake = FakeLake(0, {1: 1})
        check = mock.Mock(return_value=(0, []))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        expected = ["lake build (with the fixture) failed (1):\nouterr"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")
        self.assertEqual(check.call_count, 0, f"pa.check ran {check.call_count} time(s) after a failed planted build")
        self.assertEqual(lake.calls[2:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_raising_check_restores_the_tree(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(side_effect=RuntimeError("probe broke"))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, RuntimeError, f"run returned or raised {outcome!r}")
        self.assertEqual(str(outcome), "probe broke", f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_sigterm_during_the_planted_build_restores_the_tree(self) -> None:
        lake = FakeLake(0)

        def killing(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            result = lake(args, lean_dir, env)
            if len(lake.calls) == 2:
                os.kill(os.getpid(), signal.SIGTERM)
            return result

        check = mock.Mock(return_value=(0, []))
        outcome, restored, leftovers, handler = self.run_in_tree(killing, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        self.assertEqual(outcome.code, 128 + signal.SIGTERM, f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def killing_unlink(self) -> object:
        """A `Path.unlink` that sends SIGTERM to this process before it unlinks the fixture."""
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "ProbeSelfTest.lean":
                os.kill(os.getpid(), signal.SIGTERM)
            real_unlink(self, missing_ok=missing_ok)

        return unlink

    def test_sigterm_during_a_restoring_step_is_raised_after_the_steps(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        with mock.patch.object(Path, "unlink", self.killing_unlink()):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        self.assertEqual(outcome.code, 128 + signal.SIGTERM, f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Demo"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_build_is_a_note_on_the_deferred_sigterm_exit(self) -> None:
        lake = FakeLake(0, {2: 1})
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        with mock.patch.object(Path, "unlink", self.killing_unlink()):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        notes = getattr(outcome, "__notes__", [])
        expected = ["while restoring the tree: lake build (after restoring) failed (1):\nouterr"]
        self.assertEqual(notes, expected, f"notes on {outcome!r}: expected {expected}, observed {notes}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_build_is_a_note_on_the_raised_exception(self) -> None:
        lake = FakeLake(0, {2: 1})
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
        self.assertEqual(lake.calls[2:], [["build", "Demo"]], f"lake calls were {lake.calls}")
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
        fixture and of the root file at the second lake call, and the tree afterwards."""
        seen: list[tuple[str, str]] = []
        lake = FakeLake(0)

        def recording(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if len(lake.calls) == 1:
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
        expected_calls = [["build", "OtherLint"], ["build", "Other"], ["build", "Other"]]
        self.assertEqual(calls, expected_calls, f"expected {expected_calls}, observed {calls}")
        self.assertEqual(len(seen), 1, f"expected 1 read at the second lake call, observed {len(seen)}")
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
