#!/usr/bin/env python3
"""Unit tests for print_axioms (no Lean needed)."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import print_axioms as pa  # noqa: E402

SOURCE = """namespace Tendrel
@[reassoc]
theorem compId : True := trivial
theorem «odd name» : True := trivial
instance : Nonempty Nat := ⟨0⟩
alias plainAlias := compId
/-- theorem in a docstring -/
def d : Nat := 0
end Tendrel
""".splitlines()


def const(name: str, ranges: tuple[int, int, int, int, int, int] | None, theorem: bool = True, axioms: tuple[str, ...] = ()) -> pa.Const:
    return pa.Const(name, "Tendrel", theorem, ranges, axioms)


ALLOWED_ROW = "ALLOWED\tQuot.sound,Classical.choice,propext"


def probe(*lines: str, allowed: bool = True) -> pa.ProbeResult:
    return pa.parse_output("".join(f"{line}\n" for line in ((ALLOWED_ROW,) if allowed else ()) + lines))


class ParseOutput(unittest.TestCase):
    def test_modules_and_consts(self) -> None:
        r = probe(
            "MODULE\tTendrel",
            "CONST\tTendrel.a\tTendrel\ttrue\t2:0:3:8:3:14\tpropext,Quot.sound",
            "CONST\tTendrel.Box.mk.inj\tTendrel\ttrue\t-\t",
        )
        self.assertEqual(r.modules, {"Tendrel"})
        self.assertEqual(r.consts[0], pa.Const("Tendrel.a", "Tendrel", True, (2, 0, 3, 8, 3, 14), ("propext", "Quot.sound")))
        self.assertEqual(r.consts[1].ranges, None)

    def test_unrelated_lines_ignored(self) -> None:
        r = pa.parse_output("warning: something\nCONSTANT\ta\tb\nCONST\nMODULES\tTendrel\n")
        got = (r.modules, r.consts, r.allowed, r.skipped, r.mathlib, r.malformed)
        self.assertEqual(got, (set(), [], None, [], {}, []), f"observed {got}")

    def test_row_with_the_wrong_field_count_is_malformed(self) -> None:
        lines = [
            "CONST\ttoo\tfew",
            "CONST\ta\tb\ttrue\t-\t\textra",
            "MODULE\tTendrel\textra",
            "ALLOWED\ta\tb",
            "SKIP\tTendrel.a",
            "MATHLIB\tFoo.bar",
        ]
        for line in lines:
            with self.subTest(line=line):
                r = pa.parse_output(f"{line}\n")
                got = (r.modules, r.consts, r.allowed, r.skipped, r.mathlib, r.malformed)
                self.assertEqual(got, (set(), [], None, [], {}, [line]), f"{line!r}: observed {got}")
        failures = pa.evaluate(probe("MODULE\tTendrel", "CONST\ttoo\tfew"), ["Tendrel"], [], set())
        expected = ["probe printed a `CONST` row with the wrong field count: 'CONST\\ttoo\\tfew'"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_skip_row_fails(self) -> None:
        r = probe("MODULE\tTendrel", "SKIP\tTendrel.gone\tTendrel")
        self.assertEqual(r.skipped, [("Tendrel.gone", "Tendrel")], f"observed {r.skipped}")
        failures = pa.evaluate(r, ["Tendrel"], [], set())
        expected = ["`Tendrel.gone`: constant of module `Tendrel` that the environment of the probe does not hold"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_probe_prints_a_skip_row_where_find_misses(self) -> None:
        self.assertIn('let some ci := env.find? n\n          | do\n            IO.println s!"SKIP\\t{n}\\t{m}"\n', pa.PROBE)

    def test_mathlib_rows(self) -> None:
        r = probe("MATHLIB\tFoo.bar\ttrue", "MATHLIB\tFoo.baz\tfalse")
        self.assertEqual(r.mathlib, {"Foo.bar": True, "Foo.baz": False}, f"observed {r.mathlib}")

    def test_allowed_row(self) -> None:
        self.assertEqual(probe().allowed, frozenset({"propext", "Classical.choice", "Quot.sound"}))


class SourceTheorem(unittest.TestCase):
    def test_theorem_with_attribute_above_is_source(self) -> None:
        self.assertTrue(pa.is_source_theorem(const("Tendrel.compId", (2, 0, 3, 8, 3, 14)), SOURCE))

    def test_guillemet_theorem_is_source(self) -> None:
        self.assertTrue(pa.is_source_theorem(const("Tendrel.«odd name»", (4, 0, 4, 8, 4, 18)), SOURCE))

    def test_attribute_generated_lemma_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Tendrel.compId_assoc", (2, 2, 2, 2, 2, 9)), SOURCE))

    def test_prop_instance_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Tendrel.instNonemptyNat", (5, 0, 5, 0, 5, 8)), SOURCE))

    def test_alias_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Tendrel.plainAlias", (6, 0, 6, 6, 6, 16)), SOURCE))

    def test_keyword_inside_docstring_does_not_count(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Tendrel.d", (7, 0, 8, 4, 8, 5)), SOURCE))

    def test_no_ranges_or_not_theorem_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Tendrel.compId", None), SOURCE))
        self.assertFalse(pa.is_source_theorem(const("Tendrel.compId", (2, 0, 3, 8, 3, 14), theorem=False), SOURCE))


class Evaluate(unittest.TestCase):
    def test_disallowed_axiom_fails_with_display_name(self) -> None:
        r = probe("MODULE\tTendrel", "CONST\t_private.Tendrel.0.Tendrel.h\tTendrel\ttrue\t-\tsorryAx")
        failures = pa.evaluate(r, ["Tendrel"], [], set())
        self.assertEqual(failures, ["`Tendrel.h`: depends on sorryAx (allowed: Classical.choice, Quot.sound, propext)"])

    def test_native_decide_axiom_fails(self) -> None:
        r = probe("MODULE\tTendrel", "CONST\tTendrel.d\tTendrel\tfalse\t-\tTendrel.d._native.native_decide.ax_1_1")
        failures = pa.evaluate(r, ["Tendrel"], [], set())
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("native_decide", failures[0])

    def test_orphan_module_fails(self) -> None:
        failures = pa.evaluate(probe("MODULE\tTendrel"), ["Tendrel", "Tendrel.Orphan"], [], set())
        self.assertEqual(failures, ["`Tendrel.Orphan`: library file is not imported (transitively) by lean/Tendrel.lean"])

    def test_scanned_name_not_a_source_theorem_fails(self) -> None:
        failures = pa.evaluate(probe("MODULE\tTendrel"), ["Tendrel"], ["Tendrel.a", "Tendrel.ghost"], {"Tendrel.a"})
        self.assertEqual(failures, ["`Tendrel.ghost`: scanned as a theorem by check_theorem_map but is not a source theorem of the library"])

    def test_source_theorem_missed_by_scanner_fails(self) -> None:
        failures = pa.evaluate(probe("MODULE\tTendrel"), ["Tendrel"], ["Tendrel.a"], {"Tendrel.a", "Tendrel.missed"})
        self.assertEqual(failures, ["`Tendrel.missed`: source theorem of the library that check_theorem_map does not scan"])

    def test_missing_allowed_row_fails(self) -> None:
        r = probe("MODULE\tTendrel", "CONST\tTendrel.a\tTendrel\ttrue\t-\tpropext", allowed=False)
        failures = pa.evaluate(r, ["Tendrel"], ["Tendrel.a"], {"Tendrel.a"})
        self.assertEqual(failures[0], "probe printed no ALLOWED row (Tendrel.Linter.allowedAxioms)", failures)
        self.assertEqual(len(failures), 2, failures)

    def test_empty_allowed_row_fails(self) -> None:
        r = pa.parse_output("ALLOWED\t\nMODULE\tTendrel\n")
        self.assertEqual(pa.evaluate(r, ["Tendrel"], [], set()), ["Tendrel.Linter.allowedAxioms is empty"])

    def test_clean_probe_passes(self) -> None:
        r = probe("MODULE\tTendrel", "MODULE\tTendrel.X", "CONST\tTendrel.a\tTendrel.X\ttrue\t-\tpropext")
        self.assertEqual(pa.evaluate(r, ["Tendrel", "Tendrel.X"], ["Tendrel.a"], {"Tendrel.a"}), [])


NOT_A_CONSTANT = "is not a constant of a `Tendrel` / `Tendrel.*` module"
NOT_IN_PROBE_ENV = "is not a constant of the environment of the probe"


def lake_ok(output: str):
    def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

    return fake_run_lake


class MapRows(unittest.TestCase):
    def test_stale_id_fails_with_name_and_line(self) -> None:
        r = probe("MODULE\tTendrel", "CONST\tTendrel.instCopy\tTendrel\tfalse\t-\t")
        failures = pa.unresolved_rows(r, {"Tendrel.instCopy": 43, "Tendrel.instCopyRenamed": 44})
        self.assertEqual(failures, [f"THEOREM_MAP.md:44: `Tendrel.instCopyRenamed` {NOT_A_CONSTANT}"])

    def test_mathlib_row_is_skipped(self) -> None:
        self.assertEqual(pa.unresolved_rows(probe(), {"mathlib:Foo.bar": 3}), [])

    def test_mathlib_row_resolves_through_its_probe_row(self) -> None:
        rows = {"Tendrel.a": 3, "mathlib:Foo.bar": 4, "mathlib:Foo.baz'": 5}
        held = probe("MATHLIB\tFoo.bar\ttrue", "MATHLIB\tFoo.baz'\ttrue")
        self.assertEqual(pa.unresolved_mathlib_rows(held, rows), [], "both names held")
        cases = (
            (probe("MATHLIB\tFoo.bar\tfalse", "MATHLIB\tFoo.baz'\ttrue"), 4, "mathlib:Foo.bar"),
            (probe("MATHLIB\tFoo.baz'\ttrue"), 4, "mathlib:Foo.bar"),
            (probe("MATHLIB\tFoo.bar\ttrue"), 5, "mathlib:Foo.baz'"),
        )
        for result, line, lean_id in cases:
            with self.subTest(mathlib=result.mathlib):
                failures = pa.unresolved_mathlib_rows(result, rows)
                expected = [f"THEOREM_MAP.md:{line}: `{lean_id}` {NOT_IN_PROBE_ENV}"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_mathlib_row_that_is_not_a_lean_name_fails(self) -> None:
        for lean_id in ("mathlib:", "mathlib:Foo bar", 'mathlib:Foo."x', "mathlib:Foo..bar", "mathlib:1.x"):
            with self.subTest(lean_id=lean_id):
                self.assertEqual(pa.mathlib_names({lean_id: 3}), ({}, {}), f"{lean_id!r} has a name or a failure")
                failures = pa.unresolved_mathlib_rows(probe(), {lean_id: 3})
                expected = [f"THEOREM_MAP.md:3: `{lean_id}`: the text after `mathlib:` is not a Lean name"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_mathlib_row_with_a_guillemet_component_resolves_through_the_row_of_its_written_name(self) -> None:
        for name in ("Foo.«a.b»", "Foo.«odd name»", "«Foo»", 'Foo.«a"b»', "Foo.«a\\b»"):
            with self.subTest(name=name):
                lean_id = f"mathlib:{name}"
                rows = {"mathlib:Foo.bar": 6, lean_id: 7}
                got = pa.mathlib_names(rows)
                self.assertEqual(got, ({"mathlib:Foo.bar": "Foo.bar", lean_id: name}, {}), f"{name!r}: observed {got}")
                held = probe("MATHLIB\tFoo.bar\ttrue", f"MATHLIB\t{name}\ttrue")
                failures = pa.unresolved_mathlib_rows(held, rows)
                self.assertEqual(failures, [], f"{name!r} held: expected [], observed {failures}")
                flattened = name.replace("«", "").replace("»", "")
                expected = [f"THEOREM_MAP.md:7: `{lean_id}` {NOT_IN_PROBE_ENV}"]
                for label, row in (("not held", f"MATHLIB\t{name}\tfalse"), ("flattened", f"MATHLIB\t{flattened}\ttrue")):
                    failures = pa.unresolved_mathlib_rows(probe("MATHLIB\tFoo.bar\ttrue", row), rows)
                    self.assertEqual(failures, expected, f"{name!r} {label}: expected {expected}, observed {failures}")

    def test_mathlib_row_with_a_tab_is_rejected(self) -> None:
        held = probe("MATHLIB\tFoo.bar\ttrue")
        for lean_id in ("mathlib:Foo.«a\tb»", "mathlib:Foo.a\tb"):
            with self.subTest(lean_id=lean_id):
                rows = {"mathlib:Foo.bar": 6, lean_id: 7}
                expected = f"THEOREM_MAP.md:7: `{lean_id}`: print_axioms does not accept a tab in an id"
                got = pa.mathlib_names(rows)
                self.assertEqual(
                    got, ({"mathlib:Foo.bar": "Foo.bar"}, {lean_id: expected}), f"{lean_id!r}: observed {got}"
                )
                failures = pa.unresolved_mathlib_rows(held, rows)
                self.assertEqual(failures, [expected], f"{lean_id!r}: expected {[expected]}, observed {failures}")

    def test_check_sends_a_guillemet_mathlib_id_to_the_probe_unchanged(self) -> None:
        table = (
            "| Lean id | Rust test | anchor |\n|---|---|---|\n"
            "| mathlib:Foo.bar | — | — |\n"
            "| mathlib:Foo.«a.b» | — | — |\n"
            "| mathlib:Foo.«odd name» | — | — |\n"
            "| mathlib:Foo.«g.one» | — | — |\n"
        )
        output = (
            f"{ALLOWED_ROW}\nMODULE\tTendrel\nMATHLIB\tFoo.bar\ttrue\nMATHLIB\tFoo.«a.b»\ttrue\n"
            "MATHLIB\tFoo.«odd name»\ttrue\nMATHLIB\tFoo.g.one\ttrue\nMATHLIB\tFoo.«g.one»\tfalse\n"
        )
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        sent = (
            pa.PROBE
            + '  for s in (["Foo.bar", "Foo.«a.b»", "Foo.«g.one»", "Foo.«odd name»"] : List String) do\n'
            + '    IO.println s!"MATHLIB\\t{s}\\t{env.contains s.toName}"\n'
        )
        self.assertEqual(probes, [sent], f"expected {[sent]}, probes elaborated: {probes}")
        expected = [f"THEOREM_MAP.md:6: `mathlib:Foo.«g.one»` {NOT_IN_PROBE_ENV}"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_check_keeps_a_mathlib_id_with_a_tab_out_of_the_probe(self) -> None:
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| mathlib:Foo.bar | — | — |\n| mathlib:Foo.«a\tb» | — | — |\n"
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\nMATHLIB\tFoo.bar\ttrue\n"
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(probes, [pa.probe_source(["Foo.bar"])], f"probes elaborated: {probes}")
        expected = ["THEOREM_MAP.md:4: `mathlib:Foo.«a\tb»`: print_axioms does not accept a tab in an id"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_probe_source_keeps_guillemets_and_escapes_a_quote_and_a_backslash(self) -> None:
        row = '    IO.println s!"MATHLIB\\t{s}\\t{env.contains s.toName}"\n'
        cases = (
            (
                ["Foo.missing", "Foo.«a.b»", "Foo.«odd name»"],
                '  for s in (["Foo.missing", "Foo.«a.b»", "Foo.«odd name»"] : List String) do\n',
            ),
            (['Foo.«a"b»', "Foo.«a\\b»"], '  for s in (["Foo.«a\\"b»", "Foo.«a\\\\b»"] : List String) do\n'),
        )
        for names, loop in cases:
            with self.subTest(names=names):
                tail = pa.probe_source(names).removeprefix(pa.PROBE)
                self.assertEqual(tail, loop + row, f"expected {loop + row!r}, observed {tail!r}")

    def test_probe_source_prints_a_mathlib_row_per_name(self) -> None:
        source = pa.probe_source(["Foo.bar", 'odd"\\name'])
        self.assertTrue(source.startswith(pa.PROBE), "the probe does not start with PROBE")
        tail = source.removeprefix(pa.PROBE)
        expected = (
            '  for s in (["Foo.bar", "odd\\"\\\\name"] : List String) do\n'
            '    IO.println s!"MATHLIB\\t{s}\\t{env.contains s.toName}"\n'
        )
        self.assertEqual(tail, expected, f"expected {expected!r}, observed {tail!r}")

    def test_check_resolves_mathlib_rows_through_the_probe(self) -> None:
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| mathlib:Foo.bar | — | — |\n| mathlib:Foo.baz | — | — |\n"
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\nMATHLIB\tFoo.bar\ttrue\nMATHLIB\tFoo.baz\tfalse\n"
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(probes, [pa.probe_source(["Foo.bar", "Foo.baz"])], f"probes elaborated: {probes}")
        expected = [f"THEOREM_MAP.md:4: `mathlib:Foo.baz` {NOT_IN_PROBE_ENV}"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_library_file_ending_inside_a_comment_fails(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_ok(f"{ALLOWED_ROW}\nMODULE\tTendrel\n")), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("\n/- open\n", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text("| Lean id | Rust test | anchor |\n|---|---|---|\n", encoding="utf-8")
            count, failures = pa.check(root)
            expected = (0, [f"{root / 'lean' / 'Tendrel.lean'}:2: ends inside a block comment"])
        self.assertEqual((count, failures), expected, f"expected {expected}, observed {(count, failures)}")

    def test_constant_outside_tendrel_modules_does_not_resolve(self) -> None:
        r = probe("MODULE\tTendrelLint", "CONST\tTendrel.Linter.allowedAxioms\tTendrelLint\tfalse\t-\t")
        failures = pa.unresolved_rows(r, {"Tendrel.Linter.allowedAxioms": 7})
        self.assertEqual(failures, [f"THEOREM_MAP.md:7: `Tendrel.Linter.allowedAxioms` {NOT_A_CONSTANT}"])

    def test_private_constant_resolves_only_by_its_display_name(self) -> None:
        full = "_private.Tendrel.X.0.Tendrel.h"
        r = probe("MODULE\tTendrel.X", f"CONST\t{full}\tTendrel.X\ttrue\t-\t")
        failures = pa.unresolved_rows(r, {"Tendrel.h": 9, full: 10})
        self.assertEqual(failures, [f"THEOREM_MAP.md:10: `{full}` {NOT_A_CONSTANT}"])

    def test_private_theorem_row_passes_print_axioms_and_check_theorem_map(self) -> None:
        source = "namespace Tendrel\nprivate theorem h : True := trivial\nend Tendrel\n"
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\nCONST\t_private.Tendrel.0.Tendrel.h\tTendrel\ttrue\t2:0:2:16:2:17\t\n"
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| Tendrel.h | crates/p/tests/formalization_lean/a.rs::h | x |\n"
        witness = "/// THEOREM_MAP: Tendrel.h\n#[test]\nfn h() {}\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text(source, encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            (root / "Cargo.toml").write_text('[workspace]\nresolver = "3"\nmembers = ["crates/p"]\n', encoding="utf-8")
            tests = root / "crates" / "p" / "tests" / "formalization_lean"
            tests.mkdir(parents=True)
            (root / "crates" / "p" / "Cargo.toml").write_text('[package]\nname = "p"\nversion = "0.1.0"\n\n[lints]\nworkspace = true\n', encoding="utf-8")
            (tests / "main.rs").write_text("mod a;\n", encoding="utf-8")
            (tests / "a.rs").write_text(witness, encoding="utf-8")
            count, axiom_failures = pa.check(root)
            map_failures = pa.ctm.check(root)
        self.assertEqual((count, axiom_failures, map_failures), (1, [], []))

    def test_written_table_passes_and_each_row_is_checked(self) -> None:
        table = (
            "| Lean id | Rust test | anchor |\n|---|---|---|\n"
            "| Tendrel.instCopy | crates/p/tests/formalization_lean/a.rs::f | x |\n"
            "| mathlib:Foo.bar | — | — |\n"
            "| Tendrel.instMul | crates/p/tests/formalization_lean/a.rs::g | x |\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            map_path = Path(tmp) / "THEOREM_MAP.md"
            map_path.write_text(table, encoding="utf-8")
            rows = {i: line for i, (_, line) in pa.ctm.map_rows(map_path)[0].items()}
        expected = {"Tendrel.instCopy": 3, "mathlib:Foo.bar": 4, "Tendrel.instMul": 5}
        self.assertEqual(rows, expected, f"rows of the written map: expected {expected}, observed {rows}")
        consts = [f"CONST\t{i}\tTendrel.X\tfalse\t-\t" for i in rows]
        self.assertEqual(pa.unresolved_rows(probe("MODULE\tTendrel.X", *consts), rows), [])
        for lean_id, line in rows.items():
            if lean_id.startswith(pa.MATHLIB_PREFIX):
                continue
            rest = [c for c in consts if c.split("\t")[1] != lean_id]
            failures = pa.unresolved_rows(probe("MODULE\tTendrel.X", *rest), rows)
            self.assertEqual(failures, [f"THEOREM_MAP.md:{line}: `{lean_id}` {NOT_A_CONSTANT}"])

    def test_check_reports_stale_row(self) -> None:
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\nCONST\tTendrel.instCopy\tTendrel\tfalse\t-\t\nMATHLIB\tFoo.bar\ttrue\n"
        table = (
            "| Lean id | Rust test | anchor |\n|---|---|---|\n"
            "| Tendrel.instCopy | crates/p/tests/formalization_lean/a.rs::f | x |\n"
            "| mathlib:Foo.bar | — | — |\n"
            "| Tendrel.instCopyRenamed | crates/p/tests/formalization_lean/a.rs::g | x |\n"
        )
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(failures, [f"THEOREM_MAP.md:5: `Tendrel.instCopyRenamed` {NOT_A_CONSTANT}"])

    def test_check_reports_missing_map(self) -> None:
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(failures, [f"{root / 'THEOREM_MAP.md'}: missing"])

    def test_check_reports_malformed_table_line(self) -> None:
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\n"
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| broken row |\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(failures, ["THEOREM_MAP.md:3: table line is not a row `| <id> | <test> | <anchor> |`"])

    def test_check_reports_missing_table_header(self) -> None:
        output = f"{ALLOWED_ROW}\nMODULE\tTendrel\n"
        table = "# THEOREM_MAP\n\n| Rust test | Lean id | anchor |\n|---|---|---|\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
            forwarded = pa.ctm.map_rows(root / "THEOREM_MAP.md")[1]
        self.assertEqual(len(forwarded), 1, f"map_rows failures on a headerless table: expected 1, observed {forwarded}")
        self.assertEqual(failures, forwarded)


class Layout(unittest.TestCase):
    def test_module_names_match_library_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp)
            (lean / "Tendrel.lean").write_text("", encoding="utf-8")
            (lean / "Tendrel" / "Sub").mkdir(parents=True)
            (lean / "Tendrel" / "Sub" / "Leaf.lean").write_text("", encoding="utf-8")
            (lean / "Tendrel" / "Other.lean").write_text("", encoding="utf-8")
            self.assertEqual(pa.module_names(lean), ["Tendrel", "Tendrel.Other", "Tendrel.Sub.Leaf"])

    def test_module_file(self) -> None:
        self.assertEqual(pa.module_file(Path("/l"), "Tendrel"), Path("/l/Tendrel.lean"))
        self.assertEqual(pa.module_file(Path("/l"), "Tendrel.Sub.Leaf"), Path("/l/Tendrel/Sub/Leaf.lean"))


def lake_stale(calls: list[list[str]]):
    def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        calls.append(args)
        return subprocess.CompletedProcess(["lake", *args], 1, "", "stale")

    return fake_run_lake


class Freshness(unittest.TestCase):
    def test_stale_check_targets_tendrel_and_tendrellint(self) -> None:
        calls: list[list[str]] = []
        with mock.patch.object(pa, "run_lake", lake_stale(calls)), tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lean").mkdir()
            (Path(tmp) / "THEOREM_MAP.md").write_text("| Lean id | Rust test | anchor |\n|---|---|---|\n", encoding="utf-8")
            _, failures = pa.check(Path(tmp))
        self.assertEqual(calls, [["build", "--no-build", "Tendrel", "TendrelLint"]], f"lake calls were {calls}")
        self.assertEqual(len(failures), 1, f"failures: {failures}")
        self.assertIn("stale", failures[0])

    def test_stale_build_still_reports_missing_map(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_stale([])), tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lean").mkdir()
            _, failures = pa.check(Path(tmp))
            missing = f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"
        self.assertEqual(len(failures), 2, f"failures: {failures}")
        self.assertIn("stale", failures[0])
        self.assertEqual(failures[1], missing, f"failures: {failures}")

    def test_lake_that_cannot_run_still_reports_missing_map(self) -> None:
        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            raise OSError("no lake")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lean").mkdir()
            _, failures = pa.check(Path(tmp))
            expected = [f"could not run `lake` in {Path(tmp) / 'lean'}: no lake", f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"]
        self.assertEqual(failures, expected)

    def test_failing_probe_still_reports_missing_map(self) -> None:
        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            return subprocess.CompletedProcess(["lake", *args], 1 if args[0] == "env" else 0, "", "boom")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lean").mkdir()
            _, failures = pa.check(Path(tmp))
            expected = ["lean exited 1:\nboom", f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"]
        self.assertEqual(failures, expected)


if __name__ == "__main__":
    unittest.main()
