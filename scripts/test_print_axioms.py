#!/usr/bin/env python3
"""Unit tests for print_axioms (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import print_axioms as pa  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_lean, linked_script, tree_bytes, write_lakefile  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
LIB = "Demo"
PROBE = pa.PROBE.replace("@L@", LIB)

SOURCE = """namespace Demo
@[reassoc]
theorem compId : True := trivial
theorem «odd name» : True := trivial
instance : Nonempty Nat := ⟨0⟩
alias plainAlias := compId
/-- theorem in a docstring -/
def d : Nat := 0
end Demo
""".splitlines()


def const(name: str, ranges: tuple[int, int, int, int, int, int] | None, theorem: bool = True, axioms: tuple[str, ...] = ()) -> pa.Const:
    return pa.Const(name, "Demo", theorem, ranges, axioms, (), ranges is not None)


CONTRACT_ROW = "CONTRACT\tDemo.Linter.allowedAxioms\ttrue"
ALLOWED_ROW = "ALLOWED\tQuot.sound,Classical.choice,propext"


def probe(*lines: str, allowed: bool = True, contract: bool = True) -> pa.ProbeResult:
    head = ((CONTRACT_ROW,) if contract else ()) + ((ALLOWED_ROW,) if allowed else ())
    return pa.parse_output("".join(f"{line}\n" for line in head + lines))


class ParseOutput(unittest.TestCase):
    def test_modules_and_consts(self) -> None:
        r = probe(
            "MODULE\tDemo",
            "CONST\tDemo.a\tDemo\ttrue\t2:0:3:8:3:14\tpropext,Quot.sound\t",
            "CONST\tDemo.Box.mk.inj\tDemo\ttrue\t-\t\t",
        )
        self.assertEqual(r.modules, {"Demo"})
        self.assertEqual(
            r.consts[0], pa.Const("Demo.a", "Demo", True, (2, 0, 3, 8, 3, 14), ("propext", "Quot.sound"), (), True)
        )
        got = (r.consts[1].ranges, r.consts[1].ranged)
        self.assertEqual(got, (None, False), f"expected (None, False), observed {got}")

    def test_seventh_field_of_a_const_row_is_the_kinds_in_the_order_of_the_row(self) -> None:
        r = probe(
            "MODULE\tDemo",
            "CONST\tDemo.p\tDemo\tfalse\t-\t\topaque",
            "CONST\tDemo.p._unsafe_rec\tDemo\tfalse\t-\tpropext\tpartial",
            "CONST\tDemo.q\tDemo\tfalse\t-\t\tunsafe,implemented_by,extern",
            "CONST\tDemo.r\tDemo\tfalse\t-\t\textern,,opaque",
            "CONST\tDemo.s\tDemo\tfalse\t-\tpropext\t",
        )
        got = [(c.name, c.axioms, c.kinds) for c in r.consts]
        expected = [
            ("Demo.p", (), ("opaque",)),
            ("Demo.p._unsafe_rec", ("propext",), ("partial",)),
            ("Demo.q", (), ("unsafe", "implemented_by", "extern")),
            ("Demo.r", (), ("extern", "opaque")),
            ("Demo.s", ("propext",), ()),
        ]
        self.assertEqual((got, r.malformed), (expected, []), f"expected {(expected, [])}, observed {(got, r.malformed)}")

    def test_probe_prints_the_five_kinds_in_their_order_as_the_seventh_field_of_the_const_row(self) -> None:
        expected = (
            "        let kinds : List String :=\n"
            '          (if ci matches .opaqueInfo _ then ["opaque"] else [])\n'
            '            ++ (if ci.isUnsafe then ["unsafe"] else [])\n'
            '            ++ (if ci.isPartial then ["partial"] else [])\n'
            '            ++ (if (Compiler.getImplementedBy? env n).isSome then ["implemented_by"] else [])\n'
            '            ++ (if isExtern env n then ["extern"] else [])\n'
            '        IO.println s!"CONST\\t{n}\\t{m}\\t{thm}\\t{pos}\\t{String.intercalate "," (axs.toList.map toString)}'
            '\\t{String.intercalate "," kinds}"\n'
        )
        observed = pa.PROBE[-len(expected) :]
        self.assertEqual(observed, expected, f"expected the end {expected!r}, observed {observed!r}")
        self.assertEqual(pa.KINDS, ("opaque", "unsafe", "partial", "implemented_by", "extern"), f"observed {pa.KINDS}")

    def test_unrelated_lines_ignored(self) -> None:
        r = pa.parse_output("warning: something\nCONSTANT\ta\tb\nCONST\nMODULES\tDemo\nCONTRACT\nCONTRACTS\ta\ttrue\n")
        got = (r.modules, r.consts, r.allowed, r.contract, r.skipped, r.mathlib, r.malformed)
        self.assertEqual(got, (set(), [], None, None, [], {}, []), f"observed {got}")

    def test_row_with_the_wrong_field_count_is_malformed(self) -> None:
        lines = [
            "CONST\ttoo\tfew",
            "CONST\ta\tb\ttrue\t-\t",
            "CONST\ta\tb\ttrue\t-\tpropext",
            "CONST\ta\tb\ttrue\t-\t\t\textra",
            "MODULE\tDemo\textra",
            "ALLOWED\ta\tb",
            "SKIP\tDemo.a",
            "MATHLIB\tFoo.bar",
            "CONTRACT\ttrue",
            "CONTRACT\tDemo.Linter.allowedAxioms\ttrue\textra",
            "CONTRACT\tDemo.Linter.allowedAxioms\tfalse\textra",
        ]
        for line in lines:
            with self.subTest(line=line):
                r = pa.parse_output(f"{line}\n")
                got = (r.modules, r.consts, r.allowed, r.contract, r.skipped, r.mathlib, r.malformed)
                self.assertEqual(got, (set(), [], None, None, [], {}, [line]), f"{line!r}: observed {got}")
        failures = pa.evaluate(probe("MODULE\tDemo", "CONST\ttoo\tfew"), ["Demo"], [], set(), LIB)
        expected = ["probe printed a `CONST` row with the wrong field count: 'CONST\\ttoo\\tfew'"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_output_lines_are_the_texts_between_newline_characters(self) -> None:
        r = pa.parse_output("MODULE\tDemo\x0cX\nMODULE\tA B\nMATHLIB\tFoo.«a\x85b»\ttrue\nSKIP\tDemo.a\x1cb\tDemo")
        got = (r.modules, r.mathlib, r.skipped, r.malformed)
        expected = ({"Demo\x0cX", "A B"}, {"Foo.«a\x85b»": True}, [("Demo.a\x1cb", "Demo")], [])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_skip_row_fails(self) -> None:
        r = probe("MODULE\tDemo", "SKIP\tDemo.gone\tDemo")
        self.assertEqual(r.skipped, [("Demo.gone", "Demo")], f"observed {r.skipped}")
        failures = pa.evaluate(r, ["Demo"], [], set(), LIB)
        expected = ["`Demo.gone`: constant of module `Demo` that the environment of the probe does not hold"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_probe_prints_a_skip_row_where_find_misses(self) -> None:
        self.assertIn('let some ci := env.find? n\n          | do\n            IO.println s!"SKIP\\t{n}\\t{m}"\n', pa.PROBE)

    def test_mathlib_rows(self) -> None:
        r = probe("MATHLIB\tFoo.bar\ttrue", "MATHLIB\tFoo.baz\tfalse")
        self.assertEqual(r.mathlib, {"Foo.bar": True, "Foo.baz": False}, f"observed {r.mathlib}")

    def test_allowed_row(self) -> None:
        self.assertEqual(probe().allowed, frozenset({"propext", "Classical.choice", "Quot.sound"}))

    def test_contract_row(self) -> None:
        for text, expected in (
            ("CONTRACT\tDemo.Linter.allowedAxioms\ttrue\n", True),
            ("CONTRACT\tDemo.Linter.allowedAxioms\tfalse\n", False),
            (f"{ALLOWED_ROW}\nMODULE\tDemo\n", None),
        ):
            with self.subTest(text=text):
                r = pa.parse_output(text)
                self.assertIs(r.contract, expected, f"{text!r}: expected {expected}, observed {r.contract}")
                self.assertEqual(r.malformed, [], f"{text!r}: observed {r.malformed}")

    def test_probe_prints_the_contract_row_in_a_command_before_the_allowed_row(self) -> None:
        expected = (
            "import Lean.Util.CollectAxioms\n"
            "import Lean.DeclarationRange\n"
            "import Lean.Compiler.ImplementedByAttr\n"
            "import Lean.Compiler.ExternAttr\n"
            "import Demo\n"
            "import DemoLint\n"
            "\n"
            "open Lean Elab Command in\n"
            "run_cmd do\n"
            "  let env ← getEnv\n"
            '  IO.println s!"CONTRACT\\tDemo.Linter.allowedAxioms\\t{env.contains `Demo.Linter.allowedAxioms}"\n'
            "\n"
            "open Lean Elab Command in\n"
            "run_cmd do\n"
            '  IO.println s!"ALLOWED\\t{String.intercalate "," (Demo.Linter.allowedAxioms.toList.map toString)}"\n'
        )
        observed = pa.probe_source([], LIB)[: len(expected)]
        self.assertEqual(observed, expected, f"expected the head {expected!r}, observed {observed!r}")


class SourceTheorem(unittest.TestCase):
    def test_theorem_with_attribute_above_is_source(self) -> None:
        self.assertTrue(pa.is_source_theorem(const("Demo.compId", (2, 0, 3, 8, 3, 14)), SOURCE))

    def test_guillemet_theorem_is_source(self) -> None:
        self.assertTrue(pa.is_source_theorem(const("Demo.«odd name»", (4, 0, 4, 8, 4, 18)), SOURCE))

    def assert_source(self, expected: bool, c: pa.Const, lines: list[str], case: str) -> None:
        got = pa.is_source_theorem(c, lines)
        self.assertIs(got, expected, f"{case}: expected {expected}, observed {got}")

    def test_attribute_generated_lemma_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Demo.compId_assoc", (2, 2, 2, 2, 2, 9)), SOURCE))
        ranged = const("Demo.compId_assoc", (2, 0, 3, 8, 3, 14))
        self.assert_source(False, ranged, SOURCE, "a `theorem` keyword before the name `compId` of another constant")

    def test_prop_instance_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Demo.instNonemptyNat", (5, 0, 5, 0, 5, 8)), SOURCE))
        lines = ["namespace Demo", "instance instNamed : Nonempty Nat := ⟨0⟩", "end Demo"]
        named = const("Demo.instNamed", (2, 0, 2, 9, 2, 18))
        self.assert_source(False, named, lines, "the name of the constant with no `theorem` keyword before it")

    def test_constant_with_an_empty_selection_range_is_not_source(self) -> None:
        for name in ("Demo.«a.»", ""):
            with self.subTest(name=name):
                self.assert_source(False, const(name, (3, 0, 3, 8, 3, 8)), SOURCE, f"{name!r} with an empty selection range")

    def test_theorem_with_no_namespace_is_source(self) -> None:
        lines = ["theorem top : True := trivial", "theorem _root_.other : True := trivial"]
        self.assert_source(True, const("top", (1, 0, 1, 8, 1, 11)), lines, "the name `top`, written `top`")
        self.assert_source(True, const("other", (2, 0, 2, 8, 2, 20)), lines, "the name `other`, written `_root_.other`")

    def test_alias_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Demo.plainAlias", (6, 0, 6, 6, 6, 16)), SOURCE))

    def test_keyword_inside_docstring_does_not_count(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Demo.d", (7, 0, 8, 4, 8, 5)), SOURCE))

    def test_no_ranges_or_not_theorem_is_not_source(self) -> None:
        self.assertFalse(pa.is_source_theorem(const("Demo.compId", None), SOURCE))
        self.assertFalse(pa.is_source_theorem(const("Demo.compId", (2, 0, 3, 8, 3, 14), theorem=False), SOURCE))


class Evaluate(unittest.TestCase):
    def test_disallowed_axiom_fails_with_display_name(self) -> None:
        r = probe("MODULE\tDemo", "CONST\t_private.Demo.0.Demo.h\tDemo\ttrue\t-\tsorryAx\t")
        failures = pa.evaluate(r, ["Demo"], [], set(), LIB)
        self.assertEqual(failures, ["`Demo.h`: depends on sorryAx (allowed: Classical.choice, Quot.sound, propext)"])

    def test_native_decide_axiom_fails(self) -> None:
        r = probe("MODULE\tDemo", "CONST\tDemo.d\tDemo\tfalse\t-\tDemo.d._native.native_decide.ax_1_1\t")
        failures = pa.evaluate(r, ["Demo"], [], set(), LIB)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("native_decide", failures[0])

    def test_orphan_module_fails(self) -> None:
        failures = pa.evaluate(probe("MODULE\tDemo"), ["Demo", "Demo.Orphan"], [], set(), LIB)
        self.assertEqual(failures, ["`Demo.Orphan`: library file is not imported (transitively) by lean/Demo.lean"])

    def test_scanned_name_not_a_source_theorem_fails(self) -> None:
        failures = pa.evaluate(probe("MODULE\tDemo"), ["Demo"], ["Demo.a", "Demo.ghost"], {"Demo.a"}, LIB)
        self.assertEqual(failures, ["`Demo.ghost`: scanned as a theorem by check_theorem_map but is not a source theorem of the library"])

    def test_source_theorem_missed_by_scanner_fails(self) -> None:
        failures = pa.evaluate(probe("MODULE\tDemo"), ["Demo"], ["Demo.a"], {"Demo.a", "Demo.missed"}, LIB)
        self.assertEqual(failures, ["`Demo.missed`: source theorem of the library that check_theorem_map does not scan"])

    def test_missing_allowed_row_fails(self) -> None:
        r = probe("MODULE\tDemo", "CONST\tDemo.a\tDemo\ttrue\t-\tpropext\t", allowed=False)
        failures = pa.evaluate(r, ["Demo"], ["Demo.a"], {"Demo.a"}, LIB)
        self.assertEqual(failures[0], "probe printed no ALLOWED row (Demo.Linter.allowedAxioms)", failures)
        self.assertEqual(len(failures), 2, failures)

    def test_empty_allowed_row_fails(self) -> None:
        r = pa.parse_output(f"{CONTRACT_ROW}\nALLOWED\t\nMODULE\tDemo\n")
        self.assertEqual(pa.evaluate(r, ["Demo"], [], set(), LIB), ["Demo.Linter.allowedAxioms is empty"])

    def test_missing_contract_row_fails(self) -> None:
        r = probe("MODULE\tDemo", "CONST\tDemo.a\tDemo\ttrue\t-\tpropext\t", contract=False)
        failures = pa.evaluate(r, ["Demo"], ["Demo.a"], {"Demo.a"}, LIB)
        expected = ["probe printed no CONTRACT row (Demo.Linter.allowedAxioms)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_clean_probe_passes(self) -> None:
        r = probe("MODULE\tDemo", "MODULE\tDemo.X", "CONST\tDemo.a\tDemo.X\ttrue\t-\tpropext\t")
        self.assertEqual(pa.evaluate(r, ["Demo", "Demo.X"], ["Demo.a"], {"Demo.a"}, LIB), [])


NO_KIND = "(a constant of a `Demo` / `Demo.*` module has none of: opaque, unsafe, partial, implemented_by, extern)"


RANGE = "2:0:2:4:2:5"


def row(name: str, kinds: str, ranges: str = RANGE, module: str = "Demo", axioms: str = "") -> str:
    """The `CONST` row of the constant `name` of the module `module` that is no theorem, with the fifth field
    `ranges`, the axioms field `axioms` and the kinds field `kinds`."""
    return f"CONST\t{name}\t{module}\tfalse\t{ranges}\t{axioms}\t{kinds}"


class Kinds(unittest.TestCase):
    def failures(self, *rows: str) -> list[str]:
        """The failures of `pa.evaluate` for the library `Demo` on the rows `rows` and a `MODULE` row of `Demo`."""
        return pa.evaluate(probe("MODULE\tDemo", *rows), ["Demo"], [], set(), LIB)

    def test_each_kind_of_a_library_constant_with_a_range_fails_with_the_kind_line(self) -> None:
        for kind in ("opaque", "unsafe", "partial", "implemented_by", "extern"):
            for module in ("Demo", "Demo.X", "Demo.X.Y"):
                with self.subTest(kind=kind, module=module):
                    r = probe(f"MODULE\t{module}", row("Demo.c", kind, module=module))
                    failures = pa.evaluate(r, [module], [], set(), LIB)
                    expected = [f"`Demo.c`: has the kind {kind} {NO_KIND}"]
                    self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_kinds_of_one_constant_are_one_line_in_the_order_of_the_five_and_then_of_the_row(self) -> None:
        failures = self.failures(
            row("Demo.c", "extern,unsafe,opaque"),
            row("Demo.b", "zeta,extern,alpha,opaque"),
            row("Demo.d", "extern,implemented_by,partial,unsafe,opaque"),
            row("Demo.e", "extern,opaque,extern"),
        )
        expected = [
            f"`Demo.b`: has the kind opaque, extern, zeta, alpha {NO_KIND}",
            f"`Demo.c`: has the kind opaque, unsafe, extern {NO_KIND}",
            f"`Demo.d`: has the kind opaque, unsafe, partial, implemented_by, extern {NO_KIND}",
            f"`Demo.e`: has the kind opaque, extern {NO_KIND}",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_constant_with_a_kind_and_no_range_is_not_failed(self) -> None:
        rows = (
            row("Demo.f._unsafe_rec", "partial", "-"),
            row("Demo.T.ctorIdx", "implemented_by", "-"),
            row("Demo.T.ctorIdx._impl", "unsafe", "-"),
            row("Demo.g.unsafe_1", "unsafe", "-"),
            row("Demo.g.unsafe_impl_2", "opaque,implemented_by", "-"),
            row("Demo.h", "opaque,unsafe,partial,implemented_by,extern", "-"),
        )
        for one in rows:
            with self.subTest(row=one):
                result = probe("MODULE\tDemo", one)
                got = ([(c.ranged, bool(c.kinds)) for c in result.consts], pa.evaluate(result, ["Demo"], [], set(), LIB))
                self.assertEqual(got, ([(False, True)], []), f"expected {([(False, True)], [])}, observed {got}")
        failures = self.failures(*rows)
        self.assertEqual(failures, [], f"the six rows together: expected [], observed {failures}")
        failures = self.failures(*rows, row("Demo.T.ctorIdx.x", "implemented_by"))
        expected = [f"`Demo.T.ctorIdx.x`: has the kind implemented_by {NO_KIND}"]
        self.assertEqual(failures, expected, f"with one row that has a range: expected {expected}, observed {failures}")

    def test_constant_with_a_kind_and_a_fifth_field_that_is_not_six_numbers_fails_with_the_kind_line(self) -> None:
        for field, kind in (("1:2:3", "opaque"), ("", "extern"), ("x", "unsafe"), ("--", "partial")):
            with self.subTest(field=field):
                result = probe("MODULE\tDemo", row("Demo.i", kind, field))
                got = ([(c.ranges, c.ranged) for c in result.consts], pa.evaluate(result, ["Demo"], [], set(), LIB))
                expected = ([(None, True)], [f"`Demo.i`: has the kind {kind} {NO_KIND}"])
                self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_opaque_constant_with_a_partial_unsafe_rec_companion_has_the_kinds_opaque_and_partial(self) -> None:
        for name in ("Demo.p", "_private.Demo.0.Demo.p", "Demo.instOrdT.ord"):
            for companion_module in ("Demo", "Demo.X", "DemoLint"):
                with self.subTest(name=name, companion_module=companion_module):
                    failures = self.failures(
                        row(name, "opaque"), row(f"{name}._unsafe_rec", "partial", "-", companion_module)
                    )
                    expected = [f"`{pa.display_name(name)}`: has the kind opaque, partial {NO_KIND}"]
                    self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        failures = self.failures(row("Demo.p", "opaque,partial"), row("Demo.p._unsafe_rec", "partial", "-"))
        expected = [f"`Demo.p`: has the kind opaque, partial {NO_KIND}"]
        self.assertEqual(failures, expected, f"a row with both kinds: expected {expected}, observed {failures}")
        failures = self.failures(row("Demo.p", "extern,opaque"), row("Demo.p._unsafe_rec", "unsafe,partial", "-"))
        expected = [f"`Demo.p`: has the kind opaque, partial, extern {NO_KIND}"]
        self.assertEqual(failures, expected, f"a row with two kinds: expected {expected}, observed {failures}")

    def test_opaque_constant_with_no_partial_companion_of_its_name_has_the_kind_opaque(self) -> None:
        for companion in (
            None,
            row("Demo.p._unsafe_rec", "", "-"),
            row("Demo.p._unsafe_rec", "unsafe", "-"),
            row("Demo.p._unsafe_rec", "partially", "-"),
            row("Demo.py._unsafe_rec", "partial", "-"),
            row("Demo.p.x._unsafe_rec", "partial", "-"),
            row("Demo.p_unsafe_rec", "partial", "-"),
            row("Demo.p._unsafe_rec.x", "partial", "-"),
            row("Demo.p._unsafe_rec_1", "partial", "-"),
            row("Demo._unsafe_rec", "partial", "-"),
            row("_private.Demo.0.Demo.p._unsafe_rec", "partial", "-"),
            row("Other.p._unsafe_rec", "partial", "-"),
        ):
            with self.subTest(companion=companion):
                failures = self.failures(row("Demo.p", "opaque"), *([] if companion is None else [companion]))
                expected = [f"`Demo.p`: has the kind opaque {NO_KIND}"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_constant_with_no_opaque_kind_gets_no_partial_from_a_companion(self) -> None:
        companion = row("Demo.f._unsafe_rec", "partial", "-")
        failures = self.failures(row("Demo.f", ""), companion)
        self.assertEqual(failures, [], f"a constant with no kind: expected [], observed {failures}")
        for kinds in ("unsafe", "implemented_by", "extern", "unsafe,extern"):
            with self.subTest(kinds=kinds):
                failures = self.failures(row("Demo.f", kinds), companion)
                expected = [f"`Demo.f`: has the kind {kinds.replace(',', ', ')} {NO_KIND}"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_constant_of_a_module_outside_the_library_is_not_failed_for_a_kind(self) -> None:
        for module in ("DemoLint", "DemoTest", "DemoX", "DemoLint.X", "Other.Demo", "demo", ""):
            with self.subTest(module=module):
                rows = [row("Demo.c", kind, module=module) for kind in pa.KINDS]
                rows.append(row("Demo.d", "opaque,unsafe,partial,implemented_by,extern", module=module))
                r = probe("MODULE\tDemo", *rows)
                got = (len(r.consts), [c.kinds for c in r.consts][-1], pa.evaluate(r, ["Demo"], [], set(), LIB))
                expected = (6, ("opaque", "unsafe", "partial", "implemented_by", "extern"), [])
                self.assertEqual(got, expected, f"module {module!r}: expected {expected}, observed {got}")

    def test_kind_line_has_the_display_name_and_stands_after_the_axiom_line_of_its_constant(self) -> None:
        r = probe(
            "MODULE\tDemo",
            "MODULE\tDemoLint",
            row("Demo.z", "", axioms="sorryAx"),
            row("_private.Demo.0.Demo.p._unsafe_rec", "partial", "-", axioms="sorryAx,propext"),
            row("Demo.Linter.ctx", "opaque", module="DemoLint", axioms="sorryAx"),
            row("_private.Demo.0.Demo.p", "opaque", axioms="propext"),
            row("Demo.q", "unsafe", axioms="sorryAx"),
            row("Demo.a", "extern"),
        )
        failures = pa.evaluate(r, ["Demo"], [], set(), LIB)
        allowed = "(allowed: Classical.choice, Quot.sound, propext)"
        expected = [
            f"`Demo.Linter.ctx`: depends on sorryAx {allowed}",
            f"`Demo.a`: has the kind extern {NO_KIND}",
            f"`Demo.q`: depends on sorryAx {allowed}",
            f"`Demo.q`: has the kind unsafe {NO_KIND}",
            f"`Demo.z`: depends on sorryAx {allowed}",
            f"`Demo.p`: has the kind opaque, partial {NO_KIND}",
            f"`Demo.p._unsafe_rec`: depends on sorryAx {allowed}",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_kind_line_holds_the_library_name_of_the_call(self) -> None:
        r = probe("MODULE\tOther", row("Other.c", "unsafe", module="Other"), row("Demo.c", "unsafe"))
        failures = pa.evaluate(r, ["Other"], [], set(), "Other")
        line = "`Other.c`: has the kind unsafe (a constant of a `Other` / `Other.*` module has none of: opaque, unsafe, partial, implemented_by, extern)"
        self.assertEqual(failures, [line], f"expected {[line]}, observed {failures}")

    def test_check_fails_a_library_constant_with_a_kind_and_counts_each_constant(self) -> None:
        output = (
            f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMODULE\tDemoLint\n"
            + "".join(
                f"{one}\n"
                for one in (
                    row("Demo.p", "opaque"),
                    row("Demo.p._unsafe_rec", "partial", "-"),
                    row("Demo.clean", ""),
                    row("Demo.f", ""),
                    row("Demo.f._unsafe_rec", "partial", "-"),
                    row("Demo.T.ctorIdx", "implemented_by", "-"),
                    row("Demo.T.ctorIdx._impl", "unsafe", "-"),
                    row("Demo.e", "extern"),
                    row("Demo.Linter.ctx", "opaque", module="DemoLint"),
                    row("Demo.Linter.ctx._unsafe_rec", "partial", "-", "DemoLint"),
                )
            )
        )
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            got = pa.check(root)
        expected = (10, [f"`Demo.e`: has the kind extern {NO_KIND}", f"`Demo.p`: has the kind opaque, partial {NO_KIND}"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")


NOT_A_CONSTANT = "is not a constant of a `Demo` / `Demo.*` module"
NOT_IN_PROBE_ENV = "is not a constant of the environment of the probe"


def lake_ok(output: str):
    def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

    return fake_run_lake


class MapRows(unittest.TestCase):
    def test_stale_id_fails_with_name_and_line(self) -> None:
        r = probe("MODULE\tDemo", "CONST\tDemo.instCopy\tDemo\tfalse\t-\t\t")
        failures = pa.unresolved_rows(r, {"Demo.instCopy": 43, "Demo.instCopyRenamed": 44}, LIB)
        self.assertEqual(failures, [f"THEOREM_MAP.md:44: `Demo.instCopyRenamed` {NOT_A_CONSTANT}"])

    def test_row_id_resolves_with_or_without_the_guillemets_of_the_constant(self) -> None:
        r = probe("MODULE\tDemo", "CONST\tDemo.«odd name»\tDemo\ttrue\t-\t\t", "CONST\tDemo.plain\tDemo\ttrue\t-\t\t")
        for lean_id in ("Demo.«odd name»", "Demo.odd name", "«Demo».plain", "Demo.plain"):
            with self.subTest(lean_id=lean_id):
                failures = pa.unresolved_rows(r, {lean_id: 5}, LIB)
                self.assertEqual(failures, [], f"{lean_id!r}: expected [], observed {failures}")
        failures = pa.unresolved_rows(r, {"Demo.«odd name»": 5, "Demo.«other name»": 6}, LIB)
        expected = [f"THEOREM_MAP.md:6: `Demo.«other name»` {NOT_A_CONSTANT}"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_mathlib_row_is_skipped(self) -> None:
        self.assertEqual(pa.unresolved_rows(probe(), {"mathlib:Foo.bar": 3}, LIB), [])

    def test_mathlib_row_resolves_through_its_probe_row(self) -> None:
        rows = {"Demo.a": 3, "mathlib:Foo.bar": 4, "mathlib:Foo.baz'": 5}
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

    def test_mathlib_row_whose_name_has_lean_identifier_characters_that_are_not_ascii_is_a_lean_name(self) -> None:
        for name in ("Real.π_pos", "ε", "Foo.x₁", "𝒜.ℓ'", "Érdős.φ!"):
            with self.subTest(name=name):
                lean_id = f"mathlib:{name}"
                got = pa.mathlib_names({lean_id: 3})
                self.assertEqual(got, ({lean_id: name}, {}), f"{name!r}: expected a name, observed {got}")
                failures = pa.unresolved_mathlib_rows(probe(f"MATHLIB\t{name}\ttrue"), {lean_id: 3})
                self.assertEqual(failures, [], f"{name!r} held: expected [], observed {failures}")
        for name in ("Foo.λx", "Жa", "Foo.a∑", "Foo.×", "Foo.aЖ"):
            with self.subTest(name=name):
                lean_id = f"mathlib:{name}"
                failures = pa.unresolved_mathlib_rows(probe(f"MATHLIB\t{name}\ttrue"), {lean_id: 3})
                expected = [f"THEOREM_MAP.md:3: `{lean_id}`: the text after `mathlib:` is not a Lean name"]
                self.assertEqual(failures, expected, f"{name!r}: expected {expected}, observed {failures}")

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
            f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMATHLIB\tFoo.bar\ttrue\nMATHLIB\tFoo.«a.b»\ttrue\n"
            "MATHLIB\tFoo.«odd name»\ttrue\nMATHLIB\tFoo.g.one\ttrue\nMATHLIB\tFoo.«g.one»\tfalse\n"
        )
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        sent = (
            PROBE
            + '  for s in (["Foo.bar", "Foo.«a.b»", "Foo.«g.one»", "Foo.«odd name»"] : List String) do\n'
            + '    IO.println s!"MATHLIB\\t{s}\\t{env.contains s.toName}"\n'
        )
        self.assertEqual(probes, [sent], f"expected {[sent]}, probes elaborated: {probes}")
        expected = [f"THEOREM_MAP.md:6: `mathlib:Foo.«g.one»` {NOT_IN_PROBE_ENV}"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_check_keeps_a_mathlib_id_with_a_tab_out_of_the_probe(self) -> None:
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| mathlib:Foo.bar | — | — |\n| mathlib:Foo.«a\tb» | — | — |\n"
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMATHLIB\tFoo.bar\ttrue\n"
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(probes, [pa.probe_source(["Foo.bar"], LIB)], f"probes elaborated: {probes}")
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
                tail = pa.probe_source(names, LIB).removeprefix(PROBE)
                self.assertEqual(tail, loop + row, f"expected {loop + row!r}, observed {tail!r}")

    def test_probe_source_prints_a_mathlib_row_per_name(self) -> None:
        source = pa.probe_source(["Foo.bar", 'odd"\\name'], LIB)
        self.assertTrue(source.startswith(PROBE), "the probe does not start with PROBE")
        tail = source.removeprefix(PROBE)
        expected = (
            '  for s in (["Foo.bar", "odd\\"\\\\name"] : List String) do\n'
            '    IO.println s!"MATHLIB\\t{s}\\t{env.contains s.toName}"\n'
        )
        self.assertEqual(tail, expected, f"expected {expected!r}, observed {tail!r}")

    def test_check_resolves_mathlib_rows_through_the_probe(self) -> None:
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| mathlib:Foo.bar | — | — |\n| mathlib:Foo.baz | — | — |\n"
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMATHLIB\tFoo.bar\ttrue\nMATHLIB\tFoo.baz\tfalse\n"
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(probes, [pa.probe_source(["Foo.bar", "Foo.baz"], LIB)], f"probes elaborated: {probes}")
        expected = [f"THEOREM_MAP.md:4: `mathlib:Foo.baz` {NOT_IN_PROBE_ENV}"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_library_file_ending_inside_a_comment_fails(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_ok(f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n")), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("\n/- open\n", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text("| Lean id | Rust test | anchor |\n|---|---|---|\n", encoding="utf-8")
            count, failures = pa.check(root)
            expected = (0, [f"{root / 'lean' / 'Demo.lean'}:2: ends inside a block comment"])
        self.assertEqual((count, failures), expected, f"expected {expected}, observed {(count, failures)}")

    def test_library_file_that_is_not_read_is_one_line_per_file_and_no_lake_runs(self) -> None:
        calls: list[list[str]] = []
        with mock.patch.object(pa, "run_lake", lake_stale(calls)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_bytes(b"\xff")
            (root / "lean" / "Demo").mkdir()
            os.symlink("missing.lean", root / "lean" / "Demo" / "Gone.lean")
            (root / "lean" / "Demo" / "Open.lean").write_text("/- open\n", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD + "| broken row |\n", encoding="utf-8")
            count, failures = pa.check(root)
            got = (count, [f.replace(f"{root}/", "") for f in failures], calls)
        expected = (
            0,
            [
                "lean/Demo.lean: is not UTF-8",
                "lean/Demo/Gone.lean: cannot be read (FileNotFoundError)",
                "lean/Demo/Open.lean:1: ends inside a block comment",
                "THEOREM_MAP.md:3: table line is not a row `| <id> | <test> | <anchor> |`",
            ],
            [],
        )
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_library_file_that_ends_with_a_bracket_open_is_one_line_and_no_lake_runs(self) -> None:
        calls: list[list[str]] = []
        with mock.patch.object(pa, "run_lake", lake_stale(calls)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            source = "theorem Demo.a : True := trivial\n\ndef f : Nat := (1\ntheorem Demo.b : True := trivial\n"
            (root / "lean" / "Demo.lean").write_text(source, encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            count, failures = pa.check(root)
            got = (count, [f.replace(f"{root}/", "") for f in failures], calls)
        expected = (0, ["lean/Demo.lean:3: ends inside a bracket `(` with no closing bracket"], [])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_symlink_to_a_folder_under_lean_is_one_line_and_no_lake_runs(self) -> None:
        calls: list[list[str]] = []
        with mock.patch.object(pa, "run_lake", lake_stale(calls)), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (Path(other) / "A.lean").write_text("theorem Demo.behind : True := trivial\n", encoding="utf-8")
            os.symlink(other, root / "lean" / "Demo", target_is_directory=True)
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            count, failures = pa.check(root)
            modules = pa.module_names(root / "lean", LIB)
            got = (count, [f.replace(f"{root}/", "") for f in failures], calls, modules)
        expected = (0, ["lean/Demo: is a symlink to a folder, which the walk of lean/ does not follow"], [], ["Demo"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_symlink_in_a_loop_under_lean_is_one_line_and_no_lake_runs(self) -> None:
        calls: list[list[str]] = []
        with mock.patch.object(pa, "run_lake", lake_stale(calls)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "lean" / "Demo").mkdir()
            os.symlink("Loop", root / "lean" / "Demo" / "Loop")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            count, failures = pa.check(root)
            code, out, err = main_output(["print_axioms.py", str(root)])
            got = (count, failures, code, out, err, calls)
            line = f"{root / 'lean' / 'Demo' / 'Loop'}: cannot be read (OSError)"
        expected = (0, [line], 1, f"{line}\nprint_axioms: 1 failure(s) over 0 constant(s)\n", "", [])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_nothing_behind_it_is_read(self) -> None:
        calls: list[list[str]] = []
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            line = linked_lean(root, Path(other))
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            with (
                mock.patch.object(pa, "run_lake", lake_stale(calls)),
                mock.patch.object(pa.ctm, "lean_decls", side_effect=AssertionError("a library file was read")),
                mock.patch.object(pa.lakefile_names, "read", side_effect=AssertionError("the lakefile was read")),
            ):
                got = (pa.check(root), calls)
        expected = ((0, [line]), [])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_theorem_map_that_is_not_utf8_is_one_line_and_has_no_row(self) -> None:
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_bytes(TABLE_HEAD.encode("utf-8") + b"| Demo.gone | x | y |\n\xff")
            count, failures = pa.check(root)
            got = (count, [f.replace(f"{root}/", "") for f in failures])
        expected = (0, ["THEOREM_MAP.md: is not UTF-8"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_module_file_outside_the_library_that_is_not_utf8_is_one_line(self) -> None:
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMODULE\tDemoLint\n" + "".join(
            f"CONST\tDemo.Linter.{name}\tDemoLint\tfalse\t-\t\t\n" for name in ("allowedAxioms", "other")
        )
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "lean" / "DemoLint.lean").write_bytes(b"\xff")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            count, failures = pa.check(root)
            got = (count, [f.replace(f"{root}/", "") for f in failures])
        expected = (2, ["lean/DemoLint.lean: is not UTF-8"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_theorem_map_that_cannot_be_examined_is_one_line_and_has_no_row(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on THEOREM_MAP.md."""
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD + "| Demo.gone | x | y |\n", encoding="utf-8")
            with denied(root / "THEOREM_MAP.md"):
                count, failures = pa.check(root)
            got = (count, [f.replace(f"{root}/", "") for f in failures])
        expected = (0, ["THEOREM_MAP.md: cannot be read (PermissionError)"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_module_file_that_cannot_be_examined_is_one_line(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on lean/DemoLint.lean."""
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMODULE\tDemoLint\n" + "".join(
            f"CONST\tDemo.Linter.{name}\tDemoLint\tfalse\t-\t\t\n" for name in ("allowedAxioms", "other")
        )
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "lean" / "DemoLint.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            with denied(root / "lean" / "DemoLint.lean"):
                count, failures = pa.check(root)
            got = (count, [f.replace(f"{root}/", "") for f in failures])
        expected = (2, ["lean/DemoLint.lean: cannot be read (PermissionError)"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_lines_of_a_module_file_are_the_texts_between_newline_characters(self) -> None:
        source = "-- a\x0cb c\x85d\rtheorem Demo.fake : True := trivial\ntheorem Demo.t : True := trivial\n"
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nCONST\tDemo.t\tDemo\ttrue\t2:0:2:8:2:14\t\t\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_bytes(source.encode("utf-8"))
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            got = pa.check(root)
        self.assertEqual(got, (1, []), f"expected {(1, [])}, observed {got}")

    def test_constant_outside_library_modules_does_not_resolve(self) -> None:
        r = probe("MODULE\tDemoLint", "CONST\tDemo.Linter.allowedAxioms\tDemoLint\tfalse\t-\t\t")
        failures = pa.unresolved_rows(r, {"Demo.Linter.allowedAxioms": 7}, LIB)
        self.assertEqual(failures, [f"THEOREM_MAP.md:7: `Demo.Linter.allowedAxioms` {NOT_A_CONSTANT}"])

    def test_private_constant_resolves_only_by_its_display_name(self) -> None:
        full = "_private.Demo.X.0.Demo.h"
        r = probe("MODULE\tDemo.X", f"CONST\t{full}\tDemo.X\ttrue\t-\t\t")
        failures = pa.unresolved_rows(r, {"Demo.h": 9, full: 10}, LIB)
        self.assertEqual(failures, [f"THEOREM_MAP.md:10: `{full}` {NOT_A_CONSTANT}"])

    def test_private_theorem_row_passes_print_axioms_and_check_theorem_map(self) -> None:
        source = "namespace Demo\nprivate theorem h : True := trivial\nend Demo\n"
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nCONST\t_private.Demo.0.Demo.h\tDemo\ttrue\t2:0:2:16:2:17\t\t\n"
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| Demo.h | crates/p/tests/formalization_lean/a.rs::h | x |\n"
        witness = "/// THEOREM_MAP: Demo.h\n#[test]\nfn h() {}\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text(source, encoding="utf-8")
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
            "| Demo.instCopy | crates/p/tests/formalization_lean/a.rs::f | x |\n"
            "| mathlib:Foo.bar | — | — |\n"
            "| Demo.instMul | crates/p/tests/formalization_lean/a.rs::g | x |\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            map_path = Path(tmp) / "THEOREM_MAP.md"
            map_path.write_text(table, encoding="utf-8")
            rows = {i: line for i, (_, line) in pa.ctm.map_rows(map_path)[0].items()}
        expected = {"Demo.instCopy": 3, "mathlib:Foo.bar": 4, "Demo.instMul": 5}
        self.assertEqual(rows, expected, f"rows of the written map: expected {expected}, observed {rows}")
        consts = [f"CONST\t{i}\tDemo.X\tfalse\t-\t\t" for i in rows]
        self.assertEqual(pa.unresolved_rows(probe("MODULE\tDemo.X", *consts), rows, LIB), [])
        for lean_id, line in rows.items():
            if lean_id.startswith(pa.MATHLIB_PREFIX):
                continue
            rest = [c for c in consts if c.split("\t")[1] != lean_id]
            failures = pa.unresolved_rows(probe("MODULE\tDemo.X", *rest), rows, LIB)
            self.assertEqual(failures, [f"THEOREM_MAP.md:{line}: `{lean_id}` {NOT_A_CONSTANT}"])

    def test_check_reports_stale_row(self) -> None:
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nCONST\tDemo.instCopy\tDemo\tfalse\t-\t\t\nMATHLIB\tFoo.bar\ttrue\n"
        table = (
            "| Lean id | Rust test | anchor |\n|---|---|---|\n"
            "| Demo.instCopy | crates/p/tests/formalization_lean/a.rs::f | x |\n"
            "| mathlib:Foo.bar | — | — |\n"
            "| Demo.instCopyRenamed | crates/p/tests/formalization_lean/a.rs::g | x |\n"
        )
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(failures, [f"THEOREM_MAP.md:5: `Demo.instCopyRenamed` {NOT_A_CONSTANT}"])

    def test_check_reports_missing_map(self) -> None:
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(failures, [f"{root / 'THEOREM_MAP.md'}: missing"])

    def test_check_reports_malformed_table_line(self) -> None:
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n"
        table = "| Lean id | Rust test | anchor |\n|---|---|---|\n| broken row |\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
        self.assertEqual(failures, ["THEOREM_MAP.md:3: table line is not a row `| <id> | <test> | <anchor> |`"])

    def test_check_reports_missing_table_header(self) -> None:
        output = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n"
        table = "# THEOREM_MAP\n\n| Rust test | Lean id | anchor |\n|---|---|---|\n"
        with mock.patch.object(pa, "run_lake", lake_ok(output)), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            _, failures = pa.check(root)
            forwarded = pa.ctm.map_rows(root / "THEOREM_MAP.md")[1]
        self.assertEqual(len(forwarded), 1, f"map_rows failures on a headerless table: expected 1, observed {forwarded}")
        self.assertEqual(failures, forwarded)


class Layout(unittest.TestCase):
    def test_module_names_match_library_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp)
            (lean / "Demo.lean").write_text("", encoding="utf-8")
            (lean / "Demo" / "Sub").mkdir(parents=True)
            (lean / "Demo" / "Sub" / "Leaf.lean").write_text("", encoding="utf-8")
            (lean / "Demo" / "Other.lean").write_text("", encoding="utf-8")
            self.assertEqual(pa.module_names(lean, LIB), ["Demo", "Demo.Other", "Demo.Sub.Leaf"])

    def test_module_file(self) -> None:
        self.assertEqual(pa.module_file(Path("/l"), "Demo"), Path("/l/Demo.lean"))
        self.assertEqual(pa.module_file(Path("/l"), "Demo.Sub.Leaf"), Path("/l/Demo/Sub/Leaf.lean"))


def lake_stale(calls: list[list[str]]):
    def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        calls.append(args)
        return subprocess.CompletedProcess(["lake", *args], 1, "", "stale")

    return fake_run_lake


class Freshness(unittest.TestCase):
    def test_stale_check_targets_library_and_linter(self) -> None:
        calls: list[list[str]] = []
        with mock.patch.object(pa, "run_lake", lake_stale(calls)), tempfile.TemporaryDirectory() as tmp:
            write_lakefile(Path(tmp))
            (Path(tmp) / "THEOREM_MAP.md").write_text("| Lean id | Rust test | anchor |\n|---|---|---|\n", encoding="utf-8")
            _, failures = pa.check(Path(tmp))
        self.assertEqual(calls, [["build", "--no-build", "Demo", "DemoLint"]], f"lake calls were {calls}")
        self.assertEqual(len(failures), 1, f"failures: {failures}")
        self.assertIn("stale", failures[0])

    def test_stale_build_still_reports_missing_map(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_stale([])), tempfile.TemporaryDirectory() as tmp:
            write_lakefile(Path(tmp))
            _, failures = pa.check(Path(tmp))
            missing = f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"
        self.assertEqual(len(failures), 2, f"failures: {failures}")
        self.assertIn("stale", failures[0])
        self.assertEqual(failures[1], missing, f"failures: {failures}")

    def test_lake_that_cannot_run_still_reports_missing_map(self) -> None:
        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            raise OSError("no lake")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            write_lakefile(Path(tmp))
            _, failures = pa.check(Path(tmp))
            expected = [f"could not run `lake` in {Path(tmp) / 'lean'}: no lake", f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"]
        self.assertEqual(failures, expected)

    def test_failing_probe_still_reports_missing_map(self) -> None:
        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            return subprocess.CompletedProcess(["lake", *args], 1 if args[0] == "env" else 0, "", "boom")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            write_lakefile(Path(tmp))
            _, failures = pa.check(Path(tmp))
            expected = ["lean exited 1:\nboom", f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"]
        self.assertEqual(failures, expected)


TABLE_HEAD = "| Lean id | Rust test | anchor |\n|---|---|---|\n"
NO_CONTRACT_NAME = "lean/DemoLint.lean: no constant `Demo.Linter.allowedAxioms`, which the lakefile contract of lean-bridge requires"
MISSING_LOG = (
    "CONTRACT\tDemo.Linter.allowedAxiomsX\tfalse\n"
    "/tmp/probe/Probe.lean:12:50: error(lean.unknownIdentifier): Unknown identifier `Demo.Linter.allowedAxiomsX.toList.map`\n"
)


def lake_probe(code: int, stdout: str, stderr: str = ""):
    """A `run_lake` whose build check exits 0 with no output, and whose probe run exits `code` with `stdout` and `stderr`."""

    def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        if args[0] == "env":
            return subprocess.CompletedProcess(["lake", *args], code, stdout, stderr)
        return subprocess.CompletedProcess(["lake", *args], 0, "", "")

    return fake_run_lake


class Contract(unittest.TestCase):
    def check(self, lake, table: str | None = TABLE_HEAD) -> tuple[int, list[str]]:
        """`pa.check` on a tree with the lakefile of `Demo`, an empty `lean/Demo.lean` and, unless `table` is
        None, a THEOREM_MAP.md with that text; `THEOREM_MAP.md` stands for its path in each failure."""
        with mock.patch.object(pa, "run_lake", lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            if table is not None:
                (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            count, failures = pa.check(root)
            return count, [f.replace(str(root / "THEOREM_MAP.md"), "MAP") for f in failures]

    def test_contract_row_with_false_gives_one_line_then_the_map_failures_at_any_exit_code(self) -> None:
        tables = (
            (TABLE_HEAD, []),
            (None, ["MAP: missing"]),
            (TABLE_HEAD + "| broken row |\n", ["THEOREM_MAP.md:3: table line is not a row `| <id> | <test> | <anchor> |`"]),
        )
        for code in (1, 0, 137):
            for table, map_failures in tables:
                for stdout, stderr in ((MISSING_LOG, ""), (MISSING_LOG.split("\n", 1)[0] + "\n", MISSING_LOG.split("\n", 1)[1])):
                    with self.subTest(code=code, table=table, stderr=stderr):
                        got = self.check(lake_probe(code, stdout, stderr), table)
                        expected = (0, [NO_CONTRACT_NAME, *map_failures])
                        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_contract_row_with_false_beside_the_other_rows_gives_the_same_line(self) -> None:
        stdout = f"CONTRACT\tDemo.Linter.allowedAxioms\tfalse\n{ALLOWED_ROW}\nMODULE\tDemo\nCONST\tDemo.d\tDemo\tfalse\t-\tsorryAx\t\n"
        got = self.check(lake_probe(0, stdout))
        expected = (0, [NO_CONTRACT_NAME])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_line_of_a_false_contract_row_holds_the_library_name_of_the_lakefile(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_probe(1, MISSING_LOG.replace("Demo", "Other"))), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root, "Other")
            (root / "lean" / "Other.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            got = pa.check(root)
        line = "lean/OtherLint.lean: no constant `Other.Linter.allowedAxioms`, which the lakefile contract of lean-bridge requires"
        self.assertEqual(got, (0, [line]), f"expected {(0, [line])!r}, observed {got!r}")

    def test_exit_0_with_no_contract_row_fails_with_a_line_that_names_the_row(self) -> None:
        got = self.check(lake_probe(0, f"{ALLOWED_ROW}\nMODULE\tDemo\nCONST\tDemo.d\tDemo\tfalse\t-\t\t\n"))
        expected = (1, ["probe printed no CONTRACT row (Demo.Linter.allowedAxioms)"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_contract_row_with_true_and_a_non_zero_exit_keeps_the_lean_exited_line(self) -> None:
        for table, map_failures in ((TABLE_HEAD, []), (None, ["MAP: missing"])):
            with self.subTest(table=table):
                got = self.check(lake_probe(1, f"{CONTRACT_ROW}\n", "boom\n"), table)
                expected = (0, ["lean exited 1:\nCONTRACT\tDemo.Linter.allowedAxioms\ttrue\nboom", *map_failures])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_contract_row_with_true_and_exit_0_passes(self) -> None:
        got = self.check(lake_probe(0, f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nCONST\tDemo.d\tDemo\tfalse\t-\t\t\n"))
        self.assertEqual(got, (1, []), f"expected {(1, [])!r}, observed {got!r}")

    def test_contract_row_with_the_wrong_field_count_is_malformed_and_is_not_a_contract_row(self) -> None:
        for row in ("CONTRACT\tDemo.Linter.allowedAxioms", "CONTRACT\tDemo.Linter.allowedAxioms\tfalse\textra"):
            with self.subTest(row=row, code=0):
                got = self.check(lake_probe(0, f"{row}\n{ALLOWED_ROW}\nMODULE\tDemo\n"))
                expected = (
                    0,
                    [
                        "probe printed no CONTRACT row (Demo.Linter.allowedAxioms)",
                        f"probe printed a `CONTRACT` row with the wrong field count: {row!r}",
                    ],
                )
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
            with self.subTest(row=row, code=1):
                got = self.check(lake_probe(1, f"{row}\n", "boom\n"))
                expected = (0, [f"lean exited 1:\n{row}\nboom"])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class LibraryName(unittest.TestCase):
    def test_lakefile_that_does_not_fit_gives_the_line_of_library_names_and_no_lake_runs(self) -> None:
        for lakefile, line in (
            (None, "LAKEFILE: missing"),
            ("lean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
            ("lean_lib «Demo»\nlean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `DemoLint`, expected exactly 1"),
        ):
            for table in (TABLE_HEAD, None):
                with self.subTest(lakefile=lakefile, table=table), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    (root / "lean").mkdir()
                    (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
                    path = root / "lean" / "lakefile.lean"
                    if lakefile is not None:
                        path.write_text(lakefile, encoding="utf-8")
                    if table is not None:
                        (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
                    before = tree_bytes(root)
                    calls: list[list[str]] = []
                    with mock.patch.object(pa, "run_lake", lake_stale(calls)):
                        count, failures = pa.check(root)
                    after = tree_bytes(root)
                    got = (count, [f.replace(str(path), "LAKEFILE") for f in failures], calls)
                    missing = [] if table is not None else [f"{root / 'THEOREM_MAP.md'}: missing"]
                    expected = (0, [line, *missing], [])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                    self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_library_name_of_the_lakefile_goes_to_the_build_check_the_probe_and_the_row_line(self) -> None:
        output = f"CONTRACT\tOther.Linter.allowedAxioms\ttrue\n{ALLOWED_ROW}\nMODULE\tOther\nCONST\tOther.a\tOther\tfalse\t-\t\t\nCONST\tDemo.b\tDemo\tfalse\t-\t\t\n"
        table = TABLE_HEAD + "| Other.a | x | y |\n| Demo.b | x | y |\n"
        calls: list[list[str]] = []
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            calls.append(args[:-1] if args[0] == "env" else args)
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, output if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root, "Other")
            (root / "lean" / "Other.lean").write_text("", encoding="utf-8")
            (root / "lean" / "Demo.lean").write_text("theorem Demo.t : True := trivial\n", encoding="utf-8")
            (root / "lean" / "Other").mkdir()
            (root / "lean" / "Other" / "Orphan.lean").write_text("", encoding="utf-8")
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
            count, failures = pa.check(root)
        head = (
            "import Lean.Util.CollectAxioms\n"
            "import Lean.DeclarationRange\n"
            "import Lean.Compiler.ImplementedByAttr\n"
            "import Lean.Compiler.ExternAttr\n"
            "import Other\n"
            "import OtherLint\n"
            "\n"
            "open Lean Elab Command in\n"
            "run_cmd do\n"
            "  let env ← getEnv\n"
            '  IO.println s!"CONTRACT\\tOther.Linter.allowedAxioms\\t{env.contains `Other.Linter.allowedAxioms}"\n'
            "\n"
            "open Lean Elab Command in\n"
            "run_cmd do\n"
            '  IO.println s!"ALLOWED\\t{String.intercalate "," (Other.Linter.allowedAxioms.toList.map toString)}"\n'
        )
        self.assertEqual(calls, [["build", "--no-build", "Other", "OtherLint"], ["env", "lean"]], f"lake calls: {calls}")
        self.assertEqual(len(probes), 1, f"expected 1 probe, observed {len(probes)}")
        self.assertEqual(probes[0][: len(head)], head, f"expected the head {head!r}, observed {probes[0][: len(head)]!r}")
        self.assertIn("    if (`Other).isPrefixOf m || m == `OtherLint then\n", probes[0], f"probe: {probes[0]!r}")
        marks = (probes[0].count("@L@"), probes[0].count("Other"))
        self.assertEqual(marks, (0, 7), f"expected no `@L@` and 7 `Other` in the probe, observed {marks}")
        lines = [
            "`Other.Orphan`: library file is not imported (transitively) by lean/Other.lean",
            "THEOREM_MAP.md:4: `Demo.b` is not a constant of a `Other` / `Other.*` module",
        ]
        self.assertEqual((count, failures), (2, lines), f"expected {(2, lines)!r}, observed {(count, failures)!r}")

    def test_library_name_is_in_the_stale_line_and_in_the_lines_of_evaluate(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_stale([])), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root, "Other")
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            _, failures = pa.check(root)
        expected = ["lean build is stale or missing; run `env -C lean lake build Other OtherLint`:\nstale"]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")
        result = probe("MODULE\tOther", allowed=False, contract=False)
        failures = pa.evaluate(result, ["Other", "Other.Orphan"], [], set(), "Other")
        expected = [
            "probe printed no CONTRACT row (Other.Linter.allowedAxioms)",
            "probe printed no ALLOWED row (Other.Linter.allowedAxioms)",
            "`Other.Orphan`: library file is not imported (transitively) by lean/Other.lean",
        ]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")
        failures = pa.evaluate(pa.parse_output(f"{CONTRACT_ROW}\nALLOWED\t\nMODULE\tOther\n"), ["Other"], [], set(), "Other")
        expected = ["Other.Linter.allowedAxioms is empty"]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")


GEN_KIND = "(a constant of a `DemoGen` / `DemoGen.*` module has none of: opaque, unsafe, partial, implemented_by, extern)"
MODEL_OUTPUT = f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\nMODULE\tDemoGen\nMODULE\tDemoLint\n"
IN_MODEL_ROOT = "a root that holds MODEL_MAP.md is a model root, which holds no THEOREM_MAP.md"


def model_lakefile(lib: str = "Demo", gen_lines: int = 1) -> str:
    """The text of a Lake configuration file with `gen_lines` library lines of the name `lib` followed by
    `Gen`, and then the library lines of `lakefile_text(lib)`."""
    return "import Lake\nopen Lake DSL\n\n" + f"lean_lib «{lib}Gen»\n\n" * gen_lines + f"lean_lib «{lib}»\n\nlean_lib «{lib}Lint»\n\nlean_lib «{lib}Test»\n"


def model_tree(root: Path, gen_lines: int = 1, model_map: bool = True) -> None:
    """Writes into `root` the lakefile `model_lakefile("Demo", gen_lines)`, an empty `lean/Demo.lean` and
    `lean/DemoGen.lean` and, with `model_map`, an empty `MODEL_MAP.md`."""
    (root / "lean").mkdir()
    (root / "lean" / "lakefile.lean").write_text(model_lakefile("Demo", gen_lines), encoding="utf-8")
    (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
    (root / "lean" / "DemoGen.lean").write_text("", encoding="utf-8")
    if model_map:
        (root / "MODEL_MAP.md").write_text("", encoding="utf-8")


class ModelRoot(unittest.TestCase):
    def checked(self, root: Path, output: str = MODEL_OUTPUT) -> tuple[int, list[str]]:
        """`pa.check(root)` with a `run_lake` that exits 0 and gives `output` for the probe; the path of `root`
        and a `/` are left out of each failure."""
        with mock.patch.object(pa, "run_lake", lake_ok(output)):
            count, failures = pa.check(root)
        return count, [f.replace(f"{root}/", "") for f in failures]

    def test_model_root_has_no_missing_map_line_and_a_root_with_neither_file_has_it(self) -> None:
        for model_map, expected in ((True, (0, [])), (False, (0, ["THEOREM_MAP.md: missing"]))):
            with self.subTest(model_map=model_map), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_tree(root, model_map=model_map)
                got = self.checked(root)
                self.assertEqual(got, expected, f"MODEL_MAP.md {model_map}: expected {expected!r}, observed {got!r}")

    def test_root_whose_model_map_is_a_folder_is_a_library_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_tree(root, model_map=False)
            (root / "MODEL_MAP.md").mkdir()
            calls: list[list[str]] = []
            with mock.patch.object(pa, "run_lake", lake_stale(calls)):
                _, failures = pa.check(root)
        got = (calls, failures[1:])
        expected = ([["build", "--no-build", "Demo", "DemoLint"]], [f"{root / 'THEOREM_MAP.md'}: missing"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_root_that_holds_a_theorem_map_is_one_line_and_its_rows_are_not_read(self) -> None:
        table = TABLE_HEAD + "| Demo.gone | x | y |\n| mathlib:Foo.bar | — | — |\n| broken row |\n"
        for kind in ("file", "folder", "dangling symlink", "symlink to a file"):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_tree(root)
                path = root / "THEOREM_MAP.md"
                if kind == "file":
                    path.write_text(table, encoding="utf-8")
                elif kind == "folder":
                    path.mkdir()
                elif kind == "dangling symlink":
                    os.symlink(root / "nothing.md", path)
                else:
                    (root / "other.md").write_text(table, encoding="utf-8")
                    os.symlink(root / "other.md", path)
                probes: list[str] = []

                def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                    if args[0] == "env":
                        probes.append(Path(args[2]).read_text(encoding="utf-8"))
                    return subprocess.CompletedProcess(["lake", *args], 0, MODEL_OUTPUT if args[0] == "env" else "", "")

                with mock.patch.object(pa, "run_lake", fake_run_lake):
                    count, failures = pa.check(root)
                got = (count, failures, [probe.count('"Foo.bar"') for probe in probes])
                expected = (0, [f"{path}: {IN_MODEL_ROOT}"], [0])
                self.assertEqual(got, expected, f"{kind}: expected {expected!r}, observed {got!r}")

    def test_theorem_map_of_a_model_root_that_cannot_be_examined_is_one_line(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on THEOREM_MAP.md."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_tree(root)
            with denied(root / "THEOREM_MAP.md", link=True):
                got = self.checked(root)
        expected = (0, ["THEOREM_MAP.md: cannot be read (PermissionError)"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_map_that_cannot_be_examined_is_one_line_before_the_lines_of_a_library_root(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on MODEL_MAP.md."""
        unexamined = "MODEL_MAP.md: cannot be read (PermissionError)"
        stale = f"THEOREM_MAP.md:3: `Demo.gone` {NOT_A_CONSTANT}"
        for table, lines in ((None, ["THEOREM_MAP.md: missing"]), (TABLE_HEAD + "| Demo.gone | x | y |\n", [stale])):
            with self.subTest(table=table), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_tree(root)
                if table is not None:
                    (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
                calls: list[list[str]] = []

                def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                    calls.append(args[:-1] if args[0] == "env" else args)
                    return subprocess.CompletedProcess(["lake", *args], 0, MODEL_OUTPUT if args[0] == "env" else "", "")

                with denied(root / "MODEL_MAP.md"), mock.patch.object(pa, "run_lake", fake_run_lake):
                    count, failures = pa.check(root)
                got = (count, [f.replace(f"{root}/", "") for f in failures], calls)
                expected = (0, [unexamined, *lines], [["build", "--no-build", "Demo", "DemoLint"], ["env", "lean"]])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_root_with_no_one_library_line_of_the_generated_library_is_one_line_and_no_lake_runs(self) -> None:
        for gen_lines in (0, 2):
            for theorem_map in (False, True):
                with self.subTest(gen_lines=gen_lines, theorem_map=theorem_map), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp).resolve()
                    model_tree(root, gen_lines=gen_lines)
                    if theorem_map:
                        (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
                    calls: list[list[str]] = []
                    with mock.patch.object(pa, "run_lake", lake_stale(calls)):
                        got = (pa.check(root), calls)
                    line = f"{root / 'lean' / 'lakefile.lean'}: {gen_lines} lean_lib line(s) with the name `DemoGen`, expected exactly 1"
                    held = [f"{root / 'THEOREM_MAP.md'}: {IN_MODEL_ROOT}"] if theorem_map else []
                    expected = ((0, [line, *held]), [])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_library_root_with_no_library_line_of_a_generated_library_runs_lake_as_before(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_tree(root, gen_lines=0, model_map=False)
            (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
            got = self.checked(root, f"{CONTRACT_ROW}\n{ALLOWED_ROW}\nMODULE\tDemo\n")
        self.assertEqual(got, (0, []), f"expected {(0, [])!r}, observed {got!r}")

    def test_gen_library_gives_the_name_or_the_line_of_the_lakefile(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            lakefile = root / "lean" / "lakefile.lean"
            missing = pa.gen_library(root, "Demo")
            model_tree(root)
            got = (missing, pa.gen_library(root, "Demo"), pa.gen_library(root, "Other"))
        expected = (
            (None, f"{lakefile}: missing"),
            ("DemoGen", None),
            (None, f"{lakefile}: 0 lean_lib line(s) with the name `OtherGen`, expected exactly 1"),
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_root_checks_the_build_of_the_generated_library_and_its_probe_imports_and_reads_it(self) -> None:
        calls: list[list[str]] = []
        probes: list[str] = []

        def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            calls.append(args[:-1] if args[0] == "env" else args)
            if args[0] == "env":
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], 0, MODEL_OUTPUT if args[0] == "env" else "", "")

        with mock.patch.object(pa, "run_lake", fake_run_lake), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_tree(root)
            got = pa.check(root)
        self.assertEqual(got, (0, []), f"expected {(0, [])!r}, observed {got!r}")
        expected_calls = [["build", "--no-build", "DemoGen", "Demo", "DemoLint"], ["env", "lean"]]
        self.assertEqual(calls, expected_calls, f"expected the lake calls {expected_calls!r}, observed {calls!r}")
        self.assertEqual(len(probes), 1, f"expected 1 probe, observed {len(probes)}")
        imports = "import Lean.Compiler.ExternAttr\nimport DemoGen\nimport Demo\nimport DemoLint\n\n"
        modules = "    if (`Demo).isPrefixOf m || m == `DemoLint || (`DemoGen).isPrefixOf m then\n"
        marks = (probes[0].count(imports), probes[0].count(modules), probes[0].count("@L@"), probes[0].count("DemoGen"))
        self.assertEqual(marks, (1, 1, 0, 2), f"expected (1, 1, 0, 2), observed {marks} in {probes[0]!r}")

    def test_probe_of_a_model_root_is_the_probe_of_a_library_root_with_two_texts_replaced(self) -> None:
        counts = [PROBE.count(old.replace("@L@", LIB)) for old, _ in pa.GEN_PROBE]
        self.assertEqual(counts, [1, 1], f"each first text of GEN_PROBE in the probe: expected [1, 1], observed {counts}")
        plain = pa.probe_source(["Foo.bar"], LIB)
        expected = plain
        for old, new in pa.GEN_PROBE:
            expected = expected.replace(old.replace("@L@", LIB), new.replace("@L@", LIB))
        got = pa.probe_source(["Foo.bar"], LIB, gen=True)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertNotEqual(got, plain, "the probe of a model root is the probe of a library root")
        self.assertEqual(plain.count("DemoGen"), 0, f"the probe of a library root names DemoGen: {plain!r}")

    def test_stale_line_of_a_model_root_names_the_three_targets(self) -> None:
        with mock.patch.object(pa, "run_lake", lake_stale([])), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            model_tree(root)
            _, failures = pa.check(root)
        expected = ["lean build is stale or missing; run `env -C lean lake build DemoGen Demo DemoLint`:\nstale"]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")

    def test_kind_of_a_constant_of_a_generated_module_fails_with_the_kind_line_of_that_library(self) -> None:
        rows = (
            row("gen.root", "unsafe", module="DemoGen"),
            row("gen.f", "opaque", module="DemoGen.Funs"),
            row("gen.f._unsafe_rec", "partial", "-", module="DemoGen.Funs"),
            row("gen.g", "extern", module="DemoGen.Sub.Leaf"),
            row("gen.unranged", "opaque,unsafe,partial,implemented_by,extern", "-", module="DemoGen.Funs"),
            row("gen.other", "opaque", module="DemoGenX"),
            row("gen.lint", "opaque", module="DemoLint"),
            row("Demo.c", "implemented_by"),
        )
        result = probe("MODULE\tDemo", "MODULE\tDemoGen", *rows)
        with_gen = pa.evaluate(result, ["Demo", "DemoGen"], [], set(), LIB, "DemoGen")
        expected = [
            f"`Demo.c`: has the kind implemented_by {NO_KIND}",
            f"`gen.f`: has the kind opaque, partial {GEN_KIND}",
            f"`gen.g`: has the kind extern {GEN_KIND}",
            f"`gen.root`: has the kind unsafe {GEN_KIND}",
        ]
        self.assertEqual(with_gen, expected, f"with the generated library: expected {expected!r}, observed {with_gen!r}")
        for gen in (None, "Other"):
            with self.subTest(gen=gen):
                without = pa.evaluate(result, ["Demo", "DemoGen"], [], set(), LIB, gen)
                self.assertEqual(without, expected[:1], f"gen {gen!r}: expected {expected[:1]!r}, observed {without!r}")

    def test_check_fails_a_generated_constant_with_a_kind_in_a_model_root_and_not_in_a_library_root(self) -> None:
        output = MODEL_OUTPUT + "MODULE\tDemoGen.Funs\n" + "".join(
            f"{one}\n"
            for one in (
                row("gen.p", "opaque", module="DemoGen.Funs"),
                row("gen.p._unsafe_rec", "partial", "-", module="DemoGen.Funs"),
                row("gen.clean", "", module="DemoGen.Funs"),
                row("gen.bad", "", module="DemoGen.Funs", axioms="sorryAx"),
            )
        )
        axiom = "`gen.bad`: depends on sorryAx (allowed: Classical.choice, Quot.sound, propext)"
        for model_map, lines in ((True, [axiom, f"`gen.p`: has the kind opaque, partial {GEN_KIND}"]), (False, [axiom])):
            with self.subTest(model_map=model_map), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_tree(root, model_map=model_map)
                (root / "lean" / "DemoGen").mkdir()
                (root / "lean" / "DemoGen" / "Funs.lean").write_text("", encoding="utf-8")
                if not model_map:
                    (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
                got = self.checked(root, output)
                self.assertEqual(got, (4, lines), f"MODEL_MAP.md {model_map}: expected {(4, lines)!r}, observed {got!r}")

    def test_file_of_the_generated_library_that_is_not_loaded_fails_in_a_model_root_alone(self) -> None:
        line = "`DemoGen.Orphan`: library file is not imported (transitively) by lean/DemoGen.lean"
        for model_map, lines in ((True, [line]), (False, [])):
            with self.subTest(model_map=model_map), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_tree(root, model_map=model_map)
                (root / "lean" / "DemoGen").mkdir()
                (root / "lean" / "DemoGen" / "Orphan.lean").write_text("", encoding="utf-8")
                if not model_map:
                    (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
                got = self.checked(root)
                self.assertEqual(got, (0, lines), f"MODEL_MAP.md {model_map}: expected {(0, lines)!r}, observed {got!r}")
        failures = pa.evaluate(probe("MODULE\tDemo"), ["Demo.A", "DemoGen", "DemoGen.B"], [], set(), LIB, "DemoGen")
        expected = [
            "`Demo.A`: library file is not imported (transitively) by lean/Demo.lean",
            "`DemoGen`: library file is not imported (transitively) by lean/DemoGen.lean",
            "`DemoGen.B`: library file is not imported (transitively) by lean/DemoGen.lean",
        ]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")

    def test_theorem_of_the_linter_module_and_of_a_generated_module_is_no_source_theorem(self) -> None:
        source = "theorem Planted.t : True := trivial\n"
        ranges = "1:0:1:8:1:17"
        consts = (
            "CONST\tDemo.t\tDemo\ttrue\t1:0:1:8:1:14\t\t\n"
            f"CONST\tPlanted.t\tDemoLint\ttrue\t{ranges}\t\t\n"
            f"CONST\tPlanted.t\tDemoGen\ttrue\t{ranges}\t\t\n"
            f"CONST\tPlanted.t\tDemoGen.Funs\ttrue\t{ranges}\t\t\n"
        )
        for model_map in (True, False):
            with self.subTest(model_map=model_map), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                model_tree(root, model_map=model_map)
                (root / "lean" / "Demo.lean").write_text("theorem Demo.t : True := trivial\n", encoding="utf-8")
                (root / "lean" / "DemoGen").mkdir()
                for name in ("DemoLint.lean", "DemoGen.lean", "DemoGen/Funs.lean"):
                    (root / "lean" / name).write_text(source, encoding="utf-8")
                if not model_map:
                    (root / "THEOREM_MAP.md").write_text(TABLE_HEAD, encoding="utf-8")
                got = self.checked(root, MODEL_OUTPUT + "MODULE\tDemoGen.Funs\n" + consts)
                self.assertEqual(got, (4, []), f"MODEL_MAP.md {model_map}: expected {(4, [])!r}, observed {got!r}")

    def test_source_theorems_are_those_of_the_library_modules_and_each_module_file_is_read_one_time(self) -> None:
        lines = ["theorem Planted.t : True := trivial"]
        modules = ("Demo", "Demo.Sub", "DemoLint", "DemoGen", "DemoGen.Funs", "DemoX", "Other.Demo")
        consts = [pa.Const(f"{m}.Planted.t", m, True, (1, 0, 1, 8, 1, 17), (), (), True) for m in modules]
        result = pa.ProbeResult(consts=[*consts, *consts])
        read: list[str] = []

        def read_lines(module: str) -> list[str]:
            read.append(module)
            return lines

        got = (pa.source_theorems(result, read_lines, LIB), read)
        expected = ({"Demo.Planted.t", "Demo.Sub.Planted.t"}, list(modules))
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `pa.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = pa.main(argv)
    return code, out.getvalue(), err.getvalue()


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        with mock.patch.object(pa, "check", side_effect=AssertionError("check ran")):
            got = main_output(["print_axioms.py", "root", "more"])
        expected = (2, "", "Usage: print_axioms.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(pa.__file__).resolve())
            for script in scripts:
                check = mock.Mock(return_value=(3, []))
                with self.subTest(script=script), mock.patch.object(pa, "__file__", script), mock.patch.object(pa, "check", check):
                    got = (main_output(["print_axioms.py"]), check.call_args_list)
                    expected = ((0, "print_axioms: ok (3 constant(s))\n", ""), [mock.call(root)])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        check = mock.Mock(return_value=(0, ["x"]))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(pa, "check", check):
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = (main_output(["print_axioms.py", str(link)]), check.call_args_list)
        expected = ((1, "x\nprint_axioms: 1 failure(s) over 0 constant(s)\n", ""), [mock.call(real)])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with mock.patch.object(pa, "check", return_value=(0, ["unused ∀ binder"])), contextlib.redirect_stdout(out):
            code = pa.main(["print_axioms.py", "root"])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"unused \\u2200 binder\nprint_axioms: 1 failure(s) over 0 constant(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThisRepo(unittest.TestCase):
    def test_current_table_passes_and_each_row_is_checked(self) -> None:
        names, failure = pa.lakefile_names.library_names(REPO)
        self.assertIsNotNone(names, f"expected the library names, observed the failure {failure!r}")
        lib = names.lib
        rows = {i: line for i, (_, line) in pa.ctm.map_rows(REPO / "THEOREM_MAP.md")[0].items()}
        own = [i for i in rows if not i.startswith(pa.MATHLIB_PREFIX)]
        self.assertTrue(own, f"expected a row with no `mathlib:` prefix, observed the rows {sorted(rows)}")
        consts = [f"CONST\t{i}\t{lib}.X\tfalse\t-\t\t" for i in rows]
        failures = pa.unresolved_rows(probe(f"MODULE\t{lib}.X", *consts), rows, lib)
        self.assertEqual(failures, [], f"each row has a constant: expected [], observed {failures}")
        for lean_id in own:
            with self.subTest(lean_id=lean_id):
                rest = [c for c in consts if c.split("\t")[1] != lean_id]
                failures = pa.unresolved_rows(probe(f"MODULE\t{lib}.X", *rest), rows, lib)
                expected = [f"THEOREM_MAP.md:{rows[lean_id]}: `{lean_id}` is not a constant of a `{lib}` / `{lib}.*` module"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        prefix = "mathlib:"
        mathlib = {i: i[len(prefix) :] for i in rows if i.startswith(prefix)}
        held = [f"MATHLIB\t{name}\ttrue" for name in mathlib.values()]
        failures = pa.unresolved_mathlib_rows(probe(*held), rows)
        self.assertEqual(failures, [], f"each `mathlib:` name held: expected [], observed {failures}")
        for lean_id, name in mathlib.items():
            expected = [f"THEOREM_MAP.md:{rows[lean_id]}: `{lean_id}` is not a constant of the environment of the probe"]
            others = [row for row in held if row != f"MATHLIB\t{name}\ttrue"]
            for label, result in (("no row", probe(*others)), ("false", probe(*others, f"MATHLIB\t{name}\tfalse"))):
                with self.subTest(lean_id=lean_id, label=label):
                    failures = pa.unresolved_mathlib_rows(result, rows)
                    self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")


if __name__ == "__main__":
    unittest.main()
