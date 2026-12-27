#!/usr/bin/env python3
"""Unit tests for check_model (no Lean needed)."""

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
import check_model as cm  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_script  # noqa: E402
from test_print_axioms import model_lakefile  # noqa: E402

LIB = "Demo"
GEN = "DemoGen"
HEADER = "| Lean id | Rust item | generated definition | external entries | hypotheses | meets |"
HEAD = HEADER + "\n|---|---|---|---|---|---|\n"
ROW = "| Demo.f_spec | src/lib.rs::f | c.f | ext.reserve (c), ext.map (a), ext.Err (a) | h: Demo.h_model, hfits | Lib.thm |\n"
TABLE = "# MODEL_MAP\n\n" + HEAD + ROW
FUNS = "/-- [c::f]:\n    Source: 'src/lib.rs', lines 1:0-2:1 -/\ndef c.f : Nat := 0\n"
TYPES = "/-- [c::T]\n    Source: 'src/types.rs', lines 1:0-2:1 -/\nstructure c.T where\n"
LEAN = (
    "namespace Demo\n\n"
    "theorem f_spec : True := trivial\n\n"
    "theorem h_model : True := trivial\n\n"
    "-- MODEL_MAP: none (a step of `f_spec`)\n"
    "theorem step : True := trivial\n\n"
    "end Demo\n"
)
FORMS = {
    "Lean id": "a Lean name",
    "Rust item": "`<path>.rs::<item>`, a path of segments of `A-Za-z0-9_.-` joined by `/` and Rust identifiers joined by `::`",
    "generated definition": "a Lean name",
    "external entries": "`none`, or one or more of `<Lean name> (a)` and `<Lean name> (c)` joined by `, `",
    "hypotheses": "`none`, or one or more of `<name>` and `<name>: <Lean name>` joined by `, `",
    "meets": "`none`, a Lean name, or `mathlib:` and a Lean name",
}
BUILD_CHECK = ["build", "--no-build", "DemoGen", "Demo", "DemoLint"]
ARBITRARY = "application of `Classical.arbitrary` under its leading lambdas"


def decl(name: str, module: str, theorem: bool = False) -> str:
    """The `DECL` row of the constant `name` of the module `module`."""
    return f"DECL\t{name}\t{module}\t{'true' if theorem else 'false'}"


DECLS = (
    decl("c.f", "DemoGen.Funs"),
    decl("ext.reserve", "DemoGen.FunsExternal"),
    decl("ext.reserve._proof_1", "DemoGen.FunsExternal", True),
    decl("ext.map", "DemoGen.FunsExternal"),
    decl("ext.Err", "DemoGen.TypesExternal"),
    decl("Demo.f_spec", "Demo", True),
    decl("Demo.h_model", "Demo.Sub", True),
    decl("Demo.step", "Demo", True),
    decl("Demo.HReserve", "Demo"),
)
FORMC = ("FORMC\text.reserve",)


def output(*rows: str, done: str | None = None) -> str:
    """The probe output with the rows `rows`, each on its line, and then the `DONE` row `done`, or the `DONE`
    row that counts the `DECL` rows and the `FORMC` rows of `rows` when `done` is `None`."""
    counted = f"DONE\t{sum(r.startswith('DECL' + chr(9)) for r in rows)}\t{sum(r.startswith('FORMC' + chr(9)) for r in rows)}"
    return "".join(f"{line}\n" for line in (*rows, counted if done is None else done))


OUTPUT = output(*DECLS, *FORMC)
PROBE_TEXT = """import Lean.Elab.Command
import Lean.Meta.Basic
import DemoGen
import Demo

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut decls : Nat := 0
  let mut formc : Array ConstantInfo := #[]
  for i in [:mods.size] do
    let m := mods[i]!
    let external := m == `DemoGen.FunsExternal || m == `DemoGen.TypesExternal
    if external || m == `DemoGen.Funs || (`Demo).isPrefixOf m then
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n
          | do
            IO.println s!"SKIP\\t{n}\\t{m}"
            continue
        decls := decls + 1
        IO.println s!"DECL\\t{n}\\t{m}\\t{ci matches .thmInfo _}"
        if m == `DemoGen.FunsExternal then
          if let some v := ci.value? then
            let mut e := v
            while e.isLambda || e.isMData do
              e := if e.isMData then e.mdataExpr! else e.bindingBody!
            if e.getAppFn.isConstOf `Classical.arbitrary then
              formc := formc.push ci
              IO.println s!"FORMC\\t{n}"
  for i in [:formc.size] do
    for j in [i + 1:formc.size] do
      let a := formc[i]!
      let b := formc[j]!
      let same ← liftTermElabM <| withTransparency .all do
        let ta := a.type.instantiateLevelParams a.levelParams (← mkFreshLevelMVars a.levelParams.length)
        let tb := b.type.instantiateLevelParams b.levelParams (← mkFreshLevelMVars b.levelParams.length)
        isDefEq ta tb
      if same then
        IO.println s!"SAME\\t{a.name}\\t{b.name}"
  IO.println s!"DONE\\t{decls}\\t{formc.size}"
"""


def table(*rows: str) -> str:
    """The table text with the header, the separator and the row lines `rows`."""
    return HEAD + "".join(f"{row}\n" for row in rows)


def row(
    lean_id: str = "Demo.f_spec",
    rust: str = "src/lib.rs::f",
    generated: str = "c.f",
    entries: str = "none",
    hypotheses: str = "none",
    meets: str = "none",
) -> str:
    """The row line of the six cells."""
    return f"| {lean_id} | {rust} | {generated} | {entries} | {hypotheses} | {meets} |"


def parsed(*rows: str) -> list[cm.Row]:
    """The rows that `cm.table_rows` gives for the table of the row lines `rows`, which has no failure line."""
    found, failures = cm.table_rows(table(*rows))
    assert failures == [], failures
    return found


def model_root(tmp: Path, text: str | bytes | None = TABLE, lean: str = LEAN, gen_lines: int = 1) -> Path:
    """Makes the crate folder `tmp/crate` with `src/lib.rs` and `src/types.rs`, and in it the model root
    `model`: the lakefile `model_lakefile("Demo", gen_lines)`, `lean/Demo.lean` with `lean`, the generated
    files `FUNS` and `TYPES`, the manifest that `model_files.root_manifest_text` gives, and `MODEL_MAP.md`
    with `text` unless it is `None`. Returns the model root."""
    root = tmp.resolve() / "crate" / "model"
    (root / "lean" / GEN).mkdir(parents=True)
    (root.parent / "src").mkdir()
    (root.parent / "src" / "lib.rs").write_text("pub fn f() {}\n", encoding="utf-8")
    (root.parent / "src" / "types.rs").write_text("pub struct T;\n", encoding="utf-8")
    (root / "lean" / "lakefile.lean").write_text(model_lakefile(LIB, gen_lines), encoding="utf-8")
    (root / "lean" / "Demo.lean").write_text(lean, encoding="utf-8")
    (root / "lean" / GEN / "Funs.lean").write_text(FUNS, encoding="utf-8")
    (root / "lean" / GEN / "Types.lean").write_text(TYPES, encoding="utf-8")
    manifest, failures = cm.model_files.root_manifest_text(root, LIB)
    assert manifest is not None, failures
    (root / "generated.sha256").write_text(manifest, encoding="utf-8")
    if isinstance(text, bytes):
        (root / "MODEL_MAP.md").write_bytes(text)
    elif text is not None:
        (root / "MODEL_MAP.md").write_text(text, encoding="utf-8")
    return root


class FakeLake:
    """A `run_lake` that records each call, without the path of the probe, and the text of each probe. The
    build check exits `stale`, and the probe run exits `code` with `stdout`."""

    def __init__(self, stdout: str = OUTPUT, code: int = 0, stale: int = 0, error: BaseException | None = None) -> None:
        self.stdout, self.code, self.stale, self.error = stdout, code, stale, error
        self.calls: list[list[str]] = []
        self.probes: list[str] = []

    def __call__(self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        self.folder = lean_dir
        if self.error is not None:
            self.calls.append(args)
            raise self.error
        if args[0] == "env":
            self.calls.append(args[:-1])
            self.probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], self.code, self.stdout, "err\n" if self.code else "")
        self.calls.append(args)
        return subprocess.CompletedProcess(["lake", *args], self.stale, "", "stale\n" if self.stale else "")


def checked(root: Path, lake: FakeLake | None = None) -> tuple[list[str], tuple[int, int, int], list[list[str]]]:
    """`cm.check(root)` with `pa.run_lake` = `lake`, a `FakeLake()` by default: the failure lines with the path
    of the crate folder and a `/` left out, the three numbers, and the lake calls."""
    lake = FakeLake() if lake is None else lake
    with mock.patch.object(cm.pa, "run_lake", lake):
        failures, counts = cm.check(root)
    return [f.replace(f"{root.parent}/", "") for f in failures], counts, lake.calls


class Cells(unittest.TestCase):
    def test_row_of_six_cells_gives_its_id_file_definition_entries_and_hypotheses(self) -> None:
        got = cm.table_rows(TABLE)
        expected_row = cm.Row(
            5,
            "Demo.f_spec",
            "src/lib.rs",
            "c.f",
            (("ext.reserve", "c"), ("ext.map", "a"), ("ext.Err", "a")),
            (("h", "Demo.h_model"), ("hfits", None)),
        )
        self.assertEqual(got, ([expected_row], []), f"expected {([expected_row], [])!r}, observed {got!r}")

    def test_cell_none_is_no_entry_no_hypothesis_and_no_met_row(self) -> None:
        got = cm.table_rows(table(row()))
        expected = ([cm.Row(3, "Demo.f_spec", "src/lib.rs", "c.f", (), ())], [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_cells_that_fit_are_read_with_guillemets_removed_and_white_space_around_a_cell_left_out(self) -> None:
        line = "|  Demo.«odd name»\t| crates/x-y/src/a.b.rs::K::from_fn |   «c».f' | «a, b».c (a), d₁ (c) | h', h₁: Demo.«m: n», «x y» | Lib.«t u».v |  \t"
        got = cm.table_rows(table(line))
        expected_row = cm.Row(
            3,
            "Demo.odd name",
            "crates/x-y/src/a.b.rs",
            "c.f'",
            (("a, b.c", "a"), ("d₁", "c")),
            (("h'", None), ("h₁", "Demo.m: n"), ("x y", None)),
        )
        self.assertEqual(got, ([expected_row], []), f"expected {([expected_row], [])!r}, observed {got!r}")

    def test_cell_that_does_not_fit_is_one_line_with_its_column_and_its_text(self) -> None:
        cases = {
            "Lean id": ("`Demo.f_spec`", "Demo.f spec", "", "1x", "Demo..x", "Demo.x (a)"),
            "Rust item": (
                "src/lib.rs",
                "src/lib.rs::",
                "/src/lib.rs::f",
                "src/lib.py::f",
                "src/lib.rs::Kernel::",
                "src/lib.rs::1f",
                "src//lib.rs::f",
                "src/lib.rs::f g",
                "src/lib.rs::f-g",
                "`src/lib.rs::f`",
                "src/a b.rs::f",
                "the same",
                "",
            ),
            "generated definition": ("`c.f`", "c.f, c.g", "", "c.f (a)", "c .f"),
            "external entries": (
                "",
                "ext.map",
                "ext.map (b)",
                "ext.map(a)",
                "ext.map  (a)",
                "ext.map (a),ext.x (c)",
                "ext.map (a),",
                "ext.map (a) ,ext.x (c)",
                "none, ext.map (a)",
                "ext.map (a), none",
                "ext.map (a) (c)",
                "ext.map (a); ext.x (c)",
                "`ext.map` (a)",
                "as identity_spec",
                "None",
            ),
            "hypotheses": (
                "",
                "h:Demo.m",
                "h:",
                "h : Demo.m",
                "h: Demo.m,hfits",
                "h: Demo.m: Demo.n",
                "a.b",
                "`h`",
                "two sizes",
                "h,g",
                "h; g",
            ),
            "meets": (
                "",
                "`Lib.thm`",
                "mathlib:",
                "mathlib: Nat.add_comm",
                "mathlib:mathlib:Nat.add_comm",
                "Mathlib:Nat.add_comm",
                "lib:Nat.add_comm",
                "Nat.add_comm:mathlib",
                "mathlib:Nat add_comm",
                "none: x",
                "Lib.a, Lib.b",
                "Lib thm",
            ),
        }
        keys = {"Lean id": "lean_id", "Rust item": "rust", "generated definition": "generated", "external entries": "entries", "hypotheses": "hypotheses", "meets": "meets"}
        for column, texts in cases.items():
            for text in texts:
                with self.subTest(column=column, text=text):
                    rows, failures = cm.table_rows(table(row(**{keys[column]: text})))
                    line = f"MODEL_MAP.md:3: the cell `{column}` is `{text}`, expected {FORMS[column]}"
                    kept = cm.Row(
                        3,
                        "Demo.f_spec",
                        None if column == "Rust item" else "src/lib.rs",
                        None if column == "generated definition" else "c.f",
                        (),
                        (),
                    )
                    expected = ([] if column == "Lean id" else [kept], [line])
                    self.assertEqual((rows, failures), expected, f"expected {expected!r}, observed {(rows, failures)!r}")

    def test_cell_meets_fits_for_none_a_lean_name_and_mathlib_with_a_lean_name(self) -> None:
        for text in ("none", "Lib.thm", "Demo.«one pos»", "mathlib:Nat.add_comm", "mathlib:«a b».c", "mathlib:none"):
            with self.subTest(text=text):
                got = cm.table_rows(table(row(meets=text)))
                expected = ([cm.Row(3, "Demo.f_spec", "src/lib.rs", "c.f", (), ())], [])
                self.assertEqual(got, expected, f"{text!r}: expected {expected!r}, observed {got!r}")

    def test_each_cell_of_a_row_that_does_not_fit_is_one_line_in_the_order_of_the_columns(self) -> None:
        rows, failures = cm.table_rows(table("| a b | x | c d | e | f: | g h |", row("Demo.kept")))
        expected = [f"MODEL_MAP.md:3: the cell `{column}` is `{text}`, expected {FORMS[column]}" for column, text in zip(FORMS, ("a b", "x", "c d", "e", "f:", "g h"))]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")
        self.assertEqual([r.lean_id for r in rows], ["Demo.kept"], f"observed {rows!r}")

    def test_table_line_that_is_no_row_of_six_cells_is_one_line(self) -> None:
        five = "| Demo.a | src/lib.rs::f | c.f | none | none |"
        seven = "| Demo.b | src/lib.rs::f | c.f | none | none | none | none |"
        open_end = "| Demo.c | src/lib.rs::f | c.f | none | none | none"
        text = table(five, "|:---|---:|:-:|---|---|---|", seven, open_end, "|", row("Demo.kept")) + "\nnot a table line\n"
        rows, failures = cm.table_rows(text)
        expected = [f"MODEL_MAP.md:{n}: table line is not a row of 6 cells" for n in (3, 5, 6, 7)]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")
        self.assertEqual([(r.line, r.lean_id) for r in rows], [(8, "Demo.kept")], f"observed {rows!r}")

    def test_line_above_the_header_that_starts_with_a_bar_is_one_line_and_no_row(self) -> None:
        above = "line starts with `|` above the `| Lean id` header line"
        lost = row("Demo.lost", generated="c.gone", entries="ext.nothing (a)")
        for head, lines, first in (
            (f"| Lean  id | Rust item |\n|---|---|\n{lost}\n\n", [f"MODEL_MAP.md:{n}: {above}" for n in (1, 2, 3)], 7),
            (f"  {lost}\n", [f"MODEL_MAP.md:1: {above}"], 4),
            ("# MODEL_MAP\n\ntext | with a bar\n- | no\n\n", [], 8),
        ):
            with self.subTest(head=head):
                rows, failures = cm.table_rows(head + table(row()))
                got = ([(r.line, r.lean_id) for r in rows], failures)
                expected = ([(first, "Demo.f_spec")], lines)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_line_below_the_table_that_starts_with_a_bar_is_one_line_and_no_row(self) -> None:
        below = "line starts with `|` below the table, which ends before line"
        wrong = row("Demo.gone", generated="c.gone", entries="ext.nothing (a)")
        for tail, lines in (
            (f"\n{wrong}\n", [f"MODEL_MAP.md:5: {below} 4"]),
            (f" {wrong}\n", [f"MODEL_MAP.md:4: {below} 4"]),
            (f"\t{wrong}\n{wrong}\n", [f"MODEL_MAP.md:4: {below} 4", f"MODEL_MAP.md:5: {below} 4"]),
            ("text\n\n## More\n\n| a | b |\n|---|---|\n  |\n", [f"MODEL_MAP.md:{n}: {below} 4" for n in (8, 9, 10)]),
            ("\ntext | with a bar\n- | no\n", []),
            ("", []),
        ):
            with self.subTest(tail=tail):
                rows, failures = cm.table_rows(table(row()) + tail)
                got = ([(r.line, r.lean_id) for r in rows], failures)
                expected = ([(3, "Demo.f_spec")], lines)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_second_header_line_is_one_line_in_the_table_and_below_it_and_no_row(self) -> None:
        second = "second `| Lean id` header line; the header is line"
        text = f"# MODEL_MAP\n\n{HEAD}{row()}\n{HEADER}\n{row('Demo.b')}\n\ntext\n{HEAD}{row('Demo.c')}\n| Lean identifier |\n"
        rows, failures = cm.table_rows(text)
        got = ([(r.line, r.lean_id) for r in rows], failures)
        below = "line starts with `|` below the table, which ends before line 8"
        expected = (
            [(5, "Demo.f_spec"), (7, "Demo.b")],
            [
                f"MODEL_MAP.md:6: {second} 3",
                f"MODEL_MAP.md:10: {second} 3",
                f"MODEL_MAP.md:11: {below}",
                f"MODEL_MAP.md:12: {below}",
                f"MODEL_MAP.md:13: {second} 3",
            ],
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_header_with_other_cells_is_one_line_and_its_rows_are_read(self) -> None:
        for header in (
            "| Lean id | Rust item | external entries | hypotheses | meets |",
            "| Lean id | Rust item | generated definition | external entries | hypotheses | meets | more |",
            "| Lean id | Rust test | generated definition | external entries | hypotheses | meets |",
            "| Lean id | Rust item | generated definition | external entries | hypotheses | meets",
            "| Lean identifier | Rust item | generated definition | external entries | hypotheses | meets |",
        ):
            with self.subTest(header=header):
                rows, failures = cm.table_rows(f"text\n{header}\n|---|\n{row()}\n")
                expected = [f"MODEL_MAP.md:2: the header is not `{HEADER}`"]
                self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")
                self.assertEqual([(r.line, r.lean_id) for r in rows], [(4, "Demo.f_spec")], f"observed {rows!r}")

    def test_text_with_no_header_line_has_no_row_and_the_no_header_line_after_a_line_per_line_that_starts_with_a_bar(
        self,
    ) -> None:
        above = "line starts with `|` above the `| Lean id` header line"
        for text, bars in (
            ("", 0),
            ("# MODEL_MAP\n", 0),
            (f" {HEADER}\n|---|\n{row()}\n", 3),
            (f"|Lean id | x |\n{row()}\n", 2),
        ):
            with self.subTest(text=text):
                got = cm.table_rows(text)
                lines = [f"MODEL_MAP.md:{n}: {above}" for n in range(1, bars + 1)]
                expected = ([], [*lines, "MODEL_MAP.md: no `| Lean id` table header"])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_second_row_of_an_id_is_one_line_and_no_row(self) -> None:
        rows, failures = cm.table_rows(table(row("Demo.a", generated="c.first"), row("Demo.b"), row("«Demo».a", generated="c.second"), row("Demo.a")))
        expected = [f"MODEL_MAP.md:{n}: duplicate row for `Demo.a` (first at line 3)" for n in (5, 6)]
        self.assertEqual(failures, expected, f"expected {expected!r}, observed {failures!r}")
        got = [(r.line, r.lean_id, r.generated) for r in rows]
        self.assertEqual(got, [(3, "Demo.a", "c.first"), (4, "Demo.b", "c.f")], f"observed {got!r}")

    def test_lines_are_the_texts_between_newline_characters(self) -> None:
        rows, failures = cm.table_rows(f"a\x0cb\x85c\r{HEADER}\n{HEAD}{row()}\n")
        self.assertEqual(([r.line for r in rows], failures), ([4], []), f"observed {(rows, failures)!r}")


class Coverage(unittest.TestCase):
    def decls(self, lean: str) -> tuple[list[tuple[str, int, bool]], list[str]]:
        """The (name, line, opted out) of each declaration and the failure lines of `cm.model_decls` for a
        `lean/Demo.lean` that holds `lean`."""
        with tempfile.TemporaryDirectory() as tmp:
            lean_dir = Path(tmp) / "lean"
            lean_dir.mkdir()
            (lean_dir / "Demo.lean").write_text(lean, encoding="utf-8")
            decls, failures = cm.model_decls(lean_dir, LIB)
        return [(d.qualified, d.line, d.opted_out) for d in decls], failures

    def test_opt_out_line_is_read_above_a_declaration_with_blank_lines_comments_docstrings_and_attributes_between(self) -> None:
        lean = (
            "namespace Demo\n"
            "-- MODEL_MAP: none (a step)\n"
            "theorem a : True := trivial\n"
            "-- MODEL_MAP: none (a step)\n\n-- a comment\n/-- doc -/\n@[simp]\n"
            "theorem b : True := trivial\n"
            "--MODEL_MAP:none(x)\n"
            "private lemma c : True := trivial\n"
            "-- MODEL_MAP: none (a step)\ndef d : Nat := 0\n"
            "theorem e : True := trivial\n"
            "-- MODEL_MAP: none\n"
            "theorem f : True := trivial\n"
            "-- MODEL_MAP: none ()\n"
            "theorem g : True := trivial\n"
            "-- WITNESS: none (a step)\n"
            "theorem h : True := trivial\n"
            "-- MODEL_MAP: some (a step)\n"
            "theorem i : True := trivial\n"
            "end Demo\n"
        )
        got = self.decls(lean)
        expected = (
            [
                ("Demo.a", 3, True),
                ("Demo.b", 9, True),
                ("Demo.c", 11, True),
                ("Demo.e", 14, False),
                ("Demo.f", 16, False),
                ("Demo.g", 18, False),
                ("Demo.h", 20, False),
                ("Demo.i", 22, False),
            ],
            [],
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_decls_gives_its_pattern_to_the_scan_and_the_scan_of_check_theorem_map_keeps_the_witness_pattern(
        self,
    ) -> None:
        witness = cm.ctm.OPT_OUT_RE
        seen: list[tuple[object, ...]] = []

        def recording(*arguments: object) -> tuple[list[object], list[str]]:
            seen.append(arguments)
            return [], []

        with mock.patch.object(cm.ctm, "library_decls", recording):
            cm.model_decls(Path("lean"), LIB)
        expected = [(Path("lean"), LIB, cm.OPT_OUT_RE)]
        self.assertEqual(seen, expected, f"expected {expected!r}, observed {seen!r}")
        self.decls("-- MODEL_MAP: none (x)\ntheorem Demo.a : True := trivial\n")
        self.assertIs(cm.ctm.OPT_OUT_RE, witness, "the pattern of check_theorem_map after a scan is not the one before it")
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "Demo.lean").write_text("-- WITNESS: none (x)\ntheorem Demo.a : True := trivial\n-- MODEL_MAP: none (x)\ntheorem Demo.b : True := trivial\n", encoding="utf-8")
            opted = [(d.qualified, d.opted_out) for d in cm.ctm.library_decls(Path(tmp), LIB)[0]]
        self.assertEqual(opted, [("Demo.a", True), ("Demo.b", False)], f"check_theorem_map after a scan of check_model: observed {opted!r}")

    def lines(self, lean: str, *rows: str, scanned: bool = True) -> list[str]:
        """The lines of `cm.coverage_failures` for the rows `rows` and a `lean/Demo.lean` that holds `lean`,
        with the path of that file as `Demo.lean`."""
        with tempfile.TemporaryDirectory() as tmp:
            lean_dir = Path(tmp) / "lean"
            lean_dir.mkdir()
            (lean_dir / "Demo.lean").write_text(lean, encoding="utf-8")
            decls, failures = cm.model_decls(lean_dir, LIB)
            self.assertEqual(failures, [], f"scan failures: {failures!r}")
            return [f.replace(f"{lean_dir}/", "") for f in cm.coverage_failures(parsed(*rows), decls, LIB, scanned)]

    def test_theorem_with_a_row_or_a_mention_as_a_model_theorem_or_an_opt_out_is_no_line(self) -> None:
        got = self.lines(LEAN, row(hypotheses="h: Demo.h_model"))
        self.assertEqual(got, [], f"expected [], observed {got!r}")

    def test_theorem_with_no_row_no_mention_and_no_opt_out_is_one_line_with_its_file_and_line(self) -> None:
        no_row = "has no MODEL_MAP row, is no model theorem of a row and has no `-- MODEL_MAP: none (...)` opt-out"
        cases = (
            ((row(),), [f"Demo.lean:5: `Demo.h_model` {no_row}"]),
            ((row("Demo.h_model"),), [f"Demo.lean:3: `Demo.f_spec` {no_row}"]),
            ((), [f"Demo.lean:3: `Demo.f_spec` {no_row}", f"Demo.lean:5: `Demo.h_model` {no_row}"]),
            ((row(hypotheses="h_model"),), [f"Demo.lean:5: `Demo.h_model` {no_row}"]),
            ((row(hypotheses="h: h_model"),), [f"Demo.lean:5: `Demo.h_model` {no_row}"]),
            ((row(entries="Demo.h_model (a)", generated="Demo.h_model", meets="Demo.h_model"),), [f"Demo.lean:5: `Demo.h_model` {no_row}"]),
        )
        for rows, expected in cases:
            with self.subTest(rows=rows):
                got = self.lines(LEAN, *rows)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_row_whose_id_is_no_theorem_of_the_library_is_one_line(self) -> None:
        lean = LEAN + "def Demo.d : Nat := 0\n"
        no_theorem = "is no `theorem` or `lemma` of the library `Demo`"
        got = self.lines(lean, row(hypotheses="h: Demo.h_model, g: Demo.absent"), row("Demo.d"), row("Demo.gone"), row("f_spec"), row("Demo.step"))
        expected = [f"MODEL_MAP.md:{n}: `{name}` {no_theorem}" for n, name in ((4, "Demo.d"), (5, "Demo.gone"), (6, "f_spec"))]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        unscanned = self.lines(lean, row(hypotheses="h: Demo.h_model"), row("Demo.gone"), scanned=False)
        self.assertEqual(unscanned, [], f"with a failure of the scan: expected [], observed {unscanned!r}")

    def test_theorem_with_a_row_and_an_opt_out_is_no_line(self) -> None:
        got = self.lines(LEAN, row(hypotheses="h: Demo.h_model, s: Demo.step"), row("Demo.step"))
        self.assertEqual(got, [], f"expected [], observed {got!r}")


class RustFiles(unittest.TestCase):
    def test_row_whose_rust_file_no_source_line_names_is_one_line(self) -> None:
        rows = parsed(row("Demo.a"), row("Demo.b", rust="src/other.rs::g"), row("Demo.c", rust="lib.rs::f"), row("Demo.d", rust="../src/lib.rs::f"))
        unfit, _ = cm.table_rows(table(row("Demo.e", rust="x")))
        expected_paths = ["../src/lib.rs", "lean/DemoGen/Funs.lean", "lean/DemoGen/Types.lean"]
        got = cm.rust_failures([*rows, *unfit], expected_paths)
        no_source = "no `Source:` line of a generated file names the Rust file"
        expected = [f"MODEL_MAP.md:4: {no_source} `src/other.rs`", f"MODEL_MAP.md:5: {no_source} `lib.rs`", f"MODEL_MAP.md:6: {no_source} `../src/lib.rs`"]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ParseOutput(unittest.TestCase):
    def test_rows_of_the_five_keywords(self) -> None:
        r = cm.parse_output(output(*DECLS, *FORMC, "SAME\text.reserve\text.other", "SKIP\text.gone\tDemoGen.Funs"))
        got = (r.decls[0], r.decls[2], len(r.decls), r.formc, r.same, r.skipped, r.done, r.malformed)
        expected = (
            ("c.f", "DemoGen.Funs", False),
            ("ext.reserve._proof_1", "DemoGen.FunsExternal", True),
            9,
            ["ext.reserve"],
            [("ext.reserve", "ext.other")],
            [("ext.gone", "DemoGen.Funs")],
            ("9", "1"),
            [],
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_row_with_the_wrong_field_count_is_malformed(self) -> None:
        for line in (
            "DECL\tc.f\tDemoGen.Funs",
            "DECL\tc.f\tDemoGen.Funs\ttrue\textra",
            "FORMC\ta\tb",
            "SAME\ta",
            "SAME\ta\tb\tc",
            "SKIP\ta",
            "DONE\t1",
            "DONE\t1\t2\t3",
        ):
            with self.subTest(line=line):
                r = cm.parse_output(f"{line}\n")
                got = (r.decls, r.formc, r.same, r.skipped, r.done, r.malformed)
                self.assertEqual(got, ([], [], [], [], None, [line]), f"{line!r}: observed {got!r}")

    def test_unrelated_lines_are_ignored_and_lines_are_the_texts_between_newline_characters(self) -> None:
        r = cm.parse_output("warning: x\nDECLS\ta\tb\ttrue\nDECL\nFORMC\n\nFORMC\ta\x0cb\x85c\nMODULE\tDemo\n")
        got = (r.decls, r.formc, r.same, r.skipped, r.done, r.malformed)
        self.assertEqual(got, ([], ["a\x0cb\x85c"], [], [], None, []), f"observed {got!r}")


class ProbeFailures(unittest.TestCase):
    def lines(self, rows: list[cm.Row] | None, *probe_rows: str, done: str | None = None) -> list[str]:
        """The lines of `cm.probe_failures` for the rows `rows` and the probe output `output(*probe_rows)`."""
        return cm.probe_failures(rows, cm.parse_output(output(*probe_rows, done=done)), LIB, GEN)

    def test_rows_that_name_constants_of_their_modules_give_no_line(self) -> None:
        got = self.lines(cm.table_rows(TABLE)[0], *DECLS, *FORMC)
        self.assertEqual(got, [], f"expected [], observed {got!r}")

    def test_lines_of_the_probe_output_come_first(self) -> None:
        got = self.lines([], "DECL\ttoo\tfew", "SKIP\text.gone\tDemoGen.FunsExternal", "FORMC\ta\tb", done="DONE\t0\t0")
        expected = [
            "probe printed a `DECL` row with the wrong field count: 'DECL\\ttoo\\tfew'",
            "probe printed a `FORMC` row with the wrong field count: 'FORMC\\ta\\tb'",
            "`ext.gone`: constant of module `DemoGen.FunsExternal` that the environment of the probe does not hold",
        ]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_output_with_no_done_row_or_with_other_counts_is_one_line(self) -> None:
        result = cm.parse_output("".join(f"{line}\n" for line in (*DECLS, *FORMC)))
        got = cm.probe_failures(cm.table_rows(TABLE)[0], result, LIB, GEN)
        self.assertEqual(got, ["probe printed no DONE row"], f"observed {got!r}")
        for done in ("DONE\t8\t1", "DONE\t9\t0", "DONE\t09\t1", "DONE\t\t"):
            with self.subTest(done=done):
                got = self.lines(cm.table_rows(TABLE)[0], *DECLS, *FORMC, done=done)
                a, b = done.split("\t")[1:]
                expected = [f"probe printed 9 DECL row(s) and 1 FORMC row(s), and its DONE row counts {a} and {b}"]
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_generated_definition_that_is_no_constant_of_the_funs_module_is_one_line(self) -> None:
        rows = parsed(row(), row("Demo.b", generated="ext.map"), row("Demo.c", generated="c.gone"), row("Demo.d", generated="Demo.f_spec"), row("Demo.e", generated="c.sub"))
        got = self.lines(rows, *DECLS, *FORMC, decl("c.sub", "DemoGen.Funs.Sub"), decl("c.x", "DemoGen"))
        no_funs = "is no constant of the module `DemoGen.Funs`"
        expected = [f"MODEL_MAP.md:{n}: generated definition `{name}` {no_funs}" for n, name in ((4, "ext.map"), (5, "c.gone"), (6, "Demo.f_spec"), (7, "c.sub"))]
        expected.append("`ext.reserve`: entry of form (c) of the module `DemoGen.FunsExternal` that no row of MODEL_MAP.md marks (c)")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_entry_that_is_no_constant_of_an_external_module_is_one_line(self) -> None:
        rows = parsed(row(entries="ext.reserve (c), c.f (a), ext.gone (c), Demo.f_spec (a), ext.Err (a), ext.deep (a)"))
        got = self.lines(rows, *DECLS, *FORMC, decl("ext.deep", "DemoGen.FunsExternal.Sub"))
        no_external = "is no constant of the module `DemoGen.FunsExternal` or `DemoGen.TypesExternal`"
        expected = [f"MODEL_MAP.md:3: external entry `{name}` {no_external}" for name in ("c.f", "ext.gone", "Demo.f_spec", "ext.deep")]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_entry_whose_mark_is_not_the_form_of_its_value_is_one_line(self) -> None:
        rows = parsed(row(entries="ext.reserve (a), ext.map (c), ext.Err (c)"), row("Demo.b", entries="ext.reserve (c), ext.map (a), ext.Err (a)"))
        got = self.lines(rows, *DECLS, *FORMC)
        expected = [
            f"MODEL_MAP.md:3: external entry `ext.reserve` is marked (a), and its value is an {ARBITRARY}",
            f"MODEL_MAP.md:3: external entry `ext.map` is marked (c), and its value is no {ARBITRARY}",
            f"MODEL_MAP.md:3: external entry `ext.Err` is marked (c), and its value is no {ARBITRARY}",
        ]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_theorem_that_is_no_theorem_of_a_library_module_is_one_line(self) -> None:
        rows = parsed(row(entries="ext.reserve (c)", hypotheses="a: Demo.h_model, b: Demo.HReserve, c: Demo.gone, d, e: ext.reserve._proof_1, f: DemoX.t, g: Demo.f_spec"))
        got = self.lines(rows, *DECLS, *FORMC, decl("DemoX.t", "DemoX", True), decl("DemoX.u", "DemoLint", True))
        expected = [
            f"MODEL_MAP.md:3: model theorem `{model}` of the hypothesis `{name}` is no theorem of a `Demo` / `Demo.*` module"
            for name, model in (("b", "Demo.HReserve"), ("c", "Demo.gone"), ("e", "ext.reserve._proof_1"), ("f", "DemoX.t"))
        ]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_constant_resolves_by_its_name_without_a_private_prefix_and_without_guillemets(self) -> None:
        rows = parsed(row(generated="c.«odd f»", entries="ext.hidden (c), «ext».«a b» (a)", hypotheses="h: Demo.«m n», g: Demo.priv"))
        got = self.lines(
            rows,
            decl("c.«odd f»", "DemoGen.Funs"),
            decl("_private.DemoGen.FunsExternal.0.ext.hidden", "DemoGen.FunsExternal"),
            decl("ext.«a b»", "DemoGen.TypesExternal"),
            decl("Demo.«m n»", "Demo", True),
            decl("_private.Demo.0.Demo.priv", "Demo", True),
            "FORMC\t_private.DemoGen.FunsExternal.0.ext.hidden",
        )
        self.assertEqual(got, [], f"expected [], observed {got!r}")

    def test_two_constants_of_form_c_with_one_type_are_one_line_per_pair(self) -> None:
        rows = parsed(row(entries="ext.reserve (c), ext.b (c), ext.a (c)"))
        got = self.lines(
            rows,
            *DECLS,
            decl("ext.a", "DemoGen.FunsExternal"),
            decl("_private.DemoGen.FunsExternal.0.ext.b", "DemoGen.FunsExternal"),
            *FORMC,
            "FORMC\text.a",
            "FORMC\t_private.DemoGen.FunsExternal.0.ext.b",
            "SAME\text.reserve\text.a",
            "SAME\text.reserve\t_private.DemoGen.FunsExternal.0.ext.b",
            "SAME\text.a\text.reserve",
        )
        expected = ["`ext.a` and `ext.reserve`: two entries of form (c) with one type", "`ext.b` and `ext.reserve`: two entries of form (c) with one type"]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_constant_of_form_c_that_no_row_marks_c_is_one_line_and_none_with_no_table(self) -> None:
        probe_rows = (*DECLS, decl("ext.z", "DemoGen.FunsExternal"), decl("ext.y", "DemoGen.FunsExternal"), *FORMC, "FORMC\text.z", "FORMC\text.y")
        not_marked = "entry of form (c) of the module `DemoGen.FunsExternal` that no row of MODEL_MAP.md marks (c)"
        cases = (
            (parsed(row(entries="ext.reserve (c)"), row("Demo.b", entries="ext.y (c)")), [f"`ext.z`: {not_marked}"]),
            (parsed(row()), [f"`ext.reserve`: {not_marked}", f"`ext.y`: {not_marked}", f"`ext.z`: {not_marked}"]),
            ([], [f"`ext.reserve`: {not_marked}", f"`ext.y`: {not_marked}", f"`ext.z`: {not_marked}"]),
            (None, []),
        )
        for rows, expected in cases:
            with self.subTest(rows=rows):
                got = self.lines(rows, *probe_rows)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lines_of_a_row_are_its_definition_then_its_entries_then_its_model_theorems_and_then_the_form_c_lines(self) -> None:
        rows = parsed(row(generated="c.gone", entries="ext.gone (a), ext.map (c)", hypotheses="h: Demo.gone"), row("Demo.b", generated="c.lost"))
        got = self.lines(rows, *DECLS, *FORMC, "SAME\text.reserve\text.map")
        expected = [
            "MODEL_MAP.md:3: generated definition `c.gone` is no constant of the module `DemoGen.Funs`",
            "MODEL_MAP.md:3: external entry `ext.gone` is no constant of the module `DemoGen.FunsExternal` or `DemoGen.TypesExternal`",
            f"MODEL_MAP.md:3: external entry `ext.map` is marked (c), and its value is no {ARBITRARY}",
            "MODEL_MAP.md:3: model theorem `Demo.gone` of the hypothesis `h` is no theorem of a `Demo` / `Demo.*` module",
            "MODEL_MAP.md:4: generated definition `c.lost` is no constant of the module `DemoGen.Funs`",
            "`ext.map` and `ext.reserve`: two entries of form (c) with one type",
            "`ext.reserve`: entry of form (c) of the module `DemoGen.FunsExternal` that no row of MODEL_MAP.md marks (c)",
        ]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_scanned_theorem_with_no_theorem_decl_row_of_a_library_module_is_one_line_sorted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean_dir = Path(tmp) / "lean"
            lean_dir.mkdir()
            lean = "namespace Demo\n" + "".join(f"theorem {name} : True := trivial\n" for name in ("z", "kept", "«a b»", "p", "d", "g", "o", "z")) + "end Demo\n"
            (lean_dir / "Demo.lean").write_text(lean, encoding="utf-8")
            decls, failures = cm.model_decls(lean_dir, LIB)
        self.assertEqual(failures, [], f"scan failures: {failures!r}")
        result = cm.parse_output(
            output(
                decl("Demo.kept", "Demo.Sub", True),
                decl("Demo.«a b»", "Demo", True),
                decl("_private.Demo.0.Demo.p", "Demo", True),
                decl("Demo.d", "Demo"),
                decl("Demo.g", "DemoGen.Funs", True),
                decl("Demo.o", "DemoX", True),
            )
        )
        got = cm.scanned_failures(decls, result, LIB)
        no_constant = "scanned as a theorem of the library `Demo` by check_model but is no theorem constant of a `Demo` / `Demo.*` module"
        expected = [f"`Demo.{name}`: {no_constant}" for name in ("d", "g", "o", "z")]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_probe_with_no_other_module_is_the_probe_text_with_the_library_name(self) -> None:
        got = cm.probe_source("Demo")
        self.assertEqual(got, PROBE_TEXT, f"expected {PROBE_TEXT!r}, observed {got!r}")
        self.assertEqual(cm.probe_source("Demo", []), PROBE_TEXT, "an empty list: expected the same text")
        self.assertEqual(cm.PROBE.replace("@L@", "Demo"), PROBE_TEXT, "expected `PROBE` to be that text with `@L@`")

    def test_probe_with_other_modules_reads_their_constants_as_those_of_the_funs_external_module(self) -> None:
        got = cm.probe_source("Demo", ["DemoGen.ModelSelfTest", "DemoGen.Other"])
        more = " || m == `DemoGen.ModelSelfTest || m == `DemoGen.Other"
        external = "    let external := m == `DemoGen.FunsExternal || m == `DemoGen.TypesExternal\n"
        formc = "        if m == `DemoGen.FunsExternal then\n"
        counts = (PROBE_TEXT.count(external), PROBE_TEXT.count(formc))
        self.assertEqual(counts, (1, 1), f"expected each of the two lines one time in the probe, observed {counts}")
        expected = PROBE_TEXT.replace(external, external[:-1] + more + "\n").replace(formc, formc[: -len(" then\n")] + more + " then\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_probe_prints_a_decl_row_per_constant_of_the_three_generated_modules_and_of_the_library_modules(self) -> None:
        expected = (
            "    let external := m == `@L@Gen.FunsExternal || m == `@L@Gen.TypesExternal\n"
            "    if external || m == `@L@Gen.Funs || (`@L@).isPrefixOf m then\n"
            "      for n in env.header.moduleData[i]!.constNames do\n"
            "        let some ci := env.find? n\n"
            "          | do\n"
            '            IO.println s!"SKIP\\t{n}\\t{m}"\n'
            "            continue\n"
            "        decls := decls + 1\n"
            '        IO.println s!"DECL\\t{n}\\t{m}\\t{ci matches .thmInfo _}"\n'
        )
        self.assertEqual(cm.PROBE.count(expected), 1, f"expected the text {expected!r} one time in {cm.PROBE!r}")
        head = "import Lean.Elab.Command\nimport Lean.Meta.Basic\nimport @L@Gen\nimport @L@\n\n"
        self.assertEqual(cm.PROBE[: len(head)], head, f"expected the head {head!r}, observed {cm.PROBE[: len(head)]!r}")
        tail = '  IO.println s!"DONE\\t{decls}\\t{formc.size}"\n'
        self.assertEqual(cm.PROBE[-len(tail) :], tail, f"expected the end {tail!r}, observed {cm.PROBE[-len(tail) :]!r}")

    def test_probe_prints_a_formc_row_for_a_value_that_applies_classical_arbitrary_under_lambdas_and_metadata(self) -> None:
        expected = (
            "        if m == `@L@Gen.FunsExternal then\n"
            "          if let some v := ci.value? then\n"
            "            let mut e := v\n"
            "            while e.isLambda || e.isMData do\n"
            "              e := if e.isMData then e.mdataExpr! else e.bindingBody!\n"
            "            if e.getAppFn.isConstOf `Classical.arbitrary then\n"
            "              formc := formc.push ci\n"
            '              IO.println s!"FORMC\\t{n}"\n'
        )
        self.assertEqual(cm.PROBE.count(expected), 1, f"expected the text {expected!r} one time in {cm.PROBE!r}")

    def test_probe_prints_a_same_row_for_two_types_that_are_equal_at_the_transparency_all_with_new_universes(self) -> None:
        expected = (
            "  for i in [:formc.size] do\n"
            "    for j in [i + 1:formc.size] do\n"
            "      let a := formc[i]!\n"
            "      let b := formc[j]!\n"
            "      let same ← liftTermElabM <| withTransparency .all do\n"
            "        let ta := a.type.instantiateLevelParams a.levelParams (← mkFreshLevelMVars a.levelParams.length)\n"
            "        let tb := b.type.instantiateLevelParams b.levelParams (← mkFreshLevelMVars b.levelParams.length)\n"
            "        isDefEq ta tb\n"
            "      if same then\n"
            '        IO.println s!"SAME\\t{a.name}\\t{b.name}"\n'
        )
        self.assertEqual(cm.PROBE.count(expected), 1, f"expected the text {expected!r} one time in {cm.PROBE!r}")


FIXTURE_TABLE = HEAD + (
    "| DemoModel.double_spec | src/lib.rs::double | lean_bridge_fixture.double | none | none | none |\n"
    "| DemoModel.one_spec | src/lib.rs::one | lean_bridge_fixture.one | none | none | Demo.one_pos |\n"
    "| DemoModel.reserve_then_spec | src/lib.rs::reserve_then | lean_bridge_fixture.reserve_then "
    "| alloc.vec.Vec.try_reserve_exact (c), core.option.Option.map (a) | hreserve: DemoModel.hreserve_model | none |\n"
)
TYPE_CONSTANTS = ("noConfusionType", "mk.sizeOf_spec", "rec", "recOn", "noConfusion", "_sizeOf_1", "ctorIdx", "_sizeOf_inst", "", "mk._flat_ctor", "casesOn", "mk")
FIXTURE_OUTPUT = output(
    *(decl(f"alloc.collections.TryReserveError.{name}".rstrip("."), "DemoModelGen.TypesExternal", name == "mk.sizeOf_spec") for name in TYPE_CONSTANTS),
    decl("alloc.vec.Vec.try_reserve_exact._proof_1", "DemoModelGen.FunsExternal", True),
    decl("core.option.Option.map.match_1", "DemoModelGen.FunsExternal"),
    decl("alloc.vec.Vec.try_reserve_exact", "DemoModelGen.FunsExternal"),
    "FORMC\talloc.vec.Vec.try_reserve_exact",
    decl("core.option.Option.map", "DemoModelGen.FunsExternal"),
    decl("lean_bridge_fixture.double", "DemoModelGen.Funs"),
    decl("lean_bridge_fixture.reserve_then", "DemoModelGen.Funs"),
    decl("lean_bridge_fixture.one", "DemoModelGen.Funs"),
    decl("DemoModel.double_spec", "DemoModel", True),
    decl("DemoModel.HReserve", "DemoModel"),
    decl("DemoModel.hreserve_model", "DemoModel", True),
    decl("DemoModel.reserve_then_spec", "DemoModel", True),
    decl("DemoModel.add_self", "DemoModel", True),
    decl("DemoModel.one_spec", "DemoModel", True),
)


class RecordedOutput(unittest.TestCase):
    """`FIXTURE_OUTPUT` holds the rows that the probe printed for the Lake project `DemoModel` of the plugin
    (Lean `v4.37.1`), and `FIXTURE_TABLE` the table of its MODEL_MAP.md."""

    def test_recorded_rows_of_the_model_fixture_give_no_line_for_its_table(self) -> None:
        rows, failures = cm.table_rows(FIXTURE_TABLE)
        result = cm.parse_output(FIXTURE_OUTPUT)
        got = (failures, len(rows), result.done, cm.probe_failures(rows, result, "DemoModel", "DemoModelGen"))
        self.assertEqual(got, ([], 3, ("25", "1"), []), f"observed {got!r}")

    def test_recorded_rows_fail_the_table_with_one_mark_changed(self) -> None:
        entry = "alloc.vec.Vec.try_reserve_exact"
        not_marked = f"`{entry}`: entry of form (c) of the module `DemoModelGen.FunsExternal` that no row of MODEL_MAP.md marks (c)"
        for old, new, lines in (
            (f"{entry} (c)", f"{entry} (a)", [f"MODEL_MAP.md:5: external entry `{entry}` is marked (a), and its value is an {ARBITRARY}", not_marked]),
            ("core.option.Option.map (a)", "core.option.Option.map (c)", [f"MODEL_MAP.md:5: external entry `core.option.Option.map` is marked (c), and its value is no {ARBITRARY}"]),
            (f"{entry} (c), ", "", [not_marked]),
        ):
            with self.subTest(new=new):
                rows, failures = cm.table_rows(FIXTURE_TABLE.replace(old, new))
                got = (failures, cm.probe_failures(rows, cm.parse_output(FIXTURE_OUTPUT), "DemoModel", "DemoModelGen"))
                self.assertEqual(got, ([], lines), f"expected {([], lines)!r}, observed {got!r}")


class Check(unittest.TestCase):
    def test_model_root_with_no_fault_gives_no_line_and_counts_theorems_rows_and_form_c_constants(self) -> None:
        lake = FakeLake()
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            got = checked(root, lake)
            folder = lake.folder == root / "lean"
        expected = ([], (3, 1, 1), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertIs(folder, True, f"lake ran in {lake.folder}")
        self.assertEqual(lake.probes, [cm.PROBE.replace("@L@", LIB)], f"observed the probes {lake.probes!r}")
        marks = (lake.probes[0].count("@L@"), lake.probes[0].count("import DemoGen\nimport Demo\n"))
        self.assertEqual(marks, (0, 1), f"expected (0, 1), observed {marks}")

    def test_root_with_no_model_map_is_one_line_and_no_other_file_is_read_and_no_lake_runs(self) -> None:
        for kind in ("absent", "folder", "dangling symlink"):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = model_root(Path(tmp), text=None)
                (root / "generated.sha256").unlink()
                if kind == "folder":
                    (root / "MODEL_MAP.md").mkdir()
                elif kind == "dangling symlink":
                    os.symlink(root / "nothing.md", root / "MODEL_MAP.md")
                got = checked(root)
                expected = (["model/MODEL_MAP.md: missing"], (0, 0, 0), [])
                self.assertEqual(got, expected, f"{kind}: expected {expected!r}, observed {got!r}")

    def test_model_map_that_cannot_be_examined_is_one_line_and_no_lake_runs(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on MODEL_MAP.md."""
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            (root / "generated.sha256").unlink()
            with denied(root / "MODEL_MAP.md"):
                got = checked(root)
        expected = (["model/MODEL_MAP.md: cannot be read (PermissionError)"], (0, 0, 0), [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lakefile_that_does_not_fit_is_the_one_line_of_library_names(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            (root / "generated.sha256").unlink()
            (root / "lean" / "lakefile.lean").write_text("lean_lib «DemoTest»\n", encoding="utf-8")
            got = checked(root)
        expected = (["model/lean/lakefile.lean: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"], (0, 0, 0), [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_model_root_with_no_one_library_line_of_the_generated_library_is_a_line_after_the_others_and_no_lake_runs(self) -> None:
        for gen_lines in (0, 2):
            with self.subTest(gen_lines=gen_lines), tempfile.TemporaryDirectory() as tmp:
                root = model_root(Path(tmp), text=table(row("Demo.gone")), gen_lines=gen_lines)
                got = checked(root)
                expected = (
                    [
                        "MODEL_MAP.md:3: `Demo.gone` is no `theorem` or `lemma` of the library `Demo`",
                        "model/lean/Demo.lean:3: `Demo.f_spec` has no MODEL_MAP row, is no model theorem of a row and has no `-- MODEL_MAP: none (...)` opt-out",
                        "model/lean/Demo.lean:5: `Demo.h_model` has no MODEL_MAP row, is no model theorem of a row and has no `-- MODEL_MAP: none (...)` opt-out",
                        f"model/lean/lakefile.lean: {gen_lines} lean_lib line(s) with the name `DemoGen`, expected exactly 1",
                    ],
                    (3, 1, 0),
                    [],
                )
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_stale_build_is_one_line_and_no_probe_runs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            got = checked(root, FakeLake(stale=3))
        expected = (["lean build is stale or missing; run `env -C lean lake build DemoGen Demo DemoLint`:\nstale"], (3, 1, 0), [BUILD_CHECK])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lake_that_cannot_run_and_probe_that_does_not_exit_0_are_one_line(self) -> None:
        timeout = subprocess.TimeoutExpired(["lake"], 900)
        cases = (
            (FakeLake(error=OSError("no lake")), "could not run `lake` in model/lean: no lake", [BUILD_CHECK]),
            (FakeLake(error=timeout), f"could not run `lake` in model/lean: {timeout}", [BUILD_CHECK]),
            (FakeLake(stdout="DECL\tc.f\tDemoGen.Funs\tfalse\nboom\n", code=1), "lean exited 1:\nDECL\tc.f\tDemoGen.Funs\tfalse\nboom\nerr", [BUILD_CHECK, ["env", "lean"]]),
        )
        for lake, line, calls in cases:
            with self.subTest(line=line), tempfile.TemporaryDirectory() as tmp:
                root = model_root(Path(tmp))
                got = checked(root, lake)
                self.assertEqual(got, ([line], (3, 1, 0), calls), f"expected {([line], (3, 1, 0), calls)!r}, observed {got!r}")

    def test_file_of_the_manifest_with_another_hash_is_a_line_of_the_manifest_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            (root.parent / "src" / "lib.rs").write_text("pub fn f() { }\n", encoding="utf-8")
            got = checked(root)
        expected = (["../src/lib.rs: differs from generated.sha256"], (3, 1, 1), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lines_are_those_of_the_manifest_then_the_table_then_the_scan_then_the_rows_then_the_probe(self) -> None:
        text = table("| broken |", row(rust="src/other.rs::g", hypotheses="h: Demo.gone"), row("Demo.absent", rust="x", generated="c d"))
        lean = LEAN + "theorem : True := trivial\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), text=text, lean=lean)
            (root / "generated.sha256").write_text("", encoding="utf-8")
            got = checked(root)
        no_row = "has no MODEL_MAP row, is no model theorem of a row and has no `-- MODEL_MAP: none (...)` opt-out"
        expected = [
            "../src/lib.rs: no line in generated.sha256",
            "../src/types.rs: no line in generated.sha256",
            "lean/DemoGen/Funs.lean: no line in generated.sha256",
            "lean/DemoGen/Types.lean: no line in generated.sha256",
            "MODEL_MAP.md:3: table line is not a row of 6 cells",
            f"MODEL_MAP.md:5: the cell `Rust item` is `x`, expected {FORMS['Rust item']}",
            "MODEL_MAP.md:5: the cell `generated definition` is `c d`, expected a Lean name",
            "model/lean/Demo.lean:11: `theorem` starts a command and no Lean name follows it",
            f"model/lean/Demo.lean:5: `Demo.h_model` {no_row}",
            "MODEL_MAP.md:4: no `Source:` line of a generated file names the Rust file `src/other.rs`",
            "MODEL_MAP.md:4: model theorem `Demo.gone` of the hypothesis `h` is no theorem of a `Demo` / `Demo.*` module",
            "`ext.reserve`: entry of form (c) of the module `DemoGen.FunsExternal` that no row of MODEL_MAP.md marks (c)",
        ]
        self.assertEqual(got[0], expected, f"expected {expected!r}, observed {got[0]!r}")
        self.assertEqual(got[1:], ((3, 2, 1), [BUILD_CHECK, ["env", "lean"]]), f"observed {got[1:]!r}")

    def test_model_map_that_is_not_utf8_is_one_line_and_the_table_has_no_row(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), text=TABLE.encode("utf-8") + b"\xff")
            got = checked(root)
        expected = (["model/MODEL_MAP.md: is not UTF-8"], (3, 0, 1), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_generated_file_that_is_missing_leaves_the_rust_file_line_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            (root / "lean" / GEN / "Funs.lean").unlink()
            got = checked(root)
        self.assertEqual(got[0], ["lean/DemoGen/Funs.lean: missing"], f"observed {got[0]!r}")

    def test_row_whose_rust_file_the_generated_files_do_not_name_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), text=TABLE.replace("src/lib.rs::f", "src/kernel.rs::Kernel::from_fn"))
            got = checked(root)
        expected = ["MODEL_MAP.md:5: no `Source:` line of a generated file names the Rust file `src/kernel.rs`"]
        self.assertEqual(got[0], expected, f"expected {expected!r}, observed {got[0]!r}")

    def test_theorem_with_no_row_and_no_opt_out_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), lean=LEAN.replace("-- MODEL_MAP: none (a step of `f_spec`)\n", "-- WITNESS: none (a step)\n"))
            got = checked(root)
        expected = ["model/lean/Demo.lean:8: `Demo.step` has no MODEL_MAP row, is no model theorem of a row and has no `-- MODEL_MAP: none (...)` opt-out"]
        self.assertEqual(got[0], expected, f"expected {expected!r}, observed {got[0]!r}")

    def test_theorem_of_the_scan_with_no_theorem_decl_row_is_one_line_with_a_table_of_no_row(self) -> None:
        lean = (
            "namespace Demo\n\n"
            "-- MODEL_MAP: none (a)\ntheorem f_spec : True := trivial\n\n"
            "-- MODEL_MAP: none (b)\ntheorem h_model : True := trivial\n\n"
            "end Demo\n"
        )
        no_constant = "scanned as a theorem of the library `Demo` by check_model but is no theorem constant of a `Demo` / `Demo.*` module"
        for stdout, lines, formc in (
            ("DONE\t0\t0\n", [f"`Demo.f_spec`: {no_constant}", f"`Demo.h_model`: {no_constant}"], 0),
            (output(decl("Demo.f_spec", "Demo", True), decl("Demo.h_model", "Demo")), [f"`Demo.h_model`: {no_constant}"], 0),
            (output(decl("Demo.f_spec", "Demo", True), decl("Demo.h_model", "Demo.Sub", True)), [], 0),
        ):
            with self.subTest(stdout=stdout), tempfile.TemporaryDirectory() as tmp:
                root = model_root(Path(tmp), text="# MODEL_MAP\n\n" + HEAD, lean=lean)
                got = checked(root, FakeLake(stdout=stdout))
                expected = (lines, (2, 0, formc), [BUILD_CHECK, ["env", "lean"]])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_row_below_a_blank_line_after_the_table_is_one_line_and_is_not_read(self) -> None:
        lean = LEAN.replace("theorem f_spec", "-- MODEL_MAP: none (kept)\ntheorem f_spec").replace(
            "theorem h_model", "-- MODEL_MAP: none (kept)\ntheorem h_model"
        )
        text = "# MODEL_MAP\n\n" + HEAD + "\n" + ROW.replace("c.f", "c.gone").replace("ext.map (a)", "ext.nothing (a)")
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), text=text, lean=lean)
            got = checked(root, FakeLake(stdout=output(*DECLS)))
        expected = (["MODEL_MAP.md:6: line starts with `|` below the table, which ends before line 5"], (3, 0, 0), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_rust_file_behind_a_symlinked_folder_of_the_crate_is_a_line_of_the_manifest_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp))
            os.rename(root.parent / "src", Path(tmp).resolve() / "outside-src")
            os.symlink(Path(tmp).resolve() / "outside-src", root.parent / "src")
            got = checked(root)
        lines = [f"../src/{name}.rs: is behind the symlink `../src`" for name in ("lib", "types")]
        expected = (lines, (3, 1, 1), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_source_line_of_another_form_is_a_line_of_the_manifest_check_with_a_table_of_no_row(self) -> None:
        lean = LEAN.replace("theorem f_spec", "-- MODEL_MAP: none (kept)\ntheorem f_spec").replace(
            "theorem h_model", "-- MODEL_MAP: none (kept)\ntheorem h_model"
        )
        form = "the line holds `Source: '` and no text of the form `'<path>', lines <n>:<n>-<n>:<n>`"
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), text="# MODEL_MAP\n\n" + HEAD, lean=lean)
            for name in ("Funs.lean", "Types.lean"):
                path = root / "lean" / GEN / name
                path.write_text(path.read_text(encoding="utf-8").replace(", lines ", ", line "), encoding="utf-8")
            hashes = {f"lean/{GEN}/{name}": cm.model_files.sha256_hex((root / "lean" / GEN / name).read_bytes()) for name in ("Funs.lean", "Types.lean")}
            (root / "generated.sha256").write_text(cm.model_files.manifest_text(hashes), encoding="utf-8")
            got = checked(root, FakeLake(stdout=output(*DECLS)))
        lines = [f"lean/DemoGen/Funs.lean:2: {form}", f"lean/DemoGen/Types.lean:2: {form}"]
        expected = (lines, (3, 0, 0), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_run_probe_writes_the_probe_of_the_modules_it_is_given(self) -> None:
        for modules in ((), ("DemoGen.ModelSelfTest",)):
            lake = FakeLake()
            with self.subTest(modules=modules), tempfile.TemporaryDirectory() as tmp, mock.patch.object(cm.pa, "run_lake", lake):
                result, failures = cm.run_probe(Path(tmp), LIB, GEN, "DemoLint", *([modules] if modules else []))
                got = (failures, None if result is None else result.done, lake.calls, lake.probes)
                expected = ([], ("9", "1"), [BUILD_CHECK, ["env", "lean"]], [cm.probe_source(LIB, modules)])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertNotEqual(cm.probe_source(LIB, ("DemoGen.ModelSelfTest",)), PROBE_TEXT, "expected another probe text with a module")

    def test_second_constant_of_form_c_with_the_type_of_the_first_is_the_one_type_line(self) -> None:
        rows = (*DECLS, decl("ext.second", "DemoGen.FunsExternal"), *FORMC, "FORMC\text.second", "SAME\text.reserve\text.second")
        with tempfile.TemporaryDirectory() as tmp:
            root = model_root(Path(tmp), text=TABLE.replace("ext.map (a)", "ext.map (a), ext.second (c)"))
            got = checked(root, FakeLake(output(*rows)))
        expected = (["`ext.reserve` and `ext.second`: two entries of form (c) with one type"], (3, 1, 2), [BUILD_CHECK, ["env", "lean"]])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `cm.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = cm.main(argv)
    return code, out.getvalue(), err.getvalue()


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        with mock.patch.object(cm, "check", side_effect=AssertionError("check ran")):
            got = main_output(["check_model.py", "root", "more"])
        expected = (2, "", "Usage: check_model.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(cm.__file__).resolve())
            for script in scripts:
                check = mock.Mock(return_value=([], (5, 3, 1)))
                with self.subTest(script=script), mock.patch.object(cm, "__file__", script), mock.patch.object(cm, "check", check):
                    got = (main_output(["check_model.py"]), check.call_args_list)
                    expected = ((0, "check_model: ok (5 theorem(s), 3 row(s), 1 form (c) constant(s))\n", ""), [mock.call(root)])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_with_no_model_map_exits_1_with_the_missing_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(cm.__file__).resolve())
            with mock.patch.object(cm, "__file__", scripts[0]), mock.patch.object(cm.pa, "run_lake", side_effect=AssertionError("lake ran")):
                got = main_output(["check_model.py"])
        expected = (1, f"{root / 'MODEL_MAP.md'}: missing\ncheck_model: 1 failure(s)\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved_and_each_failure_is_printed_before_the_count_line(self) -> None:
        check = mock.Mock(return_value=(["x", "y"], (0, 0, 0)))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cm, "check", check):
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = (main_output(["check_model.py", str(link)]), check.call_args_list)
        expected = ((1, "x\ny\ncheck_model: 2 failure(s)\n", ""), [mock.call(real)])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with mock.patch.object(cm, "check", return_value=(["unused ∀ binder"], (0, 0, 0))), contextlib.redirect_stdout(out):
            code = cm.main(["check_model.py", "root"])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"unused \\u2200 binder\ncheck_model: 1 failure(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
