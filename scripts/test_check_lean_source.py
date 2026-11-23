#!/usr/bin/env python3
"""Unit tests for check_lean_source (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lean_source as cls  # noqa: E402


class Scan(unittest.TestCase):
    def test_sorry_term_hits(self) -> None:
        self.assertEqual(cls.scan("theorem t : False := sorry\n"), [(1, "sorry")])

    def test_sorry_tactic_hits(self) -> None:
        self.assertEqual(cls.scan("theorem t : False := by\n  sorry\n"), [(2, "sorry")])

    def test_admit_tactic_hits(self) -> None:
        self.assertEqual(cls.scan("theorem t : False := by\n  admit\n"), [(2, "admit")])

    def test_admit_in_comment_ignored(self) -> None:
        self.assertEqual(cls.scan("-- never admit defeat\ntheorem t : True := trivial\n"), [])

    def test_axiom_declaration_hits(self) -> None:
        src = "axiom a : False\n  private axiom b : False\n@[simp] axiom c : False\n"
        self.assertEqual(cls.scan(src), [(1, "axiom declaration"), (2, "axiom declaration"), (3, "axiom declaration")])

    def test_axiom_after_open_or_set_option_in_hits(self) -> None:
        src = "open Nat in axiom bad : False\nset_option autoImplicit true in\naxiom bad2 : False\n"
        self.assertEqual(cls.scan(src), [(1, "axiom declaration"), (3, "axiom declaration")])

    def test_meta_axiom_declaration_hits(self) -> None:
        src = "meta axiom a : Nat\npublic meta axiom b : Nat\n@[simp] private meta axiom c : Nat\n"
        expected = [(1, "axiom declaration"), (2, "axiom declaration"), (3, "axiom declaration")]
        self.assertEqual(cls.scan(src), expected, f"expected {expected}, observed {cls.scan(src)}")

    def test_line_comment_ignored(self) -> None:
        self.assertEqual(cls.scan("-- no sorry here; axiom-free\ntheorem t : True := trivial -- sorry\n"), [])

    def test_docstring_ignored(self) -> None:
        self.assertEqual(cls.scan("/-- Proved with zero sorry.\naxiom-free. -/\ntheorem t : True := trivial\n"), [])

    def test_nested_block_comment_ignored(self) -> None:
        src = "/- outer /- inner sorry -/ still comment sorry -/\ntheorem t : False := sorry\n"
        self.assertEqual(cls.scan(src), [(2, "sorry")])

    def test_string_literal_ignored(self) -> None:
        self.assertEqual(cls.scan('def s : String := "sorry -- \\" /- not a comment"\n'), [])

    def test_code_after_string_with_dashes_scanned(self) -> None:
        self.assertEqual(cls.scan('def s : String := "--"\ntheorem t : False := sorry\n'), [(2, "sorry")])

    def test_identifier_containing_sorry_ignored(self) -> None:
        self.assertEqual(cls.scan("theorem sorryFree : True := trivial\ntheorem t : True := Foo.sorry'\n"), [])

    def test_axiom_word_inside_name_ignored(self) -> None:
        self.assertEqual(cls.scan("theorem axiom_free : True := trivial\n"), [])

    def test_char_literal_quote_does_not_open_string(self) -> None:
        self.assertEqual(cls.scan("def q : Char := '\"'\ntheorem t : False := sorry\n"), [(2, "sorry")])

    def test_char_literal_escape_does_not_open_string(self) -> None:
        self.assertEqual(cls.scan("def q : Char := '\\''\ntheorem t : False := sorry\n"), [(2, "sorry")])

    def test_primed_name_is_not_char_literal(self) -> None:
        self.assertEqual(cls.scan("theorem a' : True := trivial\ntheorem b' : False := sorry\n"), [(2, "sorry")])

    def test_raw_string_ignored_and_closes(self) -> None:
        src = 'def s := r"sorry \\"\ntheorem t : False := sorry\ndef u := r#"has " sorry"#\n'
        self.assertEqual(cls.scan(src), [(2, "sorry")])

    def test_identifier_ending_in_r_is_not_raw_string(self) -> None:
        self.assertEqual(cls.scan('def s := for"x"\ntheorem t : False := sorry\n'), [(2, "sorry")])

    def test_interpolation_hole_is_code(self) -> None:
        self.assertEqual(cls.scan('def msg : String := s!"{(sorry : Nat)}"\n'), [(1, "sorry")])

    def test_interpolation_text_and_nested_string_ignored(self) -> None:
        src = 'def m : String := s!"sorry {f "sorry {x}" (g {a := 1})} sorry"\ntheorem t : False := sorry\n'
        self.assertEqual(cls.scan(src), [(2, "sorry")])

    def test_plain_string_brace_is_text(self) -> None:
        self.assertEqual(cls.scan('def s : String := "{ sorry"\ntheorem t : True := trivial\n'), [])

    def test_bang_before_a_plain_string_is_not_interpolation(self) -> None:
        for src in (
            'def b : Bool := !"a{b".isEmpty\ntheorem t : False := sorry\n',
            'def b : Bool := (!"a{b".isEmpty)\ntheorem t : False := sorry\n',
            'def b : Bool := true && !"{".isEmpty\ntheorem t : False := sorry\n',
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [(2, "sorry")], f"{src!r}: expected [(2, 'sorry')], observed {got}")

    def test_identifier_ending_in_bang_opens_an_interpolated_string(self) -> None:
        for prefix in ("s!", "m!", "f!", "throwError m!", "my_macro!"):
            with self.subTest(prefix=prefix):
                got = cls.scan(f'def x := {prefix}"sorry {{(sorry : Nat)}} sorry"\n')
                self.assertEqual(got, [(1, "sorry")], f"{prefix!r}: expected [(1, 'sorry')], observed {got}")

    def test_source_ending_inside_a_construct_raises(self) -> None:
        for src, line, what in (
            ("theorem t : True := trivial\n/- open\nmore\n", 2, "a block comment"),
            ("/- outer /- inner -/ still open\n", 1, "a block comment"),
            ('def s : String := "abc\n', 1, "a string literal"),
            ('\ndef s : String := s!"a{b\n', 2, "a `{…}` hole of an interpolated string"),
            ('\n\ndef s : String := s!"a{f "b\n', 3, "a string literal"),
            ('def s : String := r#"abc"\n', 1, "a raw string literal"),
        ):
            with self.subTest(src=src):
                with self.assertRaises(cls.Unterminated) as caught:
                    cls.scan(src)
                got = (caught.exception.line, caught.exception.what)
                self.assertEqual(got, (line, what), f"{src!r}: expected {(line, what)}, observed {got}")

    def test_unclosed_raw_string_inside_a_hole_is_reported_at_its_own_line(self) -> None:
        for src, line in (('def s := s!"a{\nr#"abc\n', 2), ('def s := s!"a{f "b"\n\nr"abc\n', 3)):
            with self.subTest(src=src):
                with self.assertRaises(cls.Unterminated) as caught:
                    cls.scan(src)
                got = (caught.exception.line, caught.exception.what)
                expected = (line, "a raw string literal")
                self.assertEqual(got, expected, f"{src!r}: expected {expected}, observed {got}")

    def test_closed_constructs_do_not_raise(self) -> None:
        src = '/- a /- b -/ c -/\ndef s := s!"a{f "b" {1}}c" ++ r#"d"# ++ "e"\n-- "open\n'
        self.assertEqual(cls.scan(src), [], f"observed {cls.scan(src)}")

    def test_name_literal_and_guillemet_ignored(self) -> None:
        self.assertEqual(cls.scan("def b (n : Lean.Name) : Bool := n == `sorry || n == `admit\ndef «sorry» := 1\n"), [])

    def test_native_decide_hits(self) -> None:
        self.assertEqual(cls.scan("example : 1 < 2 := by native_decide\n"), [(1, "native_decide")])

    def test_decide_native_hits(self) -> None:
        self.assertEqual(cls.scan("example : 1 < 2 := by decide +native\n"), [(1, "native")])

    def test_decide_native_after_other_option_hits(self) -> None:
        self.assertEqual(cls.scan("example : 1 < 2 := by decide +kernel +native\n"), [(1, "native")])

    def test_decide_native_config_hits(self) -> None:
        src = "example : 1 < 2 := by decide (config := { native := true })\n"
        self.assertEqual(cls.scan(src), [(1, "native")])

    def test_native_in_dotted_name_ignored(self) -> None:
        self.assertEqual(cls.scan("set_option linter.style.native false\ndef nativeX := 1\n"), [])

    def test_native_decide_in_comment_ignored(self) -> None:
        self.assertEqual(cls.scan("-- no native_decide, no decide +native\nexample : True := trivial\n"), [])

    def test_line_numbers_survive_block_comments(self) -> None:
        self.assertEqual(cls.scan("/-\n\n\n-/\nexample : False := sorry\n"), [(5, "sorry")])


class Check(unittest.TestCase):
    def test_skips_lake_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / ".lake" / "packages").mkdir(parents=True)
            (root / "lean" / ".lake" / "packages" / "X.lean").write_text("example : False := sorry\n", encoding="utf-8")
            (root / "lean" / "Tendrel.lean").write_text("-- root\n", encoding="utf-8")
            self.assertEqual(cls.check(root), [])

    def test_lake_dir_is_not_walked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "lean"
            (lean / ".lake" / "packages" / "x").mkdir(parents=True)
            (lean / ".lake" / "packages" / "x" / "Y.lean").write_text("", encoding="utf-8")
            (lean / "Tendrel.lean").write_text("", encoding="utf-8")
            self.assertEqual(cls.lean_sources(lean), [lean / "Tendrel.lean"])

    def test_reports_path_and_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Tendrel").mkdir(parents=True)
            (root / "lean" / "Tendrel" / "A.lean").write_text("\ntheorem t : False := sorry\n", encoding="utf-8")
            self.assertEqual(cls.check(root), ["lean/Tendrel/A.lean:2: sorry"])

    def test_file_ending_inside_a_comment_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Tendrel").mkdir(parents=True)
            (root / "lean" / "Tendrel" / "A.lean").write_text("\n/- open\nsorry\n", encoding="utf-8")
            (root / "lean" / "Tendrel" / "B.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            failures = cls.check(root)
        expected = ["lean/Tendrel/A.lean:2: ends inside a block comment", "lean/Tendrel/B.lean:1: sorry"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_hits_before_an_unclosed_construct_are_reported_with_it(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Tendrel").mkdir(parents=True)
            src = "theorem t : False := sorry\n/- open\nsorry\n"
            (root / "lean" / "Tendrel" / "A.lean").write_text(src, encoding="utf-8")
            hole = 'theorem t : False := sorry\ndef s := s!"a{\nsorry\n'
            (root / "lean" / "Tendrel" / "B.lean").write_text(hole, encoding="utf-8")
            failures = cls.check(root)
        expected = [
            "lean/Tendrel/A.lean:1: sorry",
            "lean/Tendrel/A.lean:2: ends inside a block comment",
            "lean/Tendrel/B.lean:1: sorry",
            "lean/Tendrel/B.lean:2: ends inside a `{…}` hole of an interpolated string",
            "lean/Tendrel/B.lean:3: sorry",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_lean_directory_with_no_source_fails(self) -> None:
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out):
            root = Path(tmp)
            (root / "lean" / ".lake" / "packages").mkdir(parents=True)
            (root / "lean" / ".lake" / "packages" / "X.lean").write_text("", encoding="utf-8")
            (root / "lean" / "notes.txt").write_text("", encoding="utf-8")
            failures = cls.check(root)
            code = cls.main(["check_lean_source.py", str(root)])
            expected = [f"{root / 'lean'}: no `.lean` file outside `.lake`"]
        self.assertEqual((failures, code), (expected, 1), f"expected {(expected, 1)}, observed {(failures, code)}")
        self.assertNotIn("ok (0 file(s))", out.getvalue(), f"main printed {out.getvalue()!r}")

    def test_missing_lean_directory_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            failures = cls.check(root)
            expected = [f"{root / 'lean'}: not a directory"]
            with contextlib.redirect_stdout(io.StringIO()):
                code = cls.main(["check_lean_source.py", str(root)])
        self.assertEqual((failures, code), (expected, 1), f"expected {(expected, 1)}, observed {(failures, code)}")

    def test_main_prints_the_file_count(self) -> None:
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out):
            root = Path(tmp)
            (root / "lean" / "Tendrel").mkdir(parents=True)
            (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
            (root / "lean" / "Tendrel" / "A.lean").write_text("", encoding="utf-8")
            code = cls.main(["check_lean_source.py", str(root)])
        expected = "check_lean_source: ok (2 file(s))\n"
        self.assertEqual((code, out.getvalue()), (0, expected), f"expected {expected!r}, observed {out.getvalue()!r}")

    def test_test_library_scanned_for_terms_not_declarations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "TendrelTest").mkdir(parents=True)
            src = "theorem b : True := trivial\nexample : 1 < 2 := by native_decide\n"
            (root / "lean" / "TendrelTest" / "B.lean").write_text(src, encoding="utf-8")
            self.assertEqual(cls.check(root), ["lean/TendrelTest/B.lean:2: native_decide"])


if __name__ == "__main__":
    unittest.main()
