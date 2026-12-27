#!/usr/bin/env python3
"""Unit tests for check_lean_source (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lean_source as cls  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_lean, linked_script, tree_bytes, write_lakefile  # noqa: E402

REPO = Path(__file__).resolve().parent.parent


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

    def test_axiom_keyword_that_does_not_start_its_line_hits(self) -> None:
        one, two = [(1, "axiom declaration")], [(2, "axiom declaration")]
        for src, expected in (
            ("def x : Nat := 1 axiom a : False\n", one),
            ("@[simp,\n  reducible] axiom b : False\n", two),
            ("omit [Inhabited Nat] in axiom c : False\n", one),
            ("namespace N axiom d : False\n", one),
            ("axiom e : False axiom f : False\n", one + one),
            ("theorem t : True := trivial\naxiom\n  g : False\n", two),
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, expected, f"{src!r}: expected {expected}, observed {got}")

    def test_axiom_text_that_is_not_the_keyword_is_ignored(self) -> None:
        for src in (
            "def n : Lean.Name := `axiom\n",
            "def «axiom» := 1\n",
            "def a := Foo.axiom\n",
            "def axiom' := 1\n",
            "#print axioms t\n",
            "def my_axiom := 1\n",
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [], f"{src!r}: expected [], observed {got}")

    def test_sorry_ax_hits(self) -> None:
        for src in ("def y : False := sorryAx _\n", "def y : False := (sorryAx False)\n", "def y : False := @sorryAx False true\n"):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [(1, "sorryAx")], f"{src!r}: expected [(1, 'sorryAx')], observed {got}")

    def test_sorry_ax_text_that_is_not_the_word_is_ignored(self) -> None:
        for src in ("def a := Foo.sorryAx\n", "def sorryAxiom := 1\n", "def n : Lean.Name := `sorryAx\n", "def sorryAx' := 1\n"):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [], f"{src!r}: expected [], observed {got}")

    def test_sorry_ax_written_with_root_or_guillemets_hits(self) -> None:
        for src in (
            "def y : False := _root_.sorryAx _\n",
            "def y : False := «sorryAx» _\n",
            "def y : False := _root_.«sorryAx» _\n",
            "def y : False := @_root_.sorryAx False true\n",
            "def y : False := (_root_.sorryAx.{0} False)\n",
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [(1, "sorryAx")], f"{src!r}: expected [(1, 'sorryAx')], observed {got}")

    def test_sorry_ax_of_another_namespace_is_ignored_in_each_spelling(self) -> None:
        for src in (
            "def a := Foo.«sorryAx»\n",
            "def a := Foo._root_.sorryAx\n",
            "def a := x_root_.sorryAx\n",
            "def «sorryAxiom» := 1\n",
            "def a := _root_.sorryAxiom\n",
            "def a := _root_.Foo.sorryAx\n",
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [], f"{src!r}: expected [], observed {got}")

    def test_sorry_family_hits_of_a_line_keep_the_order_of_the_line(self) -> None:
        got = cls.scan("def y := (_root_.sorryAx _, sorry, «sorryAx» _, sorryAx _)\n")
        expected = [(1, "sorryAx"), (1, "sorry"), (1, "sorryAx"), (1, "sorryAx")]
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_axiom_word_that_starts_no_command_is_ignored(self) -> None:
        for src in (
            'macro "mk" n:ident : command => `(axiom $n : False)\n',
            'macro "mk" : command => `(@[simp] axiom a : (1 = 1) → [x] = {y})\n',
            "def u := (axiom y)\n",
            "def u := [axiom y]\n",
            "def u := {axiom y}\n",
            "def u := ⟨axiom y⟩\n",
            "def f := fun axiom h => h\n",
            "def «my axiom a» := 1\n",
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, [], f"{src!r}: expected [], observed {got}")

    def test_axiom_after_a_closed_bracket_or_a_lone_closing_bracket_hits(self) -> None:
        two = [(2, "axiom declaration")]
        for src in (
            'macro "mk" n:ident : command => `(axiom $n : False)\naxiom b : False\n',
            "def u := (f (g x)) [y] {z} ⟨w⟩\naxiom b : False\n",
            "def u := 1 )\naxiom b : False\n",
            "def «(» := 1\naxiom b : False\n",
            "variable (n : Nat) in\naxiom b : False\n",
        ):
            with self.subTest(src=src):
                got = cls.scan(src)
                self.assertEqual(got, two, f"{src!r}: expected {two}, observed {got}")

    def test_name_is_the_identifier_set_of_lean(self) -> None:
        name = re.compile(cls.NAME)
        first = (
            "aZ_αωκμΑΟΡΤΩϊϻἀ῾℀⅏"
            "\U0001d49c\U0001d59fÀÿÖØöøĀſ"
        )
        not_first = (
            "λΠΣ×÷0₀ₐᵢⱼ'!?Жᵒ∑ \U0001d7d9"
            "ΐΪϼỿ῿⃿⅐\U0001d49b\U0001d5a0¿ƀ"
        )
        rest = "09'!?₀₉ₐₜᵢᵪⱼ"
        not_rest = "λΠΣ×÷Жᵒ∑ \U0001d7d9-ⁿ₊₝ᵡᵫⱻⱽ"
        for ch in first:
            with self.subTest(first=ch):
                got = name.fullmatch(ch) is not None
                self.assertTrue(got, f"U+{ord(ch):04X} as a name: expected a match, observed none")
        for ch in not_first:
            with self.subTest(not_first=ch):
                got = name.fullmatch(ch)
                self.assertIsNone(got, f"U+{ord(ch):04X} as a name: expected no match, observed {got}")
        for ch in rest + first:
            with self.subTest(rest=ch):
                got = name.fullmatch("a" + ch) is not None
                self.assertTrue(got, f"U+{ord(ch):04X} after `a`: expected a match, observed none")
        for ch in not_rest:
            with self.subTest(not_rest=ch):
                got = name.fullmatch("a" + ch)
                self.assertIsNone(got, f"U+{ord(ch):04X} after `a`: expected no match, observed {got}")
        for text in ("A.b", "«a b».c", "A.«1».c'", "_root_.A"):
            with self.subTest(text=text):
                self.assertIsNotNone(name.fullmatch(text), f"{text!r}: expected a match, observed none")
        for text in ("A..b", "A.", ".A", "A.1", "«a\nb»", ""):
            with self.subTest(text=text):
                got = name.fullmatch(text)
                self.assertIsNone(got, f"{text!r}: expected no match, observed {got}")

    def test_line_number_counts_newline_characters_only(self) -> None:
        src = "def a := 1\x0c\ndef b := 2 \ndef c := 3\x85\ndef d := 4\r\nexample : False := sorry\n"
        got = cls.scan(src)
        self.assertEqual(got, [(5, "sorry")], f"expected [(5, 'sorry')], observed {got}")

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
        for literal in ("'\\''", "'\\\"'", "'\\x22'", "'\\u0022'", "'\\n'"):
            with self.subTest(literal=literal):
                src = f"def q : Char := {literal}\ntheorem t : False := sorry\n"
                got = cls.scan(src)
                self.assertEqual(got, [(2, "sorry")], f"{src!r}: expected [(2, 'sorry')], observed {got}")
                blanked = cls.blank_code(literal)
                expected = (" " * len(literal), None)
                self.assertEqual(blanked, expected, f"{literal!r}: expected {expected!r}, observed {blanked!r}")

    def test_primed_name_is_not_char_literal(self) -> None:
        self.assertEqual(cls.scan("theorem a' : True := trivial\ntheorem b' : False := sorry\n"), [(2, "sorry")])
        for name in ("f'", "f_'", "f''"):
            with self.subTest(name=name):
                src = f"def c := {name} '\"'\ntheorem t : False := sorry\n"
                got = cls.scan(src)
                self.assertEqual(got, [(2, "sorry")], f"{src!r}: expected [(2, 'sorry')], observed {got}")

    def test_raw_string_ignored_and_closes(self) -> None:
        src = 'def s := r"sorry \\"\ntheorem t : False := sorry\ndef u := r#"has " sorry"#\n'
        self.assertEqual(cls.scan(src), [(2, "sorry")])

    def test_identifier_ending_in_r_is_not_raw_string(self) -> None:
        self.assertEqual(cls.scan('def s := for"x"\ntheorem t : False := sorry\n'), [(2, "sorry")])
        for name in ("bar", "b_r", "b'r", "p.r"):
            with self.subTest(name=name):
                src = f'def s := {name}"a\\""\ntheorem t : False := sorry\n'
                got = cls.scan(src)
                self.assertEqual(got, [(2, "sorry")], f"{src!r}: expected [(2, 'sorry')], observed {got}")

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


class KindWords(unittest.TestCase):
    def assert_scan(self, src: str, expected: list[tuple[int, str]]) -> None:
        got = cls.scan(src)
        self.assertEqual(got, expected, f"{src!r}: expected {expected}, observed {got}")

    def test_each_word_that_starts_a_declaration_is_a_hit_with_the_word_as_the_kind(self) -> None:
        for src, kind in (
            ("opaque o : Nat\n", "opaque"),
            ("unsafe def u : Nat := 0\n", "unsafe"),
            ("partial def p (n : Nat) : Nat := p (n + 1)\n", "partial"),
            ("private unsafe def u : Nat := 0\n", "unsafe"),
            ("@[inline] protected partial def p (n : Nat) : Nat := p (n + 1)\n", "partial"),
            ("public opaque o : Nat\n", "opaque"),
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [(1, kind)])

    def test_attribute_name_inside_an_attribute_is_a_hit(self) -> None:
        for src, kind in (
            ('@[extern "c"]\ndef e (a b : Nat) : Nat := a + b\n', "extern"),
            ("@[implemented_by f]\ndef s (n : Nat) : Nat := n\n", "implemented_by"),
            ('@[inline, extern "lean_nat_add"] def e (a b : Nat) : Nat := a + b\n', "extern"),
            ("@[simp,implemented_by f] def s (n : Nat) : Nat := n\n", "implemented_by"),
            ("attribute [implemented_by f] s\n", "implemented_by"),
            ('attribute [local extern "c"] e\n', "extern"),
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [(1, kind)])

    def test_unsafe_term_inside_a_bracket_is_a_hit(self) -> None:
        for src in (
            "def a : Nat := (unsafe (f x))\n",
            "def a : Nat := g (unsafe f x) 1\n",
            "def a : List Nat := [unsafe f x]\n",
            "def a : IO Unit := do\n  let v ← pure (unsafe f x)\n",
        ):
            with self.subTest(src=src):
                line = src.count("\n", 0, src.index("unsafe")) + 1
                self.assert_scan(src, [(line, "unsafe")])

    def test_word_inside_a_bracket_that_stays_open_is_a_hit(self) -> None:
        self.assert_scan("def a : Nat := (1\npartial def p (n : Nat) : Nat := p (n + 1)\n", [(2, "partial")])

    def test_attribute_name_as_the_name_of_a_definition_a_field_or_a_variable_is_a_hit(self) -> None:
        for src, kind in (
            ("def extern : Nat := 1\n", "extern"),
            ("def implemented_by : Nat := 3\n", "implemented_by"),
            ("structure S where\n  extern : Nat\n", "extern"),
            ("def f (implemented_by : Nat) : Nat := 0\n", "implemented_by"),
        ):
            with self.subTest(src=src):
                line = src.count("\n", 0, src.index(kind)) + 1
                self.assert_scan(src, [(line, kind)])

    def test_implemented_by_in_guillemets_is_a_hit_in_each_position(self) -> None:
        for src in (
            "@[«implemented_by» f]\ndef s (n : Nat) : Nat := n\n",
            "@[simp,«implemented_by» f] def s (n : Nat) : Nat := n\n",
            "attribute [«implemented_by» f] s\n",
            "attribute [local «implemented_by» f] s\n",
            "def «implemented_by» : Nat := 3\n",
            "def f («implemented_by» : Nat) : Nat := 0\n",
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [(1, "implemented_by")])
        self.assert_scan("@[«implemented_by» f, extern \"c\", implemented_by f] def s := sorry\n", [
            (1, "implemented_by"), (1, "extern"), (1, "implemented_by"), (1, "sorry"),
        ])

    def test_guillemet_form_with_a_character_directly_before_or_after_it_is_a_hit(self) -> None:
        for src, kind in (
            ("@[«implemented_by»f]\ndef s (n : Nat) : Nat := n\n", "implemented_by"),
            ("attribute [«implemented_by»f] g\n", "implemented_by"),
            ("attribute [local«implemented_by» f] g\n", "implemented_by"),
            ("def f'«implemented_by»' := 1\n", "implemented_by"),
            ("def y : False := by exact«sorryAx» _\n", "sorryAx"),
            ("def y : False := by exact«sorryAx»x\n", "sorryAx"),
            ("def y : False := f'«sorryAx»' _\n", "sorryAx"),
            ("def y : False := f «sorryAx»«x»\n", "sorryAx"),
            ("def y : False := f «sorryAx»» _\n", "sorryAx"),
            ("def y : False := _root_.«sorryAx»x\n", "sorryAx"),
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [(1, kind)])

    def test_guillemet_form_with_a_digit_or_an_underscore_directly_before_or_after_it_is_a_hit(self) -> None:
        for word in ("implemented_by", "sorryAx"):
            for char in ("0", "_"):
                for src in (f"def a := f{char}«{word}» x\n", f"def a := f «{word}»{char} x\n", f"def a := {char}«{word}»{char}\n"):
                    with self.subTest(src=src):
                        self.assert_scan(src, [(1, word)])

    def test_guillemet_form_after_a_dot_a_backtick_or_a_guillemet_is_no_hit(self) -> None:
        for word in ("sorryAx", "implemented_by"):
            for before in ("Foo.", "`", "``", "«", "x_root_.", "Foo._root_."):
                src = f"def a := {before}«{word}»x\n"
                with self.subTest(src=src):
                    self.assert_scan(src, [])

    def test_bare_word_with_a_character_directly_before_or_after_it_is_no_hit(self) -> None:
        for word in ("sorryAx", "implemented_by"):
            for text in (f"x{word}", f"{word}x", f"'{word}", f"{word}'", f"{word}»"):
                src = f"def a := {text}\n"
                with self.subTest(src=src):
                    self.assert_scan(src, [])

    def test_other_name_with_implemented_by_in_guillemets_is_no_hit(self) -> None:
        for src in (
            "def a := Attr.«implemented_by»\n",
            "def a := _root_.«implemented_by»\n",
            "def n : Lean.Name := `«implemented_by»\n",
            "def «implemented_by_x» := 1\n",
            "def «not implemented_by» := 1\n",
            "-- «implemented_by»\ndef a := 1\n",
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [])

    def test_longer_identifier_that_starts_or_ends_with_a_word_is_no_hit(self) -> None:
        for src in (
            "def f (n : Nat) : Nat := n\npartial_fixpoint\n",
            "def a : Nat := unsafeCast b\n",
            "def a : Nat := unsafe' b\n",
            "def opaqueness := 1\n",
            "def my_opaque := 1\n",
            "def isPartial := 1\n",
            "def partial' := 1\n",
            "def externC := 1\n",
            "def isExtern := 1\n",
            "def implemented_by_x := 1\n",
            "def not_implemented_by := 1\n",
            "def a := Lean.Compiler.implemented_by\n",
            "def a := x.partial\n",
            "def a := Attr.extern\n",
            "def n : Lean.Name := `opaque\n",
            "def n : Lean.Name := `unsafe\n",
            "def «partial» := 1\n",
            "def «extern» := 1\n",
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [])

    def test_word_in_a_comment_a_docstring_or_a_string_literal_is_no_hit(self) -> None:
        for src in (
            "-- an opaque, unsafe or partial declaration, implemented_by or extern\ndef a := 1\n",
            "/-- Not partial, not unsafe, not opaque. -/\ndef a := 1\n",
            "/- extern /- implemented_by -/ partial -/\ndef a := 1\n",
            'def s : String := "opaque unsafe partial implemented_by extern"\n',
        ):
            with self.subTest(src=src):
                self.assert_scan(src, [])

    def test_hits_of_a_line_keep_the_order_of_the_line(self) -> None:
        src = '@[extern "c", implemented_by f] private unsafe def u : Nat := sorry\npartial opaque x\n'
        expected = [(1, "extern"), (1, "implemented_by"), (1, "unsafe"), (1, "sorry"), (2, "partial"), (2, "opaque")]
        self.assert_scan(src, expected)


class Check(unittest.TestCase):
    def test_skips_lake_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / ".lake" / "packages").mkdir(parents=True)
            (root / "lean" / ".lake" / "packages" / "X.lean").write_text("example : False := sorry\n", encoding="utf-8")
            (root / "lean" / "Demo.lean").write_text("-- root\n", encoding="utf-8")
            write_lakefile(root)
            self.assertEqual(cls.check(root), [])

    def test_lake_dir_is_not_walked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "lean"
            (lean / ".lake" / "packages" / "x").mkdir(parents=True)
            (lean / ".lake" / "packages" / "x" / "Y.lean").write_text("", encoding="utf-8")
            (lean / "Demo.lean").write_text("", encoding="utf-8")
            self.assertEqual(cls.lean_sources(lean), ([lean / "Demo.lean"], []))

    def test_symlink_to_a_folder_fails_and_is_not_followed(self) -> None:
        followed = "is a symlink to a folder, which the walk of lean/ does not follow"
        for link, root_file, expected in (
            ("lean/Demo", True, [f"lean/Demo: {followed}"]),
            ("lean/Demo/Sub/linked", True, [f"lean/Demo/Sub/linked: {followed}"]),
            ("lean/.lake", True, []),
            ("lean/Demo/.lake", True, []),
            ("lean/Demo", False, [f"lean/Demo: {followed}"]),
        ):
            with self.subTest(link=link, root_file=root_file), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
                root = Path(tmp)
                write_lakefile(root)
                if root_file:
                    (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
                else:
                    (root / "lean" / "lakefile.lean").unlink()
                (Path(other) / "A.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
                (root / link).parent.mkdir(parents=True, exist_ok=True)
                os.symlink(other, root / link, target_is_directory=True)
                failures = cls.check(root)
                code, out, _ = main_output(["check_lean_source.py", str(root)])
                tail = [f"check_lean_source: {len(expected)} failure(s)"] if expected else ["check_lean_source: ok (2 file(s))"]
                got = (failures, code, out.splitlines())
                wanted = (expected, 1 if expected else 0, [*expected, *tail])
                self.assertEqual(got, wanted, f"symlink {link}: expected {wanted}, observed {got}")

    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_nothing_behind_it_is_read(self) -> None:
        line = "lean: is a symlink to a folder, which the walk of lean/ does not follow"
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            linked_lean(root, Path(other))
            walked = cls.lean_sources(root / "lean")
            with (
                mock.patch.object(cls, "read_source", side_effect=AssertionError("a source was read")),
                mock.patch.object(cls.lakefile_names, "read", side_effect=AssertionError("the lakefile was read")),
                mock.patch.object(cls.os, "walk", side_effect=AssertionError("a folder was listed")),
            ):
                failures = cls.check(root)
                got = main_output(["check_lean_source.py", str(root)])
            expected_walk = ([], [(root / "lean", line.partition(": ")[2])])
        self.assertEqual(walked, expected_walk, f"lean_sources: expected {expected_walk}, observed {walked}")
        expected = (1, f"{line}\ncheck_lean_source: 1 failure(s)\n", "")
        self.assertEqual((failures, got), ([line], expected), f"expected {([line], expected)!r}, observed {(failures, got)!r}")

    def test_walk_failure_comes_before_the_line_of_a_lakefile_that_does_not_fit(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / "Demo.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            os.symlink(other, root / "lean" / "Sub", target_is_directory=True)
            failures = cls.check(root)
            expected = [
                "lean/Sub: is a symlink to a folder, which the walk of lean/ does not follow",
                f"{root / 'lean' / 'lakefile.lean'}: missing",
            ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_folder_that_cannot_be_listed_fails(self) -> None:
        """`os.scandir` is patched to raise `PermissionError` on the one folder `lean/Demo/Locked`."""
        real = os.scandir
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo" / "Locked").mkdir(parents=True)
            (root / "lean" / "Demo" / "Locked" / "A.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            (root / "lean" / "Demo" / "B.lean").write_text("theorem u : False := sorry\n", encoding="utf-8")
            denied = str(root / "lean" / "Demo" / "Locked")

            def scandir(path: object = ".") -> object:
                if str(path) == denied:
                    raise PermissionError(13, "Permission denied", denied)
                return real(path)

            with mock.patch.object(cls.os, "scandir", scandir):
                failures = cls.check(root)
        expected = ["lean/Demo/Locked: cannot be read (PermissionError)", "lean/Demo/B.lean:1: sorry"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_lean_or_a_folder_below_it_that_cannot_be_examined_is_one_line_and_is_not_entered(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on `lean`; then `os.lstat` on `lean`; then `os.lstat`
        on the one folder `lean/Demo/Locked`. `ROOT` stands for the path of the root in the expected lines."""
        unexamined = "cannot be read (PermissionError)"
        for where, link, lines in (
            ("lean", False, [f"ROOT/lean: {unexamined}"]),
            ("lean", True, [f"lean: {unexamined}"]),
            ("lean/Demo/Locked", True, [f"lean/Demo/Locked: {unexamined}", "lean/Demo/B.lean:1: sorry"]),
        ):
            with self.subTest(where=where, link=link), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo" / "Locked").mkdir(parents=True)
                (root / "lean" / "Demo" / "Locked" / "A.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
                (root / "lean" / "Demo" / "B.lean").write_text("theorem u : False := sorry\n", encoding="utf-8")
                with denied(root / where, link=link):
                    failures = cls.check(root)
                    code, out, err = main_output(["check_lean_source.py", str(root)])
                got = ([f.replace(str(root), "ROOT") for f in failures], code, out.replace(str(root), "ROOT"), err)
                tail = f"check_lean_source: {len(lines)} failure(s)"
                expected = (lines, 1, "".join(f"{line}\n" for line in [*lines, tail]), "")
                self.assertEqual(got, expected, f"{where}: expected {expected!r}, observed {got!r}")

    def test_symlink_below_lean_in_a_loop_is_one_line_and_a_dangling_one_and_one_named_lake_are_none(self) -> None:
        """Each row makes its symlinks, path → target, with no patch, and gives the lines of the run. The tree
        holds `lean/Demo.lean`, the lakefile and `lean/Sorry.txt`, which holds a `sorry`."""
        unexamined = "cannot be read (OSError)"
        for links, lines in (
            ({"lean/Loop": "Loop"}, [f"lean/Loop: {unexamined}"]),
            ({"lean/Demo/Sub/Loop": "Loop"}, [f"lean/Demo/Sub/Loop: {unexamined}"]),
            ({"lean/Demo/Loop.lean": "Loop.lean"}, [f"lean/Demo/Loop.lean: {unexamined}"]),
            ({"lean/A": "B", "lean/B": "A"}, [f"lean/A: {unexamined}", f"lean/B: {unexamined}"]),
            ({"lean/Gone": "missing"}, []),
            ({"lean/.lake": ".lake"}, []),
            ({"lean/Demo/.lake": ".lake"}, []),
            ({"lean/Demo/Linked.lean": "../Sorry.txt"}, ["lean/Demo/Linked.lean:1: sorry"]),
        ):
            with self.subTest(links=links), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
                (root / "lean" / "Sorry.txt").write_text("theorem t : False := sorry\n", encoding="utf-8")
                for link, target in links.items():
                    (root / link).parent.mkdir(parents=True, exist_ok=True)
                    os.symlink(target, root / link)
                found, unwalked = cls.lean_sources(root / "lean")
                failures = cls.check(root)
                code, out, err = main_output(["check_lean_source.py", str(root)])
                tail = f"check_lean_source: {len(lines)} failure(s)" if lines else "check_lean_source: ok (2 file(s))"
                expected = (lines, 1 if lines else 0, "".join(f"{line}\n" for line in [*lines, tail]), "")
                got = (failures, code, out, err)
                self.assertEqual(got, expected, f"{links}: expected {expected!r}, observed {got!r}")
                walked = (
                    sorted(p.relative_to(root).as_posix() for p in found),
                    [f"{p.relative_to(root).as_posix()}: {reason}" for p, reason in unwalked],
                )
                linked = [link for link in links if link.endswith("Linked.lean")]
                wanted = (sorted(["lean/Demo.lean", "lean/lakefile.lean", *linked]), [x for x in lines if x.endswith(unexamined)])
                self.assertEqual(walked, wanted, f"{links}: lean_sources: expected {wanted!r}, observed {walked!r}")

    def test_lakefile_that_is_a_symlink_in_a_loop_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            lakefile = root / "lean" / "lakefile.lean"
            lakefile.unlink()
            os.symlink("lakefile.lean", lakefile)
            failures = cls.check(root)
            got = main_output(["check_lean_source.py", str(root)])
        line = "lean/lakefile.lean: cannot be read (OSError)"
        expected = ([line], (1, f"{line}\ncheck_lean_source: 1 failure(s)\n", ""))
        self.assertEqual((failures, got), expected, f"expected {expected!r}, observed {(failures, got)!r}")

    def test_second_lakefile_below_lean_that_cannot_be_examined_keeps_the_line_of_library_names(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on `lean/Demo/lakefile.lean`. The tree holds no
        `lean/lakefile.lean`. `ROOT` stands for the path of the root in the expected lines."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "lean" / "Demo").mkdir(parents=True)
            (root / "lean" / "Demo.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            (root / "lean" / "Demo" / "lakefile.lean").write_text("", encoding="utf-8")
            with denied(root / "lean" / "Demo" / "lakefile.lean", link=True):
                failures = cls.check(root)
                code, out, err = main_output(["check_lean_source.py", str(root)])
        lines = ["lean/Demo/lakefile.lean: cannot be read (PermissionError)", "ROOT/lean/lakefile.lean: missing"]
        got = ([f.replace(str(root), "ROOT") for f in failures], code, out.replace(str(root), "ROOT"), err)
        expected = (lines, 1, "".join(f"{line}\n" for line in [*lines, "check_lean_source: 2 failure(s)"]), "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_name_below_lean_that_cannot_be_examined_is_one_line_and_is_not_read(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on `lean/Demo/Sub`, a symlink to a file; then
        `os.lstat` on the file `lean/Demo/B.lean`, which holds a `sorry`."""
        unexamined = "cannot be read (PermissionError)"
        for where, link in (("lean/Demo/Sub", False), ("lean/Demo/B.lean", True)):
            with self.subTest(where=where), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo").mkdir()
                (root / "lean" / "Demo" / "B.lean").write_text("theorem u : False := sorry\n", encoding="utf-8")
                (root / "lean" / "Demo" / "C.lean").write_text("theorem v : False := sorry\n", encoding="utf-8")
                os.symlink("C.lean", root / "lean" / "Demo" / "Sub")
                with denied(root / where, link=link):
                    failures = cls.check(root)
                lines = [f"{where}: {unexamined}", *(["lean/Demo/B.lean:1: sorry"] if not link else []), "lean/Demo/C.lean:1: sorry"]
                self.assertEqual(failures, lines, f"{where}: expected {lines!r}, observed {failures!r}")

    def test_file_that_is_not_utf8_or_cannot_be_read_is_one_line_and_the_other_files_are_read(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo").mkdir()
            (root / "lean" / "Demo" / "A.lean").write_bytes(b"theorem t : False := sorry\n\xff")
            os.symlink("missing.lean", root / "lean" / "Demo" / "B.lean")
            (root / "lean" / "Demo" / "C.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            got = main_output(["check_lean_source.py", str(root)])
        lines = ["lean/Demo/A.lean: is not UTF-8", "lean/Demo/B.lean: cannot be read (FileNotFoundError)", "lean/Demo/C.lean:1: sorry"]
        expected = (1, "".join(f"{line}\n" for line in [*lines, "check_lean_source: 3 failure(s)"]), "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_reports_path_and_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Demo").mkdir(parents=True)
            (root / "lean" / "Demo" / "A.lean").write_text("\ntheorem t : False := sorry\n", encoding="utf-8")
            write_lakefile(root)
            self.assertEqual(cls.check(root), ["lean/Demo/A.lean:2: sorry"])

    def test_kind_word_in_a_comment_a_docstring_or_a_string_literal_of_a_file_is_no_failure(self) -> None:
        text = (
            "-- an opaque, unsafe or partial declaration, implemented_by or extern\n"
            "/-- Not partial, not unsafe, not opaque, not implemented_by, not extern. -/\n"
            'def s : String := "opaque unsafe partial implemented_by extern"\n'
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Demo").mkdir(parents=True)
            (root / "lean" / "Demo" / "A.lean").write_text(text, encoding="utf-8")
            (root / "lean" / "Demo" / "B.lean").write_text(text + "opaque x : Nat\n", encoding="utf-8")
            write_lakefile(root)
            failures = cls.check(root)
        expected = ["lean/Demo/B.lean:4: opaque"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_file_ending_inside_a_comment_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Demo").mkdir(parents=True)
            (root / "lean" / "Demo" / "A.lean").write_text("\n/- open\nsorry\n", encoding="utf-8")
            (root / "lean" / "Demo" / "B.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            write_lakefile(root)
            failures = cls.check(root)
        expected = ["lean/Demo/A.lean:2: ends inside a block comment", "lean/Demo/B.lean:1: sorry"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_hits_before_an_unclosed_construct_are_reported_with_it(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "Demo").mkdir(parents=True)
            src = "theorem t : False := sorry\n/- open\nsorry\n"
            (root / "lean" / "Demo" / "A.lean").write_text(src, encoding="utf-8")
            hole = 'theorem t : False := sorry\ndef s := s!"a{\nsorry\n'
            (root / "lean" / "Demo" / "B.lean").write_text(hole, encoding="utf-8")
            write_lakefile(root)
            failures = cls.check(root)
        expected = [
            "lean/Demo/A.lean:1: sorry",
            "lean/Demo/A.lean:2: ends inside a block comment",
            "lean/Demo/B.lean:1: sorry",
            "lean/Demo/B.lean:2: ends inside a `{…}` hole of an interpolated string",
            "lean/Demo/B.lean:3: sorry",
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
            (root / "lean" / "Demo").mkdir(parents=True)
            (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
            (root / "lean" / "Demo" / "A.lean").write_text("", encoding="utf-8")
            write_lakefile(root)
            code = cls.main(["check_lean_source.py", str(root)])
        expected = "check_lean_source: ok (3 file(s))\n"
        self.assertEqual((code, out.getvalue()), (0, expected), f"expected {expected!r}, observed {out.getvalue()!r}")

    def test_test_library_scanned_for_terms_not_declarations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean" / "DemoTest").mkdir(parents=True)
            src = "theorem b : True := trivial\nexample : 1 < 2 := by native_decide\n"
            (root / "lean" / "DemoTest" / "B.lean").write_text(src, encoding="utf-8")
            write_lakefile(root)
            self.assertEqual(cls.check(root), ["lean/DemoTest/B.lean:2: native_decide"])


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `cls.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = cls.main(argv)
    return code, out.getvalue(), err.getvalue()


SORRY_AX = "theorem t : True := trivial\ndef y : False := sorryAx _\n"


def scan_tree(files: dict[str, str], lib: str = "Demo") -> tuple[list[str], int, list[str]]:
    """The failures of `cls.check`, the exit code of `cls.main` and its stdout lines, for a new repo root that
    holds `lakefile_text(lib)` and each file of `files`, a map from a path under the root to its text."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        write_lakefile(root, lib)
        for name, text in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text, encoding="utf-8")
        failures = cls.check(root)
        code, out, _ = main_output(["check_lean_source.py", str(root)])
    return failures, code, out.splitlines()


class Plant(unittest.TestCase):
    def test_sorry_ax_in_the_plant_folder_of_the_test_library_is_no_hit(self) -> None:
        for name in ("lean/DemoTest/Plant/X.lean", "lean/DemoTest/Plant/Sub/Y.lean", "lean/DemoTest/Plant/Sub/Deep/Z.lean"):
            with self.subTest(name=name):
                got = scan_tree({name: SORRY_AX})
                expected = ([], 0, ["check_lean_source: ok (2 file(s))"])
                self.assertEqual(got, expected, f"{name}: expected {expected}, observed {got}")

    def test_sorry_ax_outside_that_folder_is_a_hit(self) -> None:
        for name in (
            "lean/Plant/X.lean",
            "lean/Demo/Plant/X.lean",
            "lean/DemoTest/Sub/Plant/X.lean",
            "lean/DemoTest/Plant.lean",
            "lean/DemoLint/Plant/X.lean",
            "lean/DemoTest/plant/X.lean",
            "lean/DemoTest/PlantX/X.lean",
            "lean/DemoTest/X.lean",
        ):
            with self.subTest(name=name):
                got = scan_tree({name: SORRY_AX})
                line = f"{name}:2: sorryAx"
                expected = ([line], 1, [line, "check_lean_source: 1 failure(s)"])
                self.assertEqual(got, expected, f"{name}: expected {expected}, observed {got}")

    def test_each_spelling_of_sorry_ax_is_no_hit_in_the_plant_folder_and_a_hit_outside_it(self) -> None:
        src = "def a : False := _root_.sorryAx _\ndef b : False := «sorryAx» _\ndef c : False := _root_.«sorryAx» _\n"
        got = scan_tree({"lean/DemoTest/Plant/X.lean": src})
        expected = ([], 0, ["check_lean_source: ok (2 file(s))"])
        self.assertEqual(got, expected, f"in the plant folder: expected {expected}, observed {got}")
        got = scan_tree({"lean/DemoTest/X.lean": src})
        lines = [f"lean/DemoTest/X.lean:{n}: sorryAx" for n in (1, 2, 3)]
        expected = (lines, 1, [*lines, "check_lean_source: 3 failure(s)"])
        self.assertEqual(got, expected, f"outside the plant folder: expected {expected}, observed {got}")

    def test_other_kinds_in_the_plant_folder_are_hits(self) -> None:
        name = "lean/DemoTest/Plant/X.lean"
        for src, hits in (
            ("theorem t : False := sorry\n", ["1: sorry"]),
            ("theorem t : False := by\n  admit\n", ["2: admit"]),
            ("example : 1 < 2 := by native_decide\n", ["1: native_decide"]),
            ("example : 1 < 2 := by decide +native\n", ["1: native"]),
            ("axiom a : False\n", ["1: axiom declaration"]),
            ("def y : False := sorryAx _\ntheorem t : False := sorry\ndef z : False := sorryAx _\n", ["2: sorry"]),
            ("def y : False := sorryAx _\n/- open\n", ["2: ends inside a block comment"]),
        ):
            with self.subTest(src=src):
                got = scan_tree({name: src})
                lines = [f"{name}:{hit}" for hit in hits]
                expected = (lines, 1, [*lines, f"check_lean_source: {len(lines)} failure(s)"])
                self.assertEqual(got, expected, f"{src!r}: expected {expected}, observed {got}")

    def test_plant_folder_follows_the_test_library_name_of_the_lakefile(self) -> None:
        files = {"lean/DemoTest/Plant/X.lean": SORRY_AX, "lean/OtherTest/Plant/X.lean": SORRY_AX}
        for lib, hit in (("Demo", "lean/OtherTest/Plant/X.lean"), ("Other", "lean/DemoTest/Plant/X.lean")):
            with self.subTest(lib=lib):
                got = scan_tree(files, lib)
                line = f"{hit}:2: sorryAx"
                expected = ([line], 1, [line, "check_lean_source: 1 failure(s)"])
                self.assertEqual(got, expected, f"library {lib}: expected {expected}, observed {got}")

    def test_each_of_the_five_kind_words_in_the_plant_folder_is_a_hit(self) -> None:
        for name in ("lean/DemoTest/Plant/X.lean", "lean/DemoTest/Plant/Sub/Y.lean"):
            with self.subTest(name=name):
                got = scan_tree({name: KIND_WORDS})
                lines = [f"{name}:{hit}" for hit in KIND_HITS]
                expected = (lines, 1, [*lines, "check_lean_source: 5 failure(s)"])
                self.assertEqual(got, expected, f"{name}: expected {expected}, observed {got}")


KIND_WORDS = (
    "opaque o : Nat\n"
    "unsafe def u : Nat := 0\n"
    "partial def p (n : Nat) : Nat := p (n + 1)\n"
    "@[implemented_by f] def s (n : Nat) : Nat := n\n"
    '@[extern "c"] def e (a b : Nat) : Nat := a + b\n'
)
KIND_HITS = ["1: opaque", "2: unsafe", "3: partial", "4: implemented_by", "5: extern"]


class LintFile(unittest.TestCase):
    def test_partial_in_the_linter_file_is_no_hit_and_the_four_other_words_are_hits(self) -> None:
        name = "lean/DemoLint.lean"
        got = scan_tree({name: "partial def p (n : Nat) : Nat := p (n + 1)\n"})
        expected = ([], 0, ["check_lean_source: ok (2 file(s))"])
        self.assertEqual(got, expected, f"`partial` alone: expected {expected}, observed {got}")
        got = scan_tree({name: KIND_WORDS})
        lines = [f"{name}:{hit}" for hit in KIND_HITS if hit != "3: partial"]
        expected = (lines, 1, [*lines, "check_lean_source: 4 failure(s)"])
        self.assertEqual(got, expected, f"the five words: expected {expected}, observed {got}")

    def test_partial_in_each_other_file_is_a_hit(self) -> None:
        for name in (
            "lean/DemoTest/Plant/X.lean",
            "lean/DemoTest/DemoLint.lean",
            "lean/Demo/DemoLint.lean",
            "lean/DemoLint/DemoLint.lean",
            "lean/DemoLint/X.lean",
            "lean/Demo.lean",
            "lean/DemoTest.lean",
            "lean/DemoLintX.lean",
            "lean/demoLint.lean",
            "lean/OtherLint.lean",
        ):
            with self.subTest(name=name):
                got = scan_tree({name: "\npartial def p (n : Nat) : Nat := p (n + 1)\n"})
                line = f"{name}:2: partial"
                expected = ([line], 1, [line, "check_lean_source: 1 failure(s)"])
                self.assertEqual(got, expected, f"{name}: expected {expected}, observed {got}")

    def test_other_kinds_in_the_linter_file_are_hits(self) -> None:
        name = "lean/DemoLint.lean"
        for src, hit in (
            ("theorem t : False := sorry\n", "2: sorry"),
            ("example : 1 < 2 := by native_decide\n", "2: native_decide"),
            ("axiom a : False\n", "2: axiom declaration"),
            ("def y : False := sorryAx _\n", "2: sorryAx"),
        ):
            with self.subTest(src=src):
                got = scan_tree({name: "partial def p (n : Nat) : Nat := p (n + 1)\n" + src})
                line = f"{name}:{hit}"
                expected = ([line], 1, [line, "check_lean_source: 1 failure(s)"])
                self.assertEqual(got, expected, f"{src!r}: expected {expected}, observed {got}")

    def test_linter_file_follows_the_library_name_of_the_lakefile(self) -> None:
        source = "partial def p (n : Nat) : Nat := p (n + 1)\n"
        files = {"lean/DemoLint.lean": source, "lean/OtherLint.lean": source}
        for lib, hit in (("Demo", "lean/OtherLint.lean"), ("Other", "lean/DemoLint.lean")):
            with self.subTest(lib=lib):
                got = scan_tree(files, lib)
                line = f"{hit}:1: partial"
                expected = ([line], 1, [line, "check_lean_source: 1 failure(s)"])
                self.assertEqual(got, expected, f"library {lib}: expected {expected}, observed {got}")


def unclosed(bracket: str) -> str:
    return f"ends inside a bracket `{bracket}` with no closing bracket"


class OpenBracket(unittest.TestCase):
    NAME = "lean/Demo/A.lean"

    def assert_lines(self, src: str, hits: list[str]) -> None:
        """Asserts that a repo whose one library file holds `src` gives the lines `hits`, each after the path
        of the file and `:`, and exit 1; or no line, the ok line of two files and exit 0 when `hits` is empty."""
        got = scan_tree({self.NAME: src})
        lines = [f"{self.NAME}:{hit}" for hit in hits]
        tail = f"check_lean_source: {len(lines)} failure(s)" if lines else "check_lean_source: ok (2 file(s))"
        expected = (lines, 1 if lines else 0, [*lines, tail])
        self.assertEqual(got, expected, f"{src!r}: expected {expected}, observed {got}")

    def test_file_that_ends_with_a_bracket_open_is_one_line_with_the_hits_before_and_after_it(self) -> None:
        src = "theorem t : False := sorry\ndef f : Nat := (1\n\naxiom bad : False\ndef g : Nat := sorry\n"
        self.assert_lines(src, ["1: sorry", f"2: {unclosed('(')}", "5: sorry"])

    def test_axiom_before_the_bracket_that_stays_open_is_a_hit(self) -> None:
        self.assert_lines("axiom a : False\n\ndef f : Nat := (1\n", ["1: axiom declaration", f"3: {unclosed('(')}"])

    def test_each_kind_of_bracket_is_reported_with_its_character(self) -> None:
        for bracket in "([{⟨":
            with self.subTest(bracket=bracket):
                self.assert_lines(f"\ndef f := {bracket}1\n", [f"2: {unclosed(bracket)}"])

    def test_line_is_the_line_of_the_first_bracket_that_stays_open(self) -> None:
        for src, line, bracket in (
            ("def a := (1\ndef b := [2\n", 1, "("),
            ("def a := (1)\n\ndef b := {2 (3)\ndef c := [4\n", 3, "{"),
            ("def a := (1) [2]\ndef b := ⟨\n(3)\n", 2, "⟨"),
            ("def a := 1 )\ndef b := [2\n", 2, "["),
            ("def a := (1 ]\ndef b := {2\n", 2, "{"),
        ):
            with self.subTest(src=src):
                self.assert_lines(src, [f"{line}: {unclosed(bracket)}"])

    def test_file_with_no_bracket_that_stays_open_passes(self) -> None:
        for src in (
            "def a := (f [g {h ⟨1⟩}])\n",
            "def a := 1 )\ndef b := 2 ]\n",
            'def s := "(" ++ r"[" /- { -/ -- ⟨\n',
            "def «(» : Char := '['\n",
            "def a := (1 ]\n",
        ):
            with self.subTest(src=src):
                self.assert_lines(src, [])

    def test_file_that_ends_inside_a_comment_or_a_literal_gives_no_line_for_a_bracket(self) -> None:
        self.assert_lines("def f : Nat := (1\n/- open\n", ["2: ends inside a block comment"])
        self.assert_lines('def f : Nat := (1\ndef s := "open\n', ["2: ends inside a string literal"])

    def test_open_bracket_gives_the_line_and_the_description_or_none(self) -> None:
        for code, expected in (
            ("def a := 1\n", None),
            ("\n\ndef a := [1\n", (3, "a bracket `[` with no closing bracket")),
            ("(", (1, "a bracket `(` with no closing bracket")),
        ):
            with self.subTest(code=code):
                got = cls.open_bracket(code)
                self.assertEqual(got, expected, f"{code!r}: expected {expected}, observed {got}")


class Lakefile(unittest.TestCase):
    def test_lakefile_that_does_not_fit_gives_the_line_of_library_names_and_no_source_is_read(self) -> None:
        for lakefile, line in (
            (None, "LAKEFILE: missing"),
            ("lean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
            ("lean_lib «Demo»\nlean_lib «DemoLint»\n", "LAKEFILE: 0 lean_lib line(s) with a name that ends in `Test`, expected exactly 1"),
        ):
            with self.subTest(lakefile=lakefile), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "lean").mkdir()
                (root / "lean" / "Demo.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
                path = root / "lean" / "lakefile.lean"
                if lakefile is not None:
                    path.write_text(lakefile, encoding="utf-8")
                before = tree_bytes(root)
                with mock.patch.object(cls, "blank_code", side_effect=AssertionError("a source was read")):
                    failures = [f.replace(str(path), "LAKEFILE") for f in cls.check(root)]
                    code, out, err = main_output(["check_lean_source.py", str(root)])
                after = tree_bytes(root)
                got = (failures, code, out.replace(str(path), "LAKEFILE"), err)
                expected = ([line], 1, f"{line}\ncheck_lean_source: 1 failure(s)\n", "")
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        got = main_output(["check_lean_source.py", "root", "more"])
        expected = (2, "", "Usage: check_lean_source.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(cls.__file__).resolve())
            write_lakefile(root)
            (root / "lean" / "Other.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
            for script in scripts:
                with self.subTest(script=script), mock.patch.object(cls, "__file__", script):
                    got = main_output(["check_lean_source.py"])
                    expected = (1, "lean/Other.lean:1: sorry\ncheck_lean_source: 1 failure(s)\n", "")
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = main_output(["check_lean_source.py", str(link)])
        expected = (1, f"{real / 'lean'}: not a directory\ncheck_lean_source: 1 failure(s)\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out):
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text('def s := s!"a{\n', encoding="utf-8")
            code = cls.main(["check_lean_source.py", str(root)])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        text = b"lean/Demo.lean:1: ends inside a `{\\u2026}` hole of an interpolated string\ncheck_lean_source: 1 failure(s)\n"
        expected = (1, text, "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThisRepo(unittest.TestCase):
    def test_the_sources_of_this_repo_pass_with_the_default_root(self) -> None:
        lean = REPO / "lean"
        count = sum(1 for path in lean.rglob("*.lean") if ".lake" not in path.relative_to(lean).parts)
        got = main_output(["check_lean_source.py"])
        expected = (0, f"check_lean_source: ok ({count} file(s))\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
