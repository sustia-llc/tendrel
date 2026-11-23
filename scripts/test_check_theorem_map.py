#!/usr/bin/env python3
"""Fixture tests for check_theorem_map.py: each case is a repo tree in a temp dir."""

from __future__ import annotations

import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_theorem_map as ctm  # noqa: E402

MAP_HEAD = "# THEOREM_MAP\n\n| Lean id | Rust test | anchor |\n|---|---|---|\n"
LEAN_FILE = "namespace Sample.Scope\n\ntheorem unique_as : True := trivial\n\nend Sample.Scope\n"
TAG = "/// THEOREM_MAP: Sample.Scope.unique_as\n"
TEST_FILE = TAG + "#[test]\nfn unique_as() {}\n"
ROW = "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/sample_tests.rs::unique_as | — |\n"
MISPLACED = "is not on the line directly above `#[test]` on a fn"
LINTS = "[lints]\nworkspace = true\n\n"
CARGO = LINTS + '[package]\nname = "x"\n'
NO_LINTS = "Cargo.toml: `[lints]` does not hold `workspace = true`"
WORKSPACE = '[workspace]\nresolver = "3"\nmembers = ["crates/x"]\n'
MEMBER = Path("crates") / "x"
UNREACHED = "holds a THEOREM_MAP tag and no mod declaration from a test target root reaches it"
STRAY = "holds a THEOREM_MAP tag outside the tests/formalization_lean/ folder of a workspace member"
WITNESS = TAG + "#[test]\nfn w() {}\n"


def build(
    root: Path,
    *,
    lean: str | None,
    row: str | None,
    test: str | None,
    others: dict[str, str] | None = None,
    cargo: str | None = CARGO,
    head: str = MAP_HEAD,
    workspace: str | None = WORKSPACE,
) -> None:
    """The repo tree of one case, with the one member `crates/x`. `workspace` is the text of the root
    Cargo.toml and `cargo` the text of the member's; `None` writes no such file. It writes an empty
    `lean/Tendrel.lean` and, with `lean`, `lean/Tendrel/Sample.lean`. With `test`, it writes `sample_tests.rs`
    in the member's `tests/formalization_lean/` and, unless `others` has one, a `main.rs` declaring
    `mod sample_tests;`. Each name of `others` is a path under that folder."""
    (root / "THEOREM_MAP.md").write_text(head + (row or ""), encoding="utf-8")
    if workspace is not None:
        (root / "Cargo.toml").write_text(workspace, encoding="utf-8")
    (root / MEMBER).mkdir(parents=True)
    if cargo is not None:
        (root / MEMBER / "Cargo.toml").write_text(cargo, encoding="utf-8")
    (root / "lean").mkdir()
    (root / "lean" / "Tendrel.lean").write_text("", encoding="utf-8")
    if lean is not None:
        d = root / "lean" / "Tendrel"
        d.mkdir(parents=True)
        (d / "Sample.lean").write_text(lean, encoding="utf-8")
    if test is not None:
        d = root / MEMBER / "tests" / "formalization_lean"
        d.mkdir(parents=True)
        (d / "sample_tests.rs").write_text(test, encoding="utf-8")
        if "main.rs" not in (others or {}):
            (d / "main.rs").write_text("mod sample_tests;\n", encoding="utf-8")
    for name, text in (others or {}).items():
        path = root / MEMBER / "tests" / "formalization_lean" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


def write_tree(root: Path, files: dict[str, str]) -> None:
    """Writes each text of `files` at its path under `root`."""
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


class CheckTheoremMap(unittest.TestCase):
    def run_case(self, **kw: object) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            build(Path(tmp), **kw)
            return ctm.check(Path(tmp))

    def assert_forbidden_text(
        self,
        expected: list[str],
        test: str = TEST_FILE,
        others: dict[str, str] | None = None,
    ) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test, others=others)
        got = [f.partition("/tests/formalization_lean/")[2] or f for f in failures]
        self.assertEqual(got, [f"{where}: contains the text `cfg`" for where in expected], f"failures: {failures}")

    def test_empty_repo_passes(self) -> None:
        self.assertEqual(self.run_case(lean=None, row=None, test=None, cargo=CARGO), [])

    def test_missing_cargo_toml_fails(self) -> None:
        failures = self.run_case(lean=None, row=None, test=None, cargo=None)
        self.assertEqual([f.rsplit("/", 1)[-1] for f in failures], ["Cargo.toml: missing"], f"failures: {failures}")

    def test_missing_lean_directory_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "Tendrel.lean").unlink()
            (root / "lean").rmdir()
            failures = ctm.check(root)
            expected = [f"{root / 'lean'}: not a directory"]
        self.assertEqual(failures, expected, f"no lean/: expected {expected}, observed {failures}")

    def test_library_with_no_file_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "Tendrel.lean").unlink()
            (root / "lean" / "TendrelTest").mkdir()
            (root / "lean" / "TendrelTest" / "A.lean").write_text("", encoding="utf-8")
            failures = ctm.check(root)
            expected = [f"{root / 'lean'}: no library file (`Tendrel.lean` or a `.lean` file under `Tendrel/`)"]
        self.assertEqual(failures, expected, f"empty library: expected {expected}, observed {failures}")

    def test_library_file_ending_inside_a_comment_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE + "/- open\n", row=None, test=None)
        got = [f.partition("/lean/")[2] for f in failures]
        expected = ["Tendrel/Sample.lean:6: ends inside a block comment"]
        self.assertEqual(got, expected, f"unclosed comment: expected {expected}, observed {failures}")

    def test_covered_theorem_passes(self) -> None:
        row = "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/sample_tests.rs::unique_as | Source 2000 Thm. 1 |\n"
        self.assertEqual(self.run_case(lean=LEAN_FILE, row=row, test=TEST_FILE), [])

    def test_uncovered_theorem_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=None, test=None)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("Sample.Scope.unique_as", failures[0])
        self.assertIn("no THEOREM_MAP row", failures[0])

    def test_opt_out_passes(self) -> None:
        lean = LEAN_FILE.replace("theorem unique_as", "-- WITNESS: none (helper lemma)\ntheorem unique_as")
        self.assertEqual(self.run_case(lean=lean, row=None, test=None), [])

    def test_row_without_test_file_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=None)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("does not exist", failures[0])

    def test_row_without_tag_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test="#[test]\nfn unique_as() {}\n")
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("carries 0", failures[0])

    def test_tag_on_wrong_fn_fails(self) -> None:
        test = TEST_FILE.replace("fn unique_as", "fn other_name")
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("row names `unique_as`", failures[0])

    def test_duplicate_tag_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE + TEST_FILE.replace("fn unique_as", "fn again"))
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("carries 2", failures[0])

    def assert_misplaced(self, test: str, lines: list[int], what: str) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
        got = [f for f in failures if MISPLACED in f]
        self.assertEqual(
            [f.split(": `", 1)[0].rsplit(":", 1)[1] for f in got],
            [str(n) for n in lines],
            f"{what}: misplaced-tag lines; failures: {failures}",
        )

    def test_tag_directly_above_test_attr_passes(self) -> None:
        self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE), [])

    def test_tag_above_fn_without_test_attr_is_reported(self) -> None:
        test = TAG + "fn unique_as() {}\n"
        self.assert_misplaced(test, [1], "tag above a fn with no #[test]")
        self.assertIn("carries 0", self.run_case(lean=LEAN_FILE, row=ROW, test=test)[-1])

    def test_tag_separated_from_test_attr_is_reported(self) -> None:
        for between in ("\n", "// note\n", "#[cfg(not(feature = \"y\"))]\n", "/// doc\n"):
            with self.subTest(between=between):
                self.assert_misplaced(TAG + between + "#[test]\nfn unique_as() {}\n", [1], f"tag separated by {between!r}")

    def test_lines_allowed_between_test_attr_and_fn_pass(self) -> None:
        for between in (
            "#[allow(dead_code)]\n",
            "#[allow(dead_code)]\n/// doc\n#[allow(dead_code)]\n",
            "\n",
            "// note\n",
            "//// note\n",
        ):
            with self.subTest(between=between):
                test = TAG + "#[test]\n" + between + "fn unique_as() {}\n"
                self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW, test=test), [])

    def test_fn_forms_pass(self) -> None:
        for header in (
            "pub(crate) fn unique_as() {}",
            "async fn unique_as() {}",
            "fn unique_as<T>() {}",
            "extern fn unique_as() {}",
            "extern \"C\" fn unique_as() {}",
            "pub (crate) fn unique_as() {}",
            "pub(in crate::a)fn unique_as() {}",
        ):
            with self.subTest(header=header):
                test = TAG + "#[test]\n" + header + "\n"
                self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW, test=test), [], f"fn form {header!r} rejected")

    def test_unsafe_fn_is_reported(self) -> None:
        self.assert_misplaced(TAG + "#[test]\nunsafe fn unique_as() {}\n", [1], "tag above a #[test] unsafe fn")

    def test_path_test_attrs_pass(self) -> None:
        for attr in ("#[tokio::test]", "#[tokio::test(flavor = \"multi_thread\")]"):
            with self.subTest(attr=attr):
                test = TAG + attr + "\nasync fn unique_as() {}\n"
                self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW, test=test), [], f"{attr} rejected")

    def test_blocking_attrs_are_reported(self) -> None:
        for attr in ("#[ignore]", "#[should_panic]", "#[should_panic(expected = \"x\")]"):
            with self.subTest(attr=attr):
                failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TAG + "#[test]\n" + attr + "\nfn unique_as() {}\n")
                self.assertTrue(any("does not run or does not assert" in f for f in failures), f"{attr} passed: {failures}")

    def test_blocking_attrs_above_the_tag_are_reported(self) -> None:
        for above in (
            "#[ignore]\n",
            "#[should_panic]\n",
            "#[ignore]\n// note\n#[allow(dead_code)]\n",
            "#[ignore]\n\n",
        ):
            with self.subTest(above=above):
                failures = self.run_case(lean=LEAN_FILE, row=ROW, test=above + TEST_FILE)
                blocked = [f for f in failures if "does not run or does not assert" in f]
                self.assertEqual(len(blocked), 1, f"{above!r} above the tag: expected 1 failure, observed {failures}")
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test="#[ignore]\nfn other() {}\n" + TEST_FILE)
        self.assertEqual(failures, [], f"`#[ignore]` on the fn before the tag: expected [], observed {failures}")

    def blocked(self, test: str) -> list[str]:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
        marker = "sits on a test that does not run or does not assert: "
        got = [f.partition(marker)[2] for f in failures if marker in f]
        others = [f for f in failures if marker not in f]
        unplaced = ["THEOREM_MAP.md:5: carries 0 tags"] if got else []
        self.assertEqual(
            [f"{f.split(': ', 1)[0]}: carries 0 tags" if "carries 0" in f else f for f in others],
            unplaced,
            f"{test!r}: failures other than the blocked tag and its unplaced row: {failures}",
        )
        return got

    def test_blocking_attr_above_a_block_comment_line_is_reported(self) -> None:
        for above in ("#[ignore]\n/* note */\n", "#[ignore]\n/* a\n   b */\n", "#[ignore] /* a\n   b */\n"):
            with self.subTest(above=above):
                got = self.blocked(above + TEST_FILE)
                self.assertEqual(got, ["`#[ignore]`"], f"{above!r} above the tag: expected [`#[ignore]`], observed {got}")

    def test_multi_line_blocking_attr_above_the_tag_is_reported(self) -> None:
        for above, expected in (
            ('#[ignore =\n    "slow"]\n', '`#[ignore = "slow"]`'),
            ('#[ignore]\n#[allow(\n    unused\n)]\n', "`#[ignore]`"),
            ('#[should_panic(\n    expected = "x"\n)]\n// note\n', '`#[should_panic( expected = "x" )]`'),
        ):
            with self.subTest(above=above):
                got = self.blocked(above + TEST_FILE)
                self.assertEqual(got, [expected], f"{above!r} above the tag: expected {[expected]}, observed {got}")

    def test_second_attr_of_a_line_above_the_tag_is_reported(self) -> None:
        for above in ("#[allow(unused)] #[ignore]\n", "#[allow(unused)]#[ignore] // note\n"):
            with self.subTest(above=above):
                got = self.blocked(above + TEST_FILE)
                self.assertEqual(got, ["`#[ignore]`"], f"{above!r} above the tag: expected [`#[ignore]`], observed {got}")

    def test_second_attr_of_a_line_below_the_test_attr_is_reported(self) -> None:
        for between in ("#[allow(unused)] #[ignore]\n", "#[allow(unused)] #[should_panic] // note\n"):
            with self.subTest(between=between):
                got = self.blocked(TAG + "#[test]\n" + between + "fn unique_as() {}\n")
                expected = [f"`{between.split()[1]}`"]
                self.assertEqual(got, expected, f"{between!r} below #[test]: expected {expected}, observed {got}")

    def test_blocking_attr_text_that_is_not_an_attribute_passes(self) -> None:
        for above in ("/* #[ignore] */\n", '#[doc = "#[ignore]"]\n', "// #[ignore]\n", "#[ignore]\nfn other() {}\n/* note */\n"):
            with self.subTest(above=above):
                got = self.blocked(above + TEST_FILE)
                self.assertEqual(got, [], f"{above!r} above the tag: expected [], observed {got}")

    def test_c_string_literal_is_a_literal(self) -> None:
        for literal in ('c"a/"', 'cr"a/"'):
            with self.subTest(literal=literal):
                test = f"fn h() {{ let p = {literal}; }}\n" + TEST_FILE + '// "\n'
                failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
                self.assertEqual(failures, [], f"{literal} before the tag: expected [], observed {failures}")

    def test_tag_inside_a_block_comment_or_a_string_is_not_a_tag(self) -> None:
        for test in (
            "/*\n" + TEST_FILE + "*/\n",
            "/* a /* b */\n" + TEST_FILE + "*/\n",
            'const S: &str = r#"\n' + TEST_FILE + '"#;\n',
            'const S: &str = "\n' + TEST_FILE + '";\n',
        ):
            with self.subTest(test=test):
                failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
                self.assertEqual(len(failures), 1, f"{test!r}: expected 1 failure, observed {failures}")
                self.assertIn("carries 0", failures[0], f"{test!r}: observed {failures}")
        for test in ("/* note */\n" + TEST_FILE, 'const S: &str = "\n";\n' + TEST_FILE):
            with self.subTest(test=test):
                failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
                self.assertEqual(failures, [], f"{test!r}: expected [], observed {failures}")

    def test_cfg_between_test_attr_and_fn_fails(self) -> None:
        for attr in ("#[cfg(not(feature = \"x\"))]", "#[cfg(feature = \"x\")]"):
            with self.subTest(attr=attr):
                self.assert_forbidden_text(["sample_tests.rs:3"], test=TAG + "#[test]\n" + attr + "\nfn unique_as() {}\n")

    def test_cfg_in_inner_attribute_fails(self) -> None:
        main = "#![cfg(not(feature = \"x\"))]\n\nmod sample_tests;\n"
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, others={"main.rs": main})
        got = [f.partition("/tests/formalization_lean/")[2] for f in failures]
        expected = ["main.rs:1: contains the text `cfg`", f"sample_tests.rs: {UNREACHED}"]
        self.assertEqual(got, expected, f"expected {expected}, observed {failures}")

    def test_cfg_above_the_tag_fails(self) -> None:
        self.assert_forbidden_text(["sample_tests.rs:1"], test="#[cfg(not(feature = \"x\"))]\n" + TEST_FILE)

    def test_cfg_attr_between_test_attr_and_fn_fails(self) -> None:
        test = TAG + "#[test]\n#[cfg_attr(feature = \"x\", allow(dead_code))]\nfn unique_as() {}\n"
        self.assert_forbidden_text(["sample_tests.rs:3"], test=test)

    def test_cfg_on_a_mod_fails(self) -> None:
        test = "#[cfg(not(feature = \"x\"))]\nmod witnesses {\n" + TEST_FILE + "}\n"
        self.assert_forbidden_text(["sample_tests.rs:1"], test=test)

    def test_cfg_in_a_comment_fails(self) -> None:
        self.assert_forbidden_text(["sample_tests.rs:1"], test="// not in the cfg lane\n" + TEST_FILE)

    def test_cfg_is_reported_once_per_line_in_every_file(self) -> None:
        others = {"nested/helpers.rs": "\n// cfg, cfg\n", "main.rs": "// cfg\nmod sample_tests;\n"}
        self.assert_forbidden_text(["main.rs:1", "nested/helpers.rs:2"], others=others)

    def test_cfg_inside_a_word_passes(self) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test="// xcfg\n" + TEST_FILE)
        self.assertEqual(failures, [], f"`cfg` not at the start of a word: expected no failure, observed {failures}")

    def test_lane_text_passes(self) -> None:
        others = {"nested/helpers.rs": "\n// lane-y\n"}
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test="// not in the lane-y lane\n" + TEST_FILE, others=others)
        self.assertEqual(failures, [], f"the text `lane-y`: expected no failure, observed {failures}")

    def test_cfg_with_another_feature_fails(self) -> None:
        test = TAG + "#[test]\n#[cfg(not(feature = \"y\"))]\nfn unique_as() {}\n"
        self.assert_forbidden_text(["sample_tests.rs:3"], test=test)

    def test_cfg_attr_with_another_feature_fails(self) -> None:
        test = TAG + "#[test]\n#[cfg_attr(feature = \"y\", ignore)]\nfn unique_as() {}\n"
        self.assert_forbidden_text(["sample_tests.rs:3"], test=test)

    def test_test_attr_with_trailing_comment_passes(self) -> None:
        test = TAG + "#[test] // note\nfn unique_as() {}\n"
        self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW, test=test), [])

    def test_second_tag_between_test_attr_and_fn_is_reported(self) -> None:
        self.assert_misplaced(TAG + "#[test]\n" + TAG + "fn unique_as() {}\n", [1, 3], "tag inside the attribute block")

    def test_tag_on_last_line_is_reported(self) -> None:
        self.assert_misplaced(TEST_FILE + TAG.rstrip("\n"), [4], "tag at end of file")

    def test_misplaced_duplicate_tag_is_reported(self) -> None:
        test = TEST_FILE + TAG + "fn helper() {}\n"
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
        self.assertEqual(len(failures), 1, f"failures: {failures}")
        self.assertIn(MISPLACED, failures[0], f"misplaced duplicate tag passed: {failures}")

    def test_mathlib_row_is_optional(self) -> None:
        row = "| mathlib:Foo.bar | — | — |\n"
        self.assertEqual(self.run_case(lean=None, row=row, test=None), [])

    def test_section_end_keeps_namespace(self) -> None:
        lean = "namespace Sample.Scope\n\nsection\nvariable (n : Nat)\nend\n\ntheorem unique_as : True := trivial\n\nend Sample.Scope\n"
        self.assertEqual(self.run_case(lean=lean, row=ROW, test=TEST_FILE), [])

    def test_named_section_end_pops_section_only(self) -> None:
        lean = "namespace A\nsection S\nend S\nend A\n\nnamespace Sample.Scope\ntheorem unique_as : True := trivial\nend Sample.Scope\n"
        self.assertEqual(self.run_case(lean=lean, row=ROW, test=TEST_FILE), [])

    def test_multiline_theorem_header_detected(self) -> None:
        lean = "namespace Sample.Scope\n\n@[simp]\ntheorem\n  unique_as : True := trivial\n\nend Sample.Scope\n"
        failures = self.run_case(lean=lean, row=None, test=None)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("Sample.Scope.unique_as", failures[0])

    def test_opt_out_above_attribute_passes(self) -> None:
        lean = LEAN_FILE.replace("theorem unique_as", "-- WITNESS: none (helper)\n@[simp]\ntheorem unique_as")
        self.assertEqual(self.run_case(lean=lean, row=None, test=None), [])

    def test_duplicate_row_fails(self) -> None:
        row = ROW + "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/other.rs::unique_as | — |\n"
        failures = self.run_case(lean=LEAN_FILE, row=row, test=TEST_FILE)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("duplicate row", failures[0])

    def decls_in(self, lean: str) -> list[ctm.Decl]:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / "Tendrel"
            d.mkdir()
            (d / "X.lean").write_text(lean, encoding="utf-8")
            return ctm.lean_decls([d / "X.lean"])

    def names_in(self, lean: str) -> list[str]:
        return [x.qualified for x in self.decls_in(lean)]

    def test_public_section_end_keeps_namespace(self) -> None:
        for header in ("public section", "@[expose] public section", "public noncomputable section"):
            with self.subTest(header=header):
                lean = f"namespace Tendrel\n{header}\ntheorem t1 : True := trivial\nend\ntheorem t2 : True := trivial\nend Tendrel\n"
                names = self.names_in(lean)
                self.assertEqual(names, ["Tendrel.t1", "Tendrel.t2"], f"header {header!r} gave {names}")

    def test_meta_section_end_keeps_namespace(self) -> None:
        for header in (
            "meta section",
            "public meta section",
            "noncomputable meta section",
            "@[expose] public noncomputable meta section",
        ):
            with self.subTest(header=header):
                lean = f"namespace Tendrel\n{header}\ndef d : Nat := 0\nend\ntheorem t : True := trivial\nend Tendrel\n"
                names = self.names_in(lean)
                self.assertEqual(names, ["Tendrel.t"], f"header {header!r}: expected ['Tendrel.t'], observed {names}")

    def test_dotted_end_pops_one_scope_per_component(self) -> None:
        for lean, expected in (
            ("namespace A\nnamespace B\ntheorem t : True := trivial\nend A.B\ntheorem u : True := trivial\n", ["A.B.t", "u"]),
            ("namespace E\nsection F\ntheorem x : True := trivial\nend E.F\ntheorem y : True := trivial\n", ["E.x", "y"]),
            ("namespace A\nnamespace B\nnamespace C\nend B.C\ntheorem w : True := trivial\nend A\n", ["A.w"]),
            ("namespace A.B\ntheorem v : True := trivial\nend A.B\ntheorem z : True := trivial\n", ["A.B.v", "z"]),
        ):
            with self.subTest(lean=lean):
                names = self.names_in(lean)
                self.assertEqual(names, expected, f"{lean!r}: expected {expected}, observed {names}")

    def test_dotted_namespace_is_one_scope_per_component(self) -> None:
        for lean, expected in (
            ("namespace A.B\nnamespace C\nend B.C\ntheorem w : True := trivial\nend A\n", ["A.w"]),
            ("namespace C.D\nend D\ntheorem w : True := trivial\nend C\n", ["C.w"]),
            (
                "namespace A\nsection S.T\nend T\nend S\ntheorem w : True := trivial\nend A\ntheorem z : True := trivial\n",
                ["A.w", "z"],
            ),
        ):
            with self.subTest(lean=lean):
                names = self.names_in(lean)
                self.assertEqual(names, expected, f"{lean!r}: expected {expected}, observed {names}")

    def test_visibility_modifiers_detected(self) -> None:
        lean = "namespace Tendrel\npublic theorem a : True := trivial\nprivate theorem b : True := trivial\n@[simp] public theorem c : True := trivial\nend Tendrel\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Tendrel.a", "Tendrel.b", "Tendrel.c"], f"got {names}")

    def test_open_in_and_set_option_in_prefixes_detected(self) -> None:
        lean = "namespace Tendrel\nopen Nat in theorem a : True := trivial\nset_option maxHeartbeats 0 in\ntheorem b : True := trivial\nend Tendrel\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Tendrel.a", "Tendrel.b"], f"got {names}")

    def test_guillemet_name_unquoted(self) -> None:
        names = self.names_in("namespace Tendrel\ntheorem «odd name» : True := trivial\nend Tendrel\n")
        self.assertEqual(names, ["Tendrel.odd name"], f"got {names}")

    def test_opt_out_across_docstring_and_multiline_attribute(self) -> None:
        lean = "namespace Tendrel\n-- WITNESS: none (helper)\n/-- Doc. -/\n@[simp,\n  reducible]\ntheorem h : True := trivial\n\ntheorem k : True := trivial\nend Tendrel\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Tendrel.h", True), ("Tendrel.k", False)], f"got {got}")

    def test_opt_out_does_not_leak_past_code_ending_in_bracket(self) -> None:
        lean = "namespace Tendrel\n-- WITNESS: none (r)\ntheorem a : True ∧ True := by simp [and_self]\n\ntheorem b : True := trivial\nend Tendrel\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Tendrel.a", True), ("Tendrel.b", False)], f"got {got}")

    def test_opt_out_does_not_leak_past_inline_attribute_declaration(self) -> None:
        lean = "namespace Tendrel\n-- WITNESS: none (r)\n@[simp] theorem a : True := by simp [h]\ntheorem b : True := trivial\nend Tendrel\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Tendrel.a", True), ("Tendrel.b", False)], f"got {got}")

    def test_opt_out_does_not_leak_past_multiline_proof_ending_in_comma(self) -> None:
        lean = "namespace Tendrel\n-- WITNESS: none (r)\ntheorem a : True := by simp [foo,\n    bar]\ntheorem b : True := trivial\nend Tendrel\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Tendrel.a", True), ("Tendrel.b", False)], f"got {got}")

    def test_library_decls_include_root_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp)
            (lean / "Tendrel.lean").write_text("theorem Tendrel.rootThm : True := trivial\n", encoding="utf-8")
            (lean / "Tendrel").mkdir()
            (lean / "Tendrel" / "A.lean").write_text("theorem Tendrel.a : True := trivial\n", encoding="utf-8")
            names = [x.qualified for x in ctm.library_decls(lean)]
        self.assertEqual(names, ["Tendrel.rootThm", "Tendrel.a"], f"got {names}")

    def test_root_file_theorem_needs_row(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "Tendrel.lean").write_text("theorem Tendrel.rootThm : True := trivial\n", encoding="utf-8")
            failures = ctm.check(root)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("Tendrel.rootThm", failures[0])

    def test_comment_text_is_not_scanned(self) -> None:
        lean = "/-!\ntheorem fake : False\nnamespace Bogus\n-/\nnamespace Tendrel\n-- theorem alsoFake : False\ntheorem real : True := trivial\nend Tendrel\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Tendrel.real"], f"got {names}")

    def test_mutual_end_keeps_namespace(self) -> None:
        lean = "namespace Tendrel\nmutual\ntheorem a : True := trivial\ntheorem b : True := trivial\nend\ntheorem c : True := trivial\nend Tendrel\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Tendrel.a", "Tendrel.b", "Tendrel.c"], f"got {names}")

    def test_root_prefix_drops_namespace(self) -> None:
        names = self.names_in("namespace Tendrel\ntheorem _root_.Foo.bar : True := trivial\nend Tendrel\n")
        self.assertEqual(names, ["Foo.bar"], f"got {names}")

    def test_nonrec_and_partial_modifiers_detected(self) -> None:
        lean = "namespace Tendrel\nnonrec theorem a : True := trivial\n@[simp] private nonrec theorem b : True := trivial\nend Tendrel\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Tendrel.a", "Tendrel.b"], f"got {names}")

    def test_opt_out_still_read_from_raw_comment(self) -> None:
        lean = "namespace Tendrel\n-- WITNESS: none (helper)\ntheorem h : True := trivial\nend Tendrel\n"
        self.assertEqual([(x.qualified, x.opted_out) for x in self.decls_in(lean)], [("Tendrel.h", True)])

    def test_bad_test_column_fails(self) -> None:
        row = "| Sample.Scope.unique_as | sample_tests.rs::unique_as | — |\n"
        failures = self.run_case(lean=LEAN_FILE, row=row, test=TEST_FILE)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("is not `crates/<dir>/tests/formalization_lean/", failures[0])

    def test_old_test_column_form_fails(self) -> None:
        old = "tests/formalization_lean/sample_tests.rs::unique_as"
        failures = self.run_case(lean=LEAN_FILE, row=f"| Sample.Scope.unique_as | {old} | — |\n", test=TEST_FILE)
        expected = [
            f"THEOREM_MAP.md:5: test column `{old}` is not `crates/<dir>/tests/formalization_lean/<file>.rs::<fn>`"
        ]
        self.assertEqual(failures, expected, f"old column form: expected {expected}, observed {failures}")

    def test_row_naming_a_folder_that_is_not_a_member_fails(self) -> None:
        row = "| Sample.Scope.unique_as | crates/y/tests/formalization_lean/sample_tests.rs::unique_as | — |\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=row, test=TEST_FILE)
            (root / "crates" / "y").mkdir()
            failures = ctm.check(root)
        expected = ["THEOREM_MAP.md:5: `crates/y` is not a workspace member"]
        self.assertEqual(failures, expected, f"row on crates/y: expected {expected}, observed {failures}")

    def tree_failures(self, files: dict[str, str], *, workspace: str | None = WORKSPACE, row: str = "") -> list[str]:
        """The failures of the tree of `build` with the root Cargo.toml `workspace`, the map row `row` and each
        text of `files` at its path under the root. The path of the root and a `/` are cut from each failure."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=row, test=None, workspace=workspace)
            write_tree(root, files)
            return [f.replace(f"{root}/", "") for f in ctm.check(root)]

    def test_tagged_file_under_the_root_tests_folder_fails(self) -> None:
        for where in ("tests/formalization_lean/main.rs", "tests/w.rs"):
            with self.subTest(where=where):
                failures = self.tree_failures({where: WITNESS})
                expected = [f"{where}: {STRAY}"]
                self.assertEqual(failures, expected, f"tag at {where}: expected {expected}, observed {failures}")

    def test_tagged_file_under_a_crate_that_members_does_not_list_fails(self) -> None:
        where = "crates/y/tests/formalization_lean/main.rs"
        failures = self.tree_failures({"crates/y/Cargo.toml": LINTS + '[package]\nname = "y"\n', where: WITNESS})
        expected = [f"{where}: {STRAY}"]
        self.assertEqual(failures, expected, f"tag at {where}: expected {expected}, observed {failures}")

    def test_tagged_file_of_a_member_outside_its_witness_folder_fails(self) -> None:
        for where in ("crates/x/tests/w.rs", "crates/x/src/lib.rs", "crates/x/target/w.rs", "crates/x/tests/other/main.rs"):
            with self.subTest(where=where):
                failures = self.tree_failures({where: WITNESS})
                expected = [f"{where}: {STRAY}"]
                self.assertEqual(failures, expected, f"tag at {where}: expected {expected}, observed {failures}")

    def test_stray_tag_search_skips_the_root_target_folder_and_dot_folders(self) -> None:
        for where in ("target/debug/w.rs", ".claude/w.rs", "lean/.lake/packages/p/w.rs", "crates/.hidden/w.rs"):
            with self.subTest(where=where):
                failures = self.tree_failures({where: WITNESS})
                self.assertEqual(failures, [], f"tag at {where}: expected [], observed {failures}")

    def test_folder_under_crates_of_another_name_fails_under_the_star_entry(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/*"]\n'
        named = "the folder name is not word characters and `-`, under the `members` entry 'crates/*'"
        for name, stray in ((".y", []), ("a.b", [f"crates/a.b/src/lib.rs: {STRAY}"]), ("a b", [f"crates/a b/src/lib.rs: {STRAY}"])):
            with self.subTest(name=name):
                files = {f"crates/{name}/Cargo.toml": LINTS + '[package]\nname = "y"\n', f"crates/{name}/src/lib.rs": WITNESS}
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    build(root, lean=None, row=None, test=None, workspace=workspace)
                    write_tree(root, files)
                    members = [m.relative_to(root).as_posix() for m in ctm.workspace_members(root)[0]]
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"crates/{name}: {named}", *stray]
                self.assertEqual(members, ["crates/x"], f"folder {name!r}: members observed {members}")
                self.assertEqual(failures, expected, f"folder {name!r}: expected {expected}, observed {failures}")

    def test_tag_text_outside_a_witness_folder_that_is_not_a_tag_passes(self) -> None:
        for text in ("/*\n" + WITNESS + "*/\n", 'const S: &str = "\n' + WITNESS + '";\n', "// THEOREM_MAP: a\n"):
            with self.subTest(text=text):
                failures = self.tree_failures({"crates/x/src/lib.rs": text, "notes/tag.txt": WITNESS})
                self.assertEqual(failures, [], f"{text!r}: expected [], observed {failures}")

    def test_star_entry_gives_each_folder_directly_under_crates(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/*"]\n'
        files = {
            "crates/y/Cargo.toml": LINTS + '[package]\nname = "y"\n',
            "crates/y/tests/formalization_lean/main.rs": WITNESS.replace("unique_as", "second"),
            "crates/x/tests/formalization_lean/main.rs": WITNESS,
            "lean/Tendrel/Sample.lean": LEAN_FILE.replace(" := trivial\n", " := trivial\ntheorem second : True := trivial\n"),
        }
        rows = (
            "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/main.rs::w | — |\n"
            "| Sample.Scope.second | crates/y/tests/formalization_lean/main.rs::w | — |\n"
        )
        failures = self.tree_failures(files, workspace=workspace, row=rows)
        self.assertEqual(failures, [], f"two members under `crates/*`: expected [], observed {failures}")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=rows, test=None, workspace=workspace)
            write_tree(root, files | {"crates/z/tests/formalization_lean/main.rs": WITNESS, "crates/file.txt": ""})
            members = [m.relative_to(root).as_posix() for m in ctm.workspace_members(root)[0]]
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        self.assertEqual(members, ["crates/x", "crates/y", "crates/z"], f"members of `crates/*`: observed {members}")
        expected = ["crates/z/Cargo.toml: missing"]
        self.assertEqual(failures, expected, f"folder with no Cargo.toml: expected {expected}, observed {failures}")

    def test_row_of_one_member_does_not_read_the_tag_of_another(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/x", "crates/y"]\n'
        files = {
            "crates/y/Cargo.toml": LINTS + '[package]\nname = "y"\n',
            "crates/y/tests/formalization_lean/main.rs": WITNESS,
            "lean/Tendrel/Sample.lean": LEAN_FILE,
        }
        row = "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/main.rs::w | — |\n"
        failures = self.tree_failures(files, workspace=workspace, row=row)
        expected = ["THEOREM_MAP.md:5: `crates/x/tests/formalization_lean/main.rs` does not exist"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_target_rules_are_read_from_the_cargo_toml_of_each_member(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/x", "crates/y"]\n'
        gated = LINTS + '[package]\nname = "y"\n\n[[test]]\nname = "formalization_lean"\nrequired-features = ["f"]\n'
        files = {
            "crates/x/tests/formalization_lean/main.rs": WITNESS,
            "crates/y/Cargo.toml": gated,
            "crates/y/tests/formalization_lean/main.rs": WITNESS,
        }
        failures = self.tree_failures(files, workspace=workspace)
        expected = ["crates/y/Cargo.toml: [[test]] `formalization_lean` holds THEOREM_MAP witnesses and has required-features ['f']"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        files["crates/y/Cargo.toml"] = LINTS + '[package]\nname = "y"\nautotests = false\n'
        failures = self.tree_failures(files, workspace=workspace)
        expected = [
            "crates/y/Cargo.toml: autotests = false and no [[test]] table holds the THEOREM_MAP witnesses",
            f"crates/y/tests/formalization_lean/main.rs: {UNREACHED}",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_members_entry_of_another_form_fails(self) -> None:
        for entry in ('"crates/x/"', '"crates/**"', '"crates/x*"', '"crates/[xy]"', '"tools/y"', '"."', '"./crates/x"', '"crates/x/sub"', "3"):
            with self.subTest(entry=entry):
                workspace = f'[workspace]\nmembers = ["crates/x", {entry}]\n'
                failures = self.tree_failures({}, workspace=workspace)
                shown = entry if entry == "3" else entry.replace('"', "'")
                expected = [f"Cargo.toml: `members` entry {shown} is not `crates/<dir>` or `crates/*`"]
                self.assertEqual(failures, expected, f"entry {entry}: expected {expected}, observed {failures}")

    def test_members_key_that_is_not_a_list_fails(self) -> None:
        for workspace in ('[workspace]\nresolver = "3"\n', '[workspace]\nmembers = "crates/x"\n'):
            with self.subTest(workspace=workspace):
                failures = self.tree_failures({}, workspace=workspace)
                expected = ["Cargo.toml: `[workspace]` has no `members` list"]
                self.assertEqual(failures, expected, f"{workspace!r}: expected {expected}, observed {failures}")

    def test_exclude_key_fails(self) -> None:
        for exclude in ("[]", '["crates/y"]'):
            with self.subTest(exclude=exclude):
                failures = self.tree_failures({}, workspace=WORKSPACE + f"exclude = {exclude}\n")
                expected = ["Cargo.toml: `[workspace]` has an `exclude` key, which this script does not handle"]
                self.assertEqual(failures, expected, f"exclude = {exclude}: expected {expected}, observed {failures}")

    def test_default_members_key_fails(self) -> None:
        for value in ("[]", '["crates/x"]'):
            with self.subTest(value=value):
                failures = self.tree_failures({}, workspace=WORKSPACE + f"default-members = {value}\n")
                expected = ["Cargo.toml: `[workspace]` has a `default-members` key, which this script does not handle"]
                self.assertEqual(failures, expected, f"default-members = {value}: expected {expected}, observed {failures}")

    def test_root_cargo_toml_without_a_workspace_table_fails(self) -> None:
        witness = {"tests/formalization_lean/main.rs": WITNESS}
        for workspace, what in (
            (CARGO, "Cargo.toml: no `[workspace]` table"),
            (None, "Cargo.toml: missing"),
            ('workspace = "x"\n', "Cargo.toml: no `[workspace]` table"),
        ):
            with self.subTest(workspace=workspace):
                failures = self.tree_failures(witness, workspace=workspace)
                expected = [what, f"tests/formalization_lean/main.rs: {STRAY}"]
                self.assertEqual(failures, expected, f"root {workspace!r}: expected {expected}, observed {failures}")
        failures = self.tree_failures({}, workspace="[workspace\n")
        self.assertEqual(len(failures), 1, f"failures: {failures}")
        self.assertTrue(failures[0].startswith("Cargo.toml: not valid TOML: "), f"failures: {failures}")

    def test_root_cargo_toml_with_a_package_table_fails(self) -> None:
        failures = self.tree_failures({}, workspace=WORKSPACE + '\n[package]\nname = "r"\n')
        expected = ["Cargo.toml: has a `[package]` table beside `[workspace]`"]
        self.assertEqual(failures, expected, f"root package: expected {expected}, observed {failures}")

    def test_empty_members_list_fails(self) -> None:
        failures = self.tree_failures({}, workspace="[workspace]\nmembers = []\n")
        expected = ["Cargo.toml: `members` is empty"]
        self.assertEqual(failures, expected, f"members = []: expected {expected}, observed {failures}")

    def test_star_entry_without_a_crates_folder_fails(self) -> None:
        for crates_is_a_file in (False, True):
            with self.subTest(crates_is_a_file=crates_is_a_file), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=None, row=None, test=None, workspace='[workspace]\nmembers = ["crates/*"]\n')
                shutil.rmtree(root / "crates")
                if crates_is_a_file:
                    (root / "crates").write_text("", encoding="utf-8")
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = ["Cargo.toml: `members` entry 'crates/*': `crates` is not a folder"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_star_entry_over_a_crates_folder_with_no_folder_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None, workspace='[workspace]\nmembers = ["crates/*"]\n')
            shutil.rmtree(root / "crates")
            write_tree(root, {"crates/notes.txt": ""})
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["Cargo.toml: `members` gives no member folder"]
        self.assertEqual(failures, expected, f"crates/ with no folder: expected {expected}, observed {failures}")

    def test_members_entry_whose_folder_does_not_exist_fails(self) -> None:
        failures = self.tree_failures({}, workspace='[workspace]\nmembers = ["crates/x", "crates/q"]\n')
        expected = ["crates/q/Cargo.toml: missing"]
        self.assertEqual(failures, expected, f"no crates/q: expected {expected}, observed {failures}")

    def test_member_cargo_toml_without_workspace_lints_fails(self) -> None:
        package = '[package]\nname = "x"\n'
        for lints in ("", "\n[lints]\n", '\n[lints.clippy]\nunwrap_used = "deny"\n', "\n[lints]\nworkspace = false\n"):
            with self.subTest(lints=lints):
                failures = self.tree_failures({"crates/x/Cargo.toml": package + lints})
                expected = [f"crates/x/{NO_LINTS}"]
                self.assertEqual(failures, expected, f"{lints!r}: expected {expected}, observed {failures}")
        failures = self.tree_failures({"crates/x/Cargo.toml": package + "\n[lints]\nworkspace = true\n"})
        self.assertEqual(failures, [], f"`workspace = true`: expected [], observed {failures}")

    def unread_failures(self, where: str, *, dangling: bool, files: dict[str, str] | None = None) -> list[str]:
        """The failures of the tree of `build` with each text of `files` at its path under the root and, at the
        path `where` under the root, a file of the one byte 0xFF, or with `dangling` a symlink to a file that
        does not exist."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            write_tree(root, files or {})
            (root / where).parent.mkdir(parents=True, exist_ok=True)
            if dangling:
                os.symlink("missing.rs", root / where)
            else:
                (root / where).write_bytes(b"\xff")
            return [f.replace(f"{root}/", "") for f in ctm.check(root)]

    def test_rust_file_that_is_not_utf8_fails(self) -> None:
        for where in ("crates/x/tests/formalization_lean/bad.rs", "crates/x/src/bad.rs", "tests/bad.rs"):
            with self.subTest(where=where):
                failures = self.unread_failures(where, dangling=False)
                expected = [f"{where}: is not UTF-8"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_rust_file_that_cannot_be_read_fails(self) -> None:
        for where in ("crates/x/tests/formalization_lean/gone.rs", "crates/x/src/gone.rs", "tests/gone.rs"):
            with self.subTest(where=where):
                failures = self.unread_failures(where, dangling=True)
                expected = [f"{where}: cannot be read (FileNotFoundError)"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_unread_file_of_a_test_target_fails_once(self) -> None:
        witness = "crates/x/tests/formalization_lean"
        for where, files in (
            (f"{witness}/main.rs", {}),
            (f"{witness}/bad.rs", {f"{witness}/main.rs": "mod bad;\n"}),
            (f"{witness}/deep/bad.rs", {f"{witness}/main.rs": '#[path = "deep/bad.rs"]\nmod bad;\n'}),
            (f"{witness}/data.txt", {f"{witness}/main.rs": '#[path = "data.txt"]\nmod data;\n'}),
            ("crates/x/tests/other.rs", {}),
            ("crates/x/tests/bad.rs", {"crates/x/tests/other.rs": "mod bad;\n"}),
            ("crates/x/tests/other/main.rs", {}),
        ):
            with self.subTest(where=where, files=files):
                failures = self.unread_failures(where, dangling=False, files=files)
                expected = [f"{where}: is not UTF-8"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_file_of_a_test_target_that_cannot_be_read_fails_once(self) -> None:
        """`Path.read_text` is patched to raise `PermissionError` on the one file of each row."""
        witness = "crates/x/tests/formalization_lean"
        real = Path.read_text
        for where, files in (
            (f"{witness}/main.rs", {}),
            (f"{witness}/bad.rs", {f"{witness}/main.rs": "mod bad;\n"}),
            (f"{witness}/data.txt", {f"{witness}/main.rs": '#[path = "data.txt"]\nmod data;\n'}),
            ("crates/x/tests/other.rs", {}),
        ):
            with self.subTest(where=where, files=files), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=None, row=None, test=None)
                write_tree(root, files | {where: ""})
                denied = root / where

                def read_text(self: Path, *args: object, **kw: object) -> str:
                    if self == denied:
                        raise PermissionError(13, "Permission denied", str(self))
                    return real(self, *args, **kw)

                with mock.patch.object(Path, "read_text", read_text):
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{where}: cannot be read (PermissionError)"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_cargo_toml_that_is_not_utf8_fails_once(self) -> None:
        for where in ("crates/x/Cargo.toml", "Cargo.toml"):
            with self.subTest(where=where), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=None, row=None, test=None)
                (root / where).write_bytes(b"\xff")
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{where}: is not UTF-8"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_cargo_toml_that_cannot_be_read_fails_once(self) -> None:
        """`Path.read_text` is patched to raise `PermissionError` on the one Cargo.toml of each row."""
        real = Path.read_text
        for where in ("crates/x/Cargo.toml", "Cargo.toml"):
            with self.subTest(where=where), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=None, row=None, test=None)
                denied = root / where

                def read_text(self: Path, *args: object, **kw: object) -> str:
                    if self == denied:
                        raise PermissionError(13, "Permission denied", str(self))
                    return real(self, *args, **kw)

                with mock.patch.object(Path, "read_text", read_text):
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{where}: cannot be read (PermissionError)"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_crates_folder_that_cannot_be_listed_fails_under_the_star_entry(self) -> None:
        """`Path.iterdir` is patched to raise `PermissionError` on the one folder `crates`."""
        real = Path.iterdir
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None, workspace='[workspace]\nmembers = ["crates/*"]\n')
            denied = root / "crates"

            def iterdir(self: Path) -> object:
                if self == denied:
                    raise PermissionError(13, "Permission denied", str(self))
                return real(self)

            with mock.patch.object(Path, "iterdir", iterdir):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["crates: cannot be read (PermissionError)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_folder_under_crates_with_no_cargo_toml_fails_as_missing_under_any_name(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/*"]\n'
        for name in (".idea", "notes.d", "z"):
            with self.subTest(name=name):
                failures = self.tree_failures({f"crates/{name}/notes.txt": ""}, workspace=workspace)
                expected = [f"crates/{name}/Cargo.toml: missing"]
                self.assertEqual(failures, expected, f"folder {name!r}: expected {expected}, observed {failures}")

    def test_symlink_to_a_folder_fails_and_is_not_followed(self) -> None:
        for link, reported in (
            ("linked", True),
            ("crates/x/linked", True),
            ("crates/x/tests/formalization_lean/linked", True),
            ("crates/x/tests/formalization_lean/deep/linked", True),
            (".linked", False),
            ("target", False),
        ):
            with self.subTest(link=link), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
                root = Path(tmp)
                build(root, lean=None, row=None, test=None)
                write_tree(Path(other), {"w.rs": WITNESS})
                (root / link).parent.mkdir(parents=True, exist_ok=True)
                os.symlink(other, root / link, target_is_directory=True)
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{link}: is a symlink to a folder, which the tag search does not follow"] if reported else []
                self.assertEqual(failures, expected, f"symlink {link}: expected {expected}, observed {failures}")

    def test_folder_that_cannot_be_listed_fails(self) -> None:
        """`os.scandir` is patched to raise `PermissionError` on the one folder `docs`."""
        real = os.scandir
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            write_tree(root, {"docs/w.rs": WITNESS})
            denied = str(root / "docs")

            def scandir(path: object = ".") -> object:
                if str(path) == denied:
                    raise PermissionError(13, "Permission denied", denied)
                return real(path)

            with mock.patch.object(ctm.os, "scandir", scandir):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["docs: cannot be read (PermissionError)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def gated_failures(self, cargo: str) -> list[str]:
        main = {"main.rs": "mod sample_tests;\n"}
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, others=main, cargo=cargo)
        return [f for f in failures if "Cargo.toml" in f]

    def test_required_features_on_the_witness_target_fail(self) -> None:
        for table in (
            '[[test]]\nname = "formalization_lean"\npath = "tests/formalization_lean/main.rs"\nrequired-features = ["x"]\n',
            '[[test]]\nname = "formalization_lean"\nrequired-features = ["x"]\n',
            '[[test]]\nname = "sample"\npath = "tests/formalization_lean/sample_tests.rs"\nrequired-features = ["y"]\n',
        ):
            with self.subTest(table=table):
                failures = self.gated_failures(CARGO + "\n" + table)
                self.assertEqual(len(failures), 1, f"failures: {failures}")
                name = table.split('name = "', 1)[1].split('"', 1)[0]
                self.assertIn(f"[[test]] `{name}` holds THEOREM_MAP witnesses", failures[0], failures)

    def test_ungated_or_unrelated_targets_pass(self) -> None:
        for table in (
            '[[test]]\nname = "formalization_lean"\npath = "tests/formalization_lean/main.rs"\n',
            '[[test]]\nname = "formalization_lean"\npath = "tests/formalization_lean/main.rs"\nrequired-features = []\n',
            '[[test]]\nname = "exec"\npath = "tests/exec.rs"\nrequired-features = ["y"]\n',
            '[[test]]\nname = "other"\npath = "tests/formalization_lean/other.rs"\nrequired-features = ["y"]\n',
            "",
        ):
            with self.subTest(table=table):
                self.assertEqual(self.gated_failures(CARGO + "\n" + table), [])

    def test_invalid_cargo_toml_fails(self) -> None:
        failures = self.gated_failures("[package\n")
        self.assertEqual(len(failures), 1, f"failures: {failures}")
        self.assertIn("not valid TOML", failures[0])

    def unreached(self, failures: list[str]) -> list[str]:
        return [f.partition("/tests/formalization_lean/")[2] for f in failures if UNREACHED in f]

    def test_test_root_resolves_mod_against_its_own_directory(self) -> None:
        cargo = CARGO + 'autotests = false\n\n[[test]]\nname = "fl"\npath = "tests/formalization_lean/root.rs"\n'
        others = {"root.rs": "mod sample_tests;\n"}
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, others=others, cargo=cargo)
        self.assertEqual(failures, [], "a [[test]] root named root.rs resolves `mod sample_tests;` to its sibling")

    def test_non_root_file_resolves_mod_against_its_stem_directory(self) -> None:
        tagged = TAG + "#[test]\nfn inner() {}\n"
        for where, expected in (("nested/inner.rs", []), ("inner.rs", [f"inner.rs: {UNREACHED}"])):
            with self.subTest(where=where):
                others = {"main.rs": "mod nested;\n", "nested.rs": "mod inner;\n", where: tagged}
                failures = self.run_case(lean=None, row=None, test=None, others=others)
                self.assertEqual(self.unreached(failures), expected, f"inner at {where}: failures {failures}")

    def test_path_attribute_is_followed(self) -> None:
        others = {
            "main.rs": '#[path = "deep/witness.rs"]\n// note\nmod witness;\n',
            "deep/witness.rs": "mod more;\n" + TAG + "#[test]\nfn witness() {}\n",
            "deep/more.rs": TAG + "#[test]\nfn more() {}\n",
        }
        failures = self.run_case(lean=None, row=None, test=None, others=others)
        self.assertEqual(failures, [], "a #[path] module and its own `mod more;` child are reached")

    def test_path_attribute_does_not_carry_past_an_item(self) -> None:
        others = {
            "main.rs": '#[path = "deep/witness.rs"]\nuse std::fmt;\nmod witness;\n',
            "deep/witness.rs": TAG + "#[test]\nfn witness() {}\n",
        }
        failures = self.run_case(lean=None, row=None, test=None, others=others)
        self.assertEqual(self.unreached(failures), [f"deep/witness.rs: {UNREACHED}"], f"failures: {failures}")

    def tree_unreached(self, files: dict[str, str]) -> list[str]:
        """The unreached tagged files of a tree holding only `files` (paths under the member's `tests/`) and CARGO."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            write_tree(root / MEMBER / "tests", files)
            failures = ctm.check(root)
        others = [f for f in failures if UNREACHED not in f]
        self.assertEqual(others, [], f"unexpected failures: {failures}")
        return [f.partition("/tests/")[2].removesuffix(f": {UNREACHED}") for f in failures]

    def test_commented_out_mod_is_unreached(self) -> None:
        tagged = TAG + "#[test]\nfn w() {}\n"
        for main, expected in (
            ("/*\nmod w;\n*/\n", ["formalization_lean/w.rs"]),
            ("/* outer /* nested */\nmod w;\n*/\n", ["formalization_lean/w.rs"]),
            ("/* end;\nmod w;\n*/\n", ["formalization_lean/w.rs"]),
            ("/* outer /* nested */ end;\nmod w;\n*/\n", ["formalization_lean/w.rs"]),
            ("// mod w;\n", ["formalization_lean/w.rs"]),
            ("// a brace {\nmod w;\n", []),
            ("/* note */ mod w;\n", []),
            ("mod /* note */ w;\n", []),
        ):
            with self.subTest(main=main):
                got = self.tree_unreached({"formalization_lean/main.rs": main, "formalization_lean/w.rs": tagged})
                self.assertEqual(got, expected, f"main.rs {main!r}")

    def test_cfg_gated_mod_is_unreached(self) -> None:
        tagged = TAG + "#[test]\nfn w() {}\n"
        path = '#[path = "formalization_lean/w.rs"]'
        for root_file, expected in (
            (f'#[cfg(feature = "x")] {path} mod w;\n', ["formalization_lean/w.rs"]),
            (f'#[cfg(feature = "x")]\n{path}\nmod w;\n', ["formalization_lean/w.rs"]),
            (f'{path}\n#[cfg(feature = "x")]\nmod w;\n', ["formalization_lean/w.rs"]),
            ("#[cfg(test)]\nmod formalization_lean {\n    mod w;\n}\n", ["formalization_lean/w.rs"]),
            ("#[cfg(test)]\nmod formalization_lean {\n    mod inner {\n        #[path = \"../w.rs\"] mod w;\n    }\n}\n",
             ["formalization_lean/w.rs"]),
            (f"{path} mod w;\n", []),
            ("mod formalization_lean {\n    mod w;\n}\n", []),
            ('#[cfg_attr(feature = "x", allow(dead_code))]\n' + f"{path} mod w;\n", []),
        ):
            with self.subTest(root_file=root_file):
                got = self.tree_unreached({"witness.rs": root_file, "formalization_lean/w.rs": tagged})
                self.assertEqual(got, expected, f"tests/witness.rs {root_file!r}")

    def test_inner_cfg_attribute_gates_its_scope(self) -> None:
        tagged = TAG + "#[test]\nfn w() {}\n"
        path = '#[path = "formalization_lean/w.rs"]'
        for root_file, expected in (
            (f'#![cfg(feature = "never")]\n{path}\nmod w;\n', ["formalization_lean/w.rs"]),
            ('mod formalization_lean {\n    #![cfg(feature = "never")]\n    mod w;\n}\n', ["formalization_lean/w.rs"]),
            ('mod formalization_lean {\n    #![cfg(feature = "never")]\n    mod inner {\n        #[path = "../w.rs"] mod w;\n    }\n}\n',
             ["formalization_lean/w.rs"]),
            (f"#![allow(unused)]\n{path}\nmod w;\n", []),
            ('mod other {\n    #![cfg(feature = "never")]\n}\n' + f"{path}\nmod w;\n", []),
            ('mod formalization_lean {\n    mod inner {\n        #[path = "../w.rs"] mod w;\n    }\n}\n', []),
        ):
            with self.subTest(root_file=root_file):
                got = self.tree_unreached({"witness.rs": root_file, "formalization_lean/w.rs": tagged})
                self.assertEqual(got, expected, f"tests/witness.rs {root_file!r}: expected {expected}, observed {got}")

    def test_same_line_path_attribute_is_followed(self) -> None:
        tagged = TAG + "#[test]\nfn w() {}\n"
        for main in ('#[path = "deep/w.rs"] mod w;\n', '#[allow(unused)] #[path = "deep/w.rs"] pub mod w;\n'):
            with self.subTest(main=main):
                got = self.tree_unreached({"formalization_lean/main.rs": main, "formalization_lean/deep/w.rs": tagged})
                self.assertEqual(got, [], f"main.rs {main!r}")

    def test_inline_mod_block_resolves_children_under_its_name(self) -> None:
        """The unreached tagged files of a tree whose root `formalization_lean/main.rs` holds each row's text and
        whose one tagged file sits at each row's location. The `inline` rows pin the locations rustc 1.100.0
        accepts for `#[path = "x.rs"] mod b;` and `mod c;` inside `mod a { … }` in that root file,
        `a/x.rs` and `a/c.rs`, as reached, and the locations it rejects, `x.rs` and `c.rs`, as unreached."""
        tagged = TAG + "#[test]\nfn w() {}\n"
        inline = 'mod a {\n    #[path = "x.rs"]\n    mod b;\n    mod c;\n}\n'
        for main, where, expected in (
            (inline, "a/x.rs", []),
            (inline, "x.rs", ["formalization_lean/x.rs"]),
            (inline, "a/c.rs", []),
            (inline, "c.rs", ["formalization_lean/c.rs"]),
            ("mod outer {\n    mod w;\n}\n", "outer/w.rs", []),
            ("mod outer {\n    mod w;\n}\n", "w.rs", ["formalization_lean/w.rs"]),
            ("mod outer {\nmod w;\n}\n", "outer/w.rs", []),
            ("mod outer { mod w; }\n", "outer/w.rs", []),
            ("pub mod a {\n    mod b {\n        mod w;\n    }\n}\n", "a/b/w.rs", []),
            ("mod outer {\n    fn f() {}\n}\nmod w;\n", "w.rs", []),
            ("mod outer {\n    fn f() {}\n}\nmod w;\n", "outer/w.rs", ["formalization_lean/outer/w.rs"]),
            ("mod outer {\n    const S: &str = \"}\";\n    const C: char = '}';\n    mod w;\n}\n", "outer/w.rs", []),
            ("fn f() {\n    mod w;\n}\n", "w.rs", ["formalization_lean/w.rs"]),
            ("mod outer {\n    #[path = \"x/w.rs\"]\n    mod w;\n}\n", "outer/x/w.rs", []),
        ):
            with self.subTest(main=main, where=where):
                got = self.tree_unreached({"formalization_lean/main.rs": main, f"formalization_lean/{where}": tagged})
                self.assertEqual(got, expected, f"main.rs {main!r}, tagged file at {where}")

    def test_inline_mod_block_children_resolve_where_rustc_finds_them(self) -> None:
        """The locations `cargo build` (rustc 1.100.0) accepts for `#[path = "x.rs"] mod b;` and `mod c;` inside
        `mod a { … }`, declared in `foo.rs` reached by `mod foo;` and in `q/foo.rs` reached by
        `#[path = "q/foo.rs"] mod p;`; each other location listed is one it rejects."""
        tagged = TAG + "#[test]\nfn w() {}\n"
        inline = 'mod a {\n    #[path = "x.rs"]\n    mod b;\n    mod c;\n}\n'
        roots = {
            "foo.rs": {"main.rs": "mod foo;\n", "foo.rs": inline},
            "#[path] q/foo.rs": {"main.rs": '#[path = "q/foo.rs"]\nmod p;\n', "q/foo.rs": inline},
        }
        for declaring, where, reached in (
            ("foo.rs", "foo/a/x.rs", True),
            ("foo.rs", "x.rs", False),
            ("foo.rs", "a/x.rs", False),
            ("foo.rs", "foo/x.rs", False),
            ("foo.rs", "foo/a/c.rs", True),
            ("foo.rs", "a/c.rs", False),
            ("foo.rs", "foo/c.rs", False),
            ("#[path] q/foo.rs", "q/a/x.rs", True),
            ("#[path] q/foo.rs", "q/foo/a/x.rs", False),
            ("#[path] q/foo.rs", "q/a/c.rs", True),
            ("#[path] q/foo.rs", "q/foo/a/c.rs", False),
        ):
            with self.subTest(declaring=declaring, where=where):
                files = {f"formalization_lean/{name}": text for name, text in roots[declaring].items()}
                got = self.tree_unreached(files | {f"formalization_lean/{where}": tagged})
                expected = [] if reached else [f"formalization_lean/{where}"]
                self.assertEqual(got, expected, f"inline block in {declaring}, tagged file at {where}")

    def test_table_root_suppresses_the_auto_target_of_that_root(self) -> None:
        cargo = CARGO + '\n[[test]]\nname = "fl"\npath = "tests/formalization_lean/main.rs"\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE, cargo=cargo)
            targets, _ = ctm.test_targets(root / MEMBER, ctm.tomllib.loads(cargo))
        self.assertEqual([t.name for t in targets], ["fl"], f"targets: {targets}")

    def test_each_file_is_parsed_once_across_targets(self) -> None:
        shared = '#[path = "formalization_lean/shared.rs"] mod shared;\n'
        files = {"a.rs": shared, "b.rs": shared, "formalization_lean/shared.rs": "mod leaf;\n", "formalization_lean/leaf.rs": ""}
        parsed: list[Path] = []
        real = ctm.mod_children

        def counting(path: Path, base: Path, text: str) -> list[tuple[Path, Path]]:
            parsed.append(path)
            return real(path, base, text)

        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(ctm, "mod_children", counting):
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            member = root / MEMBER
            write_tree(member / "tests", files)
            ctm.witness_target_failures(member, {(member / "tests" / "formalization_lean" / "leaf.rs").resolve()})
            counts = sorted((p.relative_to(member.resolve()).as_posix(), parsed.count(p)) for p in set(parsed))
        self.assertEqual(
            counts,
            [("tests/a.rs", 1), ("tests/b.rs", 1), ("tests/formalization_lean/leaf.rs", 1), ("tests/formalization_lean/shared.rs", 1)],
            f"parse counts per file: {counts}",
        )

    def test_table_ends_at_the_first_line_not_starting_with_a_bar(self) -> None:
        later = "\nNotes.\n\n| Lean id | Rust test | anchor |\n|---|---|---|\n| broken row |\n| Sample.Scope.unique_as | x | y |\n"
        self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW + later, test=TEST_FILE), [])
        failures = self.run_case(lean=LEAN_FILE, row="\n" + ROW, test=TEST_FILE)
        self.assertEqual(len(failures), 1, f"a row after a blank line counted: {failures}")
        self.assertIn("no THEOREM_MAP row", failures[0])

    def test_test_false_or_harness_false_on_the_witness_target_fails(self) -> None:
        for key in ("test", "harness"):
            with self.subTest(key=key):
                table = f'[[test]]\nname = "formalization_lean"\npath = "tests/formalization_lean/main.rs"\n{key} = false\n'
                failures = self.gated_failures(CARGO + "\n" + table)
                self.assertEqual(len(failures), 1, f"failures: {failures}")
                self.assertIn(f"[[test]] `formalization_lean` holds THEOREM_MAP witnesses and has {key} = false", failures[0])

    def test_autotests_false_without_a_witness_table_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, cargo=CARGO + "autotests = false\n")
        got = [f.rsplit("/", 1)[-1] for f in failures]
        self.assertEqual(
            got,
            [
                "Cargo.toml: autotests = false and no [[test]] table holds the THEOREM_MAP witnesses",
                f"sample_tests.rs: {UNREACHED}",
            ],
            f"failures: {failures}",
        )

    def test_autotests_false_with_a_witness_table_passes(self) -> None:
        cargo = CARGO + 'autotests = false\n\n[[test]]\nname = "formalization_lean"\n'
        self.assertEqual(self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, cargo=cargo), [])

    def test_tagged_file_no_mod_reaches_fails(self) -> None:
        others = {"main.rs": "mod sample_tests;\n", "orphan.rs": TAG + "#[test]\nfn orphan() {}\n"}
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, others=others)
        self.assertEqual(self.unreached(failures), [f"orphan.rs: {UNREACHED}"], f"failures: {failures}")
        self.assertEqual(len(failures), 1, f"failures: {failures}")

    def test_malformed_table_line_fails(self) -> None:
        for bad in ("| broken row |\n", "| a | b | c | d |\n", "|---|garbage\n"):
            with self.subTest(bad=bad):
                failures = self.run_case(lean=LEAN_FILE, row=ROW + bad, test=TEST_FILE)
                self.assertEqual(
                    failures, ["THEOREM_MAP.md:6: table line is not a row `| <id> | <test> | <anchor> |`"], f"{bad!r}"
                )

    def test_missing_table_header_fails(self) -> None:
        failures = self.run_case(lean=None, row=None, test=None, head="# THEOREM_MAP\n")
        self.assertEqual(failures, ["THEOREM_MAP.md: no `| Lean id` table header"])

    def main_code(self, **kw: object) -> int:
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(tmp)
            build(root, **kw)
            return ctm.main(["check_theorem_map.py", str(root)])

    def test_main_returns_1_on_a_failure(self) -> None:
        code = self.main_code(lean=LEAN_FILE, row=None, test=None)
        self.assertEqual(code, 1, f"main returned {code} on an uncovered theorem")

    def test_main_returns_0_on_a_clean_tree(self) -> None:
        code = self.main_code(lean=LEAN_FILE, row=ROW, test=TEST_FILE)
        self.assertEqual(code, 0, f"main returned {code} on a covered theorem")

    def test_main_prints_the_theorem_and_row_counts(self) -> None:
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out):
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW + "| mathlib:Foo.bar | — | — |\n", test=TEST_FILE)
            code = ctm.main(["check_theorem_map.py", str(root)])
        expected = "check_theorem_map: ok (1 theorem(s), 2 row(s))\n"
        self.assertEqual((code, out.getvalue()), (0, expected), f"expected {expected!r}, observed {out.getvalue()!r}")


if __name__ == "__main__":
    unittest.main()
