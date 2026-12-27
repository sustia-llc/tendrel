#!/usr/bin/env python3
"""Fixture tests for check_theorem_map.py: each case is a repo tree in a temp dir."""

from __future__ import annotations

import contextlib
import io
import os
import shutil
import sys
import tempfile
import tomllib
import unittest
from collections.abc import Callable
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_theorem_map as ctm  # noqa: E402
from test_lakefile_names import ascii_stdout, linked_lean, linked_script, tree_bytes, write_lakefile  # noqa: E402
from test_lakefile_names import denied as denied_path  # noqa: E402

REPO = Path(__file__).resolve().parent.parent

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
NEITHER = "no `[package]` table (root mode) and no `[workspace]` table (workspace mode)"
ROOT_STRAY = "holds a THEOREM_MAP tag outside the tests/formalization_lean/ folder of the repo root"
ROOT_CARGO = '[package]\nname = "r"\n'
ROOT_ROW = "| Sample.Scope.unique_as | tests/formalization_lean/sample_tests.rs::unique_as | — |\n"
NO_ROW = "`/// THEOREM_MAP: Sample.Scope.unique_as` has no row in THEOREM_MAP.md"
OTHER_FILE = "`/// THEOREM_MAP: Sample.Scope.unique_as` is in a file that its row, THEOREM_MAP.md:5, does not name"
LINKED = "crates/x/tests/formalization_lean"
LINK_REASONS = (
    ("dangling", "is a symlink whose target cannot be read (FileNotFoundError)"),
    ("loop", "is a symlink whose target cannot be read (OSError)"),
    ("file", "is a symlink to a file, and a witness folder is a folder"),
    ("denied", "is a symlink whose target cannot be read (PermissionError)"),
)
FACTS = "lean-bridge.toml"
FACTS_ONE = 'witness_forbidden_text = ["lane-y"]\n'
KEYS = "the keys are `witness_forbidden_text`, `stack_libraries` and `model_root`"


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
    Cargo.toml and `cargo` the text of the member's; `None` writes no such file. It writes the lakefile of
    `write_lakefile`, an empty
    `lean/Demo.lean` and, with `lean`, `lean/Demo/Sample.lean`. With `test`, it writes `sample_tests.rs`
    in the member's `tests/formalization_lean/` and, unless `others` has one, a `main.rs` declaring
    `mod sample_tests;`. Each name of `others` is a path under that folder."""
    (root / "THEOREM_MAP.md").write_text(head + (row or ""), encoding="utf-8")
    if workspace is not None:
        (root / "Cargo.toml").write_text(workspace, encoding="utf-8")
    (root / MEMBER).mkdir(parents=True)
    if cargo is not None:
        (root / MEMBER / "Cargo.toml").write_text(cargo, encoding="utf-8")
    (root / "lean").mkdir()
    write_lakefile(root)
    (root / "lean" / "Demo.lean").write_text("", encoding="utf-8")
    if lean is not None:
        d = root / "lean" / "Demo"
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


def linked_witness_failures(root: Path, witness: str, other: Path) -> tuple[list[str], list[str]]:
    """Moves the folder `witness` of the repo tree `root` into the folder `other`, puts a symlink to it at its
    old path, and returns the failures of `ctm.check(root)`, with the path of the root and a `/` cut from
    each, and the names of the files under `other` that `Path.read_text` or `Path.read_bytes` reads in that
    run."""
    target = other.resolve() / "target"
    shutil.move(root / witness, target)
    os.symlink(target, root / witness, target_is_directory=True)
    reads: list[str] = []

    def recorded(real: Callable[..., object]) -> Callable[..., object]:
        def read(self: Path, *args: object, **kw: object) -> object:
            if target in self.resolve().parents:
                reads.append(self.name)
            return real(self, *args, **kw)

        return read

    with (
        mock.patch.object(Path, "read_text", recorded(Path.read_text)),
        mock.patch.object(Path, "read_bytes", recorded(Path.read_bytes)),
    ):
        failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
    return failures, reads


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
            shutil.rmtree(root / "lean")
            failures = ctm.check(root)
            expected = [f"{root / 'lean'}: not a directory"]
        self.assertEqual(failures, expected, f"no lean/: expected {expected}, observed {failures}")

    def test_library_with_no_file_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "Demo.lean").unlink()
            (root / "lean" / "DemoTest").mkdir()
            (root / "lean" / "DemoTest" / "A.lean").write_text("", encoding="utf-8")
            failures = ctm.check(root)
            expected = [f"{root / 'lean'}: no library file (`Demo.lean` or a `.lean` file under `Demo/`)"]
        self.assertEqual(failures, expected, f"empty library: expected {expected}, observed {failures}")

    def test_library_file_ending_inside_a_comment_fails(self) -> None:
        failures = self.run_case(lean=LEAN_FILE + "/- open\n", row=None, test=None)
        got = [f.partition("/lean/")[2] for f in failures]
        expected = ["Demo/Sample.lean:6: ends inside a block comment"]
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
            d = Path(tmp) / "Demo"
            d.mkdir()
            (d / "X.lean").write_bytes(lean.encode("utf-8"))
            decls, failures = ctm.lean_decls([d / "X.lean"])
        self.assertEqual(failures, [], f"{lean!r}: expected no failure, observed {failures}")
        return decls

    def names_in(self, lean: str) -> list[str]:
        return [x.qualified for x in self.decls_in(lean)]

    def test_public_section_end_keeps_namespace(self) -> None:
        for header in ("public section", "@[expose] public section", "public noncomputable section"):
            with self.subTest(header=header):
                lean = f"namespace Demo\n{header}\ntheorem t1 : True := trivial\nend\ntheorem t2 : True := trivial\nend Demo\n"
                names = self.names_in(lean)
                self.assertEqual(names, ["Demo.t1", "Demo.t2"], f"header {header!r} gave {names}")

    def test_meta_section_end_keeps_namespace(self) -> None:
        for header in (
            "meta section",
            "public meta section",
            "noncomputable meta section",
            "@[expose] public noncomputable meta section",
        ):
            with self.subTest(header=header):
                lean = f"namespace Demo\n{header}\ndef d : Nat := 0\nend\ntheorem t : True := trivial\nend Demo\n"
                names = self.names_in(lean)
                self.assertEqual(names, ["Demo.t"], f"header {header!r}: expected ['Demo.t'], observed {names}")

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
        lean = "namespace Demo\npublic theorem a : True := trivial\nprivate theorem b : True := trivial\n@[simp] public theorem c : True := trivial\nend Demo\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Demo.a", "Demo.b", "Demo.c"], f"got {names}")

    def test_open_in_and_set_option_in_prefixes_detected(self) -> None:
        lean = "namespace Demo\nopen Nat in theorem a : True := trivial\nset_option maxHeartbeats 0 in\ntheorem b : True := trivial\nend Demo\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Demo.a", "Demo.b"], f"got {names}")

    def test_guillemet_name_unquoted(self) -> None:
        names = self.names_in("namespace Demo\ntheorem «odd name» : True := trivial\nend Demo\n")
        self.assertEqual(names, ["Demo.odd name"], f"got {names}")

    def test_opt_out_across_docstring_and_multiline_attribute(self) -> None:
        lean = "namespace Demo\n-- WITNESS: none (helper)\n/-- Doc. -/\n@[simp,\n  reducible]\ntheorem h : True := trivial\n\ntheorem k : True := trivial\nend Demo\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Demo.h", True), ("Demo.k", False)], f"got {got}")

    def test_opt_out_does_not_leak_past_code_ending_in_bracket(self) -> None:
        lean = "namespace Demo\n-- WITNESS: none (r)\ntheorem a : True ∧ True := by simp [and_self]\n\ntheorem b : True := trivial\nend Demo\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Demo.a", True), ("Demo.b", False)], f"got {got}")

    def test_opt_out_does_not_leak_past_inline_attribute_declaration(self) -> None:
        lean = "namespace Demo\n-- WITNESS: none (r)\n@[simp] theorem a : True := by simp [h]\ntheorem b : True := trivial\nend Demo\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Demo.a", True), ("Demo.b", False)], f"got {got}")

    def test_opt_out_does_not_leak_past_multiline_proof_ending_in_comma(self) -> None:
        lean = "namespace Demo\n-- WITNESS: none (r)\ntheorem a : True := by simp [foo,\n    bar]\ntheorem b : True := trivial\nend Demo\n"
        got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
        self.assertEqual(got, [("Demo.a", True), ("Demo.b", False)], f"got {got}")

    def test_library_decls_include_root_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp)
            (lean / "Demo.lean").write_text("theorem Demo.rootThm : True := trivial\n", encoding="utf-8")
            (lean / "Demo").mkdir()
            (lean / "Demo" / "A.lean").write_text("theorem Demo.a : True := trivial\n", encoding="utf-8")
            decls, failures = ctm.library_decls(lean, "Demo")
        names = [x.qualified for x in decls]
        self.assertEqual((names, failures), (["Demo.rootThm", "Demo.a"], []), f"got {(names, failures)}")

    def test_root_file_theorem_needs_row(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "Demo.lean").write_text("theorem Demo.rootThm : True := trivial\n", encoding="utf-8")
            failures = ctm.check(root)
        self.assertEqual(len(failures), 1, failures)
        self.assertIn("Demo.rootThm", failures[0])

    def test_comment_text_is_not_scanned(self) -> None:
        lean = "/-!\ntheorem fake : False\nnamespace Bogus\n-/\nnamespace Demo\n-- theorem alsoFake : False\ntheorem real : True := trivial\nend Demo\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Demo.real"], f"got {names}")

    def test_mutual_end_keeps_namespace(self) -> None:
        lean = "namespace Demo\nmutual\ntheorem a : True := trivial\ntheorem b : True := trivial\nend\ntheorem c : True := trivial\nend Demo\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Demo.a", "Demo.b", "Demo.c"], f"got {names}")

    def test_root_prefix_drops_namespace(self) -> None:
        names = self.names_in("namespace Demo\ntheorem _root_.Foo.bar : True := trivial\nend Demo\n")
        self.assertEqual(names, ["Foo.bar"], f"got {names}")

    def test_nonrec_and_partial_modifiers_detected(self) -> None:
        lean = "namespace Demo\nnonrec theorem a : True := trivial\n@[simp] private nonrec theorem b : True := trivial\nend Demo\n"
        names = self.names_in(lean)
        self.assertEqual(names, ["Demo.a", "Demo.b"], f"got {names}")

    def test_opt_out_still_read_from_raw_comment(self) -> None:
        lean = "namespace Demo\n-- WITNESS: none (helper)\ntheorem h : True := trivial\nend Demo\n"
        self.assertEqual([(x.qualified, x.opted_out) for x in self.decls_in(lean)], [("Demo.h", True)])

    def test_declaration_that_does_not_start_its_line_is_scanned(self) -> None:
        for lean, expected in (
            ("def x : Nat := 1 theorem a : True := trivial\n", [("a", 1)]),
            ("omit [Inhabited Nat] in theorem a : True := trivial\n", [("a", 1)]),
            ("include h in theorem a : True := trivial\n", [("a", 1)]),
            ("variable (n : Nat) in theorem a : True := trivial\n", [("a", 1)]),
            ("attribute [local simp] Nat.add_zero in lemma a : True := trivial\n", [("a", 1)]),
            ("universe u in theorem a : True := trivial\n", [("a", 1)]),
            ("namespace N theorem a : True := trivial\nend N\ntheorem b : True := trivial\n", [("N.a", 1), ("b", 3)]),
            ("@[simp,\n  reducible] lemma a : True := trivial\n", [("a", 2)]),
            ("theorem a : True := trivial theorem b : True := trivial\n", [("a", 1), ("b", 1)]),
            ("private theorem\n\n\n\n  a : True := trivial\n", [("a", 1)]),
        ):
            with self.subTest(lean=lean):
                got = [(x.qualified, x.line) for x in self.decls_in(lean)]
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_keyword_text_that_is_not_a_declaration_is_not_scanned(self) -> None:
        for lean in (
            "def a : Lean.Name := `theorem b\n",
            "def a := Foo.theorem b\n",
            "def «theorem b» := 1\n",
            "macro_rules | `(theorem $n) => `(def $n)\n",
            "def lemma := 1\n",
        ):
            with self.subTest(lean=lean):
                got = self.names_in(lean)
                self.assertEqual(got, [], f"{lean!r}: expected [], observed {got}")

    def test_scope_word_with_a_command_after_it_on_its_line_opens_or_closes_its_scope(self) -> None:
        t = " : True := trivial"
        for lean, expected in (
            (f"namespace N\ntheorem a{t}\nend N theorem b{t}\n", [("N.a", 2), ("b", 3)]),
            (f"namespace N\nend theorem b{t}\n", [("b", 2)]),
            (f"namespace N\nsection theorem a{t}\nend\ntheorem b{t}\nend N\ntheorem c{t}\n", [("N.a", 2), ("N.b", 4), ("c", 6)]),
            (f"namespace S\nsection S theorem a{t}\nend S\ntheorem b{t}\nend S\ntheorem c{t}\n", [("S.a", 2), ("S.b", 4), ("c", 6)]),
            (f"namespace N\nmutual theorem a{t}\nend\ntheorem b{t}\nend N\ntheorem c{t}\n", [("N.a", 2), ("N.b", 4), ("c", 6)]),
            (f"namespace A\nnamespace B\nend end theorem c{t}\n", [("c", 3)]),
            (f"namespace N\nend def x := 1\ntheorem b{t}\n", [("b", 3)]),
            (f"namespace A.B\nend A.B lemma c{t}\n", [("c", 2)]),
            (f"namespace N\nsection S open Nat in theorem a{t}\nend S\nend N @[simp] private theorem b{t}\n", [("N.a", 2), ("b", 4)]),
        ):
            with self.subTest(lean=lean):
                got = [(x.qualified, x.line) for x in self.decls_in(lean)]
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_scope_word_after_a_command_on_its_line_opens_or_closes_its_scope(self) -> None:
        t = " : True := trivial"
        for lean, expected in (
            (f"namespace N\ntheorem a{t} end N\ntheorem b{t}\n", [("N.a", 2), ("b", 3)]),
            (f"theorem a{t} namespace N\ntheorem b{t}\nend N\n", [("a", 1), ("N.b", 2)]),
            (f"namespace N\ndef x := 1 section\nend\ntheorem b{t}\nend N\ntheorem c{t}\n", [("N.b", 4), ("c", 6)]),
            (f"namespace N\ndef x := 1 mutual\nend\ntheorem b{t}\nend N\ntheorem c{t}\n", [("N.b", 4), ("c", 6)]),
        ):
            with self.subTest(lean=lean):
                got = [(x.qualified, x.line) for x in self.decls_in(lean)]
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_scope_name_is_a_lean_name_on_the_line_of_its_word(self) -> None:
        t = " : True := trivial"
        for lean, expected in (
            (f"namespace «odd ns»\ntheorem a{t}\nend «odd ns»\ntheorem b{t}\n", ["odd ns.a", "b"]),
            (f"namespace «a.b».C\ntheorem a{t}\nend C\ntheorem b{t}\nend «a.b»\ntheorem c{t}\n", ["a.b.C.a", "a.b.b", "c"]),
            (f"namespace «N»\ntheorem a{t}\nend N\ntheorem b{t}\n", ["N.a", "b"]),
            (f"namespace N\ntheorem a{t}\nend «N»\ntheorem b{t}\n", ["N.a", "b"]),
            (f"namespace N\nsection\nS\nend S\nend\ntheorem a{t}\n", ["N.a"]),
            (f"namespace N\nnamespace A\nend\nN\ntheorem a{t}\n", ["N.a"]),
            (f"namespace N\nsection «s t»\nend\ntheorem a{t}\nend N\ntheorem b{t}\n", ["N.a", "b"]),
            (f"namespace N\nsection «s t»\nend «s t»\ntheorem a{t}\nend N\ntheorem b{t}\n", ["N.a", "b"]),
        ):
            with self.subTest(lean=lean):
                got = self.names_in(lean)
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def scan_in(self, lean: str) -> tuple[list[tuple[str, int]], list[str]]:
        """The (name, line) pairs of the declarations and the failures of `lean_decls` over one file that
        holds `lean`, with the path of the file replaced by `X.lean`."""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "X.lean"
            path.write_bytes(lean.encode("utf-8"))
            decls, failures = ctm.lean_decls([path])
        return [(x.qualified, x.line) for x in decls], [f.replace(str(path), "X.lean") for f in failures]

    def test_keyword_that_starts_no_command_is_not_a_declaration(self) -> None:
        t = " : True := trivial"
        for lean, expected in (
            (f'macro "mk" : command => `(theorem foo{t})\n', []),
            (f'macro "mk" : command => `(theorem foo (h : (1 = 1)) (l : [x] = {{y}}){t})\ntheorem real{t}\n', [("real", 2)]),
            (f'macro "mk" : command => `(\n  theorem foo{t})\ntheorem real{t}\n', [("real", 3)]),
            ("def u := (lemma y)\n", []),
            ("def u := [lemma y]\n", []),
            ("def u := {lemma y}\n", []),
            ("def u := ⟨lemma y⟩\n", []),
            ("def f := fun lemma h => h\n", []),
            ("def f := fun\n  lemma h => h\n", []),
            ("def f := λ lemma h => h\n", []),
            ("def p := ∀ lemma h, True\n", []),
            ("def p := ∃ lemma h, True\n", []),
            ("def p := let lemma h := 1; h\n", []),
            ("def p := by have lemma h := 1; exact h\n", []),
            ("def lemma (n : Nat) := n\n", []),
            ("abbrev lemma n := n\n", []),
            ("instance lemma n : Inhabited Nat := ⟨n⟩\n", []),
            ("opaque lemma n : Nat\n", []),
            ("structure lemma n where\n", []),
            ("class lemma n where\n", []),
            ("inductive lemma n where\n", []),
            ("def «my theorem x» := 1\n", []),
        ):
            with self.subTest(lean=lean):
                got = self.scan_in(lean)
                self.assertEqual(got, (expected, []), f"{lean!r}: expected {(expected, [])}, observed {got}")

    def test_lemma_is_not_the_name_of_a_declaration_or_of_a_scope(self) -> None:
        t = " : True := trivial"
        theorem = "`theorem` starts a command and no Lean name follows it"
        lemma = "`lemma` starts a command and no Lean name follows it"
        for lean, expected in (
            (f"theorem lemma h{t}\n", ([("h", 1)], [f"X.lean:1: {theorem}"])),
            (f"lemma lemma h{t}\n", ([("h", 1)], [f"X.lean:1: {lemma}"])),
            ("theorem lemma\n", ([],[f"X.lean:1: {theorem}", f"X.lean:1: {lemma}"])),
            (f"namespace lemma\ntheorem a{t}\nend\n", ([("a", 2)], [f"X.lean:1: {lemma}"])),
            (f"namespace lemma x{t}\ntheorem a{t}\n", ([("x", 1), ("a", 2)], [])),
            (
                f"namespace N\nsection lemma\nend lemma\ntheorem a{t}\nend N\ntheorem b{t}\n",
                ([("N.a", 4), ("b", 6)], [f"X.lean:2: {lemma}", f"X.lean:3: {lemma}"]),
            ),
        ):
            with self.subTest(lean=lean):
                got = self.scan_in(lean)
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_keyword_after_a_closed_bracket_or_a_lone_closing_bracket_is_a_declaration(self) -> None:
        t = " : True := trivial"
        for lean, expected in (
            (f"def u := (f (g x)) [y] {{z}} ⟨w⟩\ntheorem a{t}\n", [("a", 2)]),
            (f"def u := 1 )\ntheorem a{t}\n", [("a", 2)]),
            (f"def «(» := 1\ntheorem a{t}\n", [("a", 2)]),
            (f"def x := Fun.fun theorem a{t}\n", [("a", 1)]),
            (f"def x := `fun theorem a{t}\n", [("a", 1)]),
            (f"def x := «fun» theorem a{t}\n", [("a", 1)]),
            (f"def x := refun theorem a{t}\n", [("a", 1)]),
        ):
            with self.subTest(lean=lean):
                got = self.scan_in(lean)
                self.assertEqual(got, (expected, []), f"{lean!r}: expected {(expected, [])}, observed {got}")

    def test_declaration_name_starts_with_any_lean_identifier_character(self) -> None:
        t = " : True := trivial"
        for name in ("αβ", "ℓ_bound", "Érdős", "𝒜_thm", "N.φ'", "h₁!?", "_x", "«π ≤ 4».ε", "x₁.yᵢ"):
            with self.subTest(name=name):
                got = self.scan_in(f"theorem {name}{t}\nlemma {name}2{t}\n")
                flat = name.replace("«", "").replace("»", "")
                expected = ([(flat, 1), (f"{flat}2", 2)], [])
                self.assertEqual(got, expected, f"{name!r}: expected {expected}, observed {got}")

    def test_keyword_at_a_command_start_with_no_name_after_it_is_one_failure(self) -> None:
        t = " : True := trivial"
        for word in ("theorem", "lemma"):
            line = f"`{word}` starts a command and no Lean name follows it"
            for lean, expected in (
                (f"{word} λx{t}\n", ([], [f"X.lean:1: {line}"])),
                (f"{word} ×a{t}\n", ([], [f"X.lean:1: {line}"])),
                (f"{word} Жa{t}\n", ([], [f"X.lean:1: {line}"])),
                (f"{word} ∑x{t}\n", ([], [f"X.lean:1: {line}"])),
                (f"{word} 1a{t}\n", ([], [f"X.lean:1: {line}"])),
                (f"{word}\n", ([], [f"X.lean:1: {line}"])),
                (f"{word}", ([], [f"X.lean:1: {line}"])),
                (f"theorem a{t}\n\n@[simp] {word} : True := trivial\ntheorem b{t}\n", ([("a", 1), ("b", 4)], [f"X.lean:3: {line}"])),
                (f"-- WITNESS: none (r)\n{word} := 1\n", ([], [f"X.lean:2: {line}"])),
            ):
                with self.subTest(lean=lean):
                    got = self.scan_in(lean)
                    self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_keyword_with_the_word_theorem_after_it_is_one_failure_and_that_word_is_scanned(self) -> None:
        t = " : True := trivial"
        line = "X.lean:1: `lemma` starts a command and no Lean name follows it"
        for lean, expected in (
            (f"theorem a : True := lemma\n\ntheorem b{t}\n", ([("a", 1), ("b", 3)], [line])),
            (f"lemma theorem h{t}\n", ([("h", 1)], [line])),
        ):
            with self.subTest(lean=lean):
                got = self.scan_in(lean)
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_keyword_with_no_name_after_it_fails_the_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE + "theorem ∑x : True := trivial\n", row=ROW, test=TEST_FILE)
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["lean/Demo/Sample.lean:6: `theorem` starts a command and no Lean name follows it"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    KEYWORDS = (
        "theorem def abbrev instance example axiom opaque structure class inductive namespace section end "
        "mutual open export variable universe private protected public noncomputable unsafe partial nonrec meta "
        "scoped local attribute set_option omit include in deriving macro macro_rules syntax notation infix infixl "
        "infixr prefix postfix elab elab_rules declare_syntax_cat initialize builtin_initialize import module"
    ).split()

    def test_keyword_of_the_next_line_is_not_the_name_of_a_declaration(self) -> None:
        t = " : True := trivial"
        for word in ("theorem", "lemma"):
            line = f"X.lean:1: `{word}` starts a command and no Lean name follows it"
            for lean, expected in (
                (f"declare_syntax_cat {word}\ndef x := 1\n", ([], [line])),
                (f"declare_syntax_cat {word}\n\ndef x := 1\ntheorem a{t}\n", ([("a", 4)], [line])),
                (f"declare_syntax_cat {word}\nnamespace N\ntheorem a{t}\nend N\n", ([("N.a", 3)], [line])),
            ):
                with self.subTest(lean=lean):
                    got = self.scan_in(lean)
                    self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_no_keyword_is_the_name_of_a_declaration(self) -> None:
        line = "X.lean:1: `lemma` starts a command and no Lean name follows it"
        for keyword in self.KEYWORDS:
            if keyword == "theorem":
                continue
            with self.subTest(keyword=keyword):
                got = self.scan_in(f"lemma\n{keyword} x := 1\n")
                self.assertEqual(got, ([], [line]), f"{keyword!r}: expected {([], [line])}, observed {got}")

    def test_no_keyword_is_the_name_of_a_namespace(self) -> None:
        t = " : True := trivial"
        for keyword in self.KEYWORDS:
            if keyword in ("theorem", "namespace"):
                continue
            with self.subTest(keyword=keyword):
                got = self.scan_in(f"namespace {keyword} x\ntheorem a{t}\n")
                self.assertEqual(got, ([("a", 2)], []), f"{keyword!r}: expected {([('a', 2)], [])}, observed {got}")
        for lean, expected in (
            (f"namespace namespace N\ntheorem a{t}\n", ([("N.a", 2)], [])),
            (f"namespace theorem a{t}\n", ([("a", 1)], [])),
            (f"namespace end theorem a{t}\n", ([("a", 1)], [])),
            (f"namespace N.end\ntheorem a{t}\n", ([("N.end.a", 2)], [])),
            (f"namespace «end»\ntheorem a{t}\n", ([("end.a", 2)], [])),
        ):
            with self.subTest(lean=lean):
                got = self.scan_in(lean)
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_file_that_ends_with_a_bracket_open_is_one_failure_with_the_declarations_before_it(self) -> None:
        t = " : True := trivial"
        for bracket in "([{⟨":
            line = f"ends inside a bracket `{bracket}` with no closing bracket"
            for lean, expected in (
                (f"theorem a{t}\ndef f : Nat := {bracket}1\n\ntheorem b{t}\n", ([("a", 1)], [f"X.lean:2: {line}"])),
                (f"def f : Nat := {bracket}1\ntheorem b{t}\n", ([], [f"X.lean:1: {line}"])),
                (f"theorem a{t}\n\n\ndef f := (1) {bracket}2 [3\ntheorem b{t}\n", ([("a", 1)], [f"X.lean:4: {line}"])),
            ):
                with self.subTest(lean=lean):
                    got = self.scan_in(lean)
                    self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_bracket_line_follows_the_other_failure_lines_of_its_file(self) -> None:
        got = self.scan_in("lemma\n\ndef f := [1\n")
        expected = (
            [],
            [
                "X.lean:1: `lemma` starts a command and no Lean name follows it",
                "X.lean:3: ends inside a bracket `[` with no closing bracket",
            ],
        )
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_file_that_ends_inside_a_comment_gives_no_line_for_a_bracket(self) -> None:
        got = self.scan_in("theorem a : True := trivial\ndef f := (1\n/- open\n")
        expected = ([], ["X.lean:3: ends inside a block comment"])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_library_file_that_ends_with_a_bracket_open_fails_the_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = LEAN_FILE + "def f : Nat := (1\n\ntheorem late : True := trivial\naxiom bad : False\n"
            build(root, lean=lean, row=ROW, test=TEST_FILE)
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
            code, out, _ = main_output(["check_theorem_map.py", str(root)])
        line = "lean/Demo/Sample.lean:6: ends inside a bracket `(` with no closing bracket"
        self.assertEqual(failures, [line], f"expected {[line]}, observed {failures}")
        got = (code, out.replace(f"{root}/", ""))
        expected = (1, f"{line}\ncheck_theorem_map: 1 failure(s)\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_test_table_with_no_path_has_the_flat_file_of_its_name_as_its_root(self) -> None:
        flat = '#[path = "formalization_lean/sample_tests.rs"]\nmod sample_tests;\n'
        cargo = CARGO + 'autotests = false\n\n[[test]]\nname = "fl"\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE, cargo=cargo)
            (root / MEMBER / "tests" / "formalization_lean" / "main.rs").unlink()
            write_tree(root, {"crates/x/tests/fl.rs": flat})
            failures = ctm.check(root)
            self.assertEqual(failures, [], f"flat root alone: expected [], observed {failures}")
            write_tree(root, {"crates/x/tests/fl/main.rs": "// no module\n"})
            failures = ctm.check(root)
            self.assertEqual(failures, [], f"flat root beside fl/main.rs: expected [], observed {failures}")
            (root / MEMBER / "tests" / "fl.rs").unlink()
            failures = [f.rsplit("/", 1)[-1] for f in ctm.check(root)]
        expected = [
            "Cargo.toml: autotests = false and no [[test]] table holds the THEOREM_MAP witnesses",
            f"sample_tests.rs: {UNREACHED}",
        ]
        self.assertEqual(failures, expected, f"fl/main.rs alone: expected {expected}, observed {failures}")

    def test_map_lines_are_the_texts_between_newline_characters(self) -> None:
        table = "| A.a | t.rs::a | Thm.\x0c1 |\n| A.b | t.rs::b | x y\x85z\rw |\r\n| not a row\n| A.c | t.rs::c | \x1c |\n"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "THEOREM_MAP.md"
            path.write_bytes((MAP_HEAD + table).encode("utf-8"))
            got = ctm.map_rows(path)
        expected = (
            {"A.a": ("t.rs::a", 5), "A.b": ("t.rs::b", 6), "A.c": ("t.rs::c", 8)},
            ["THEOREM_MAP.md:7: table line is not a row `| <id> | <test> | <anchor> |`"],
        )
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_witness_lines_are_the_texts_between_newline_characters(self) -> None:
        marks = "// a\x0cb c\x85d\x1ce\n"
        self.assert_misplaced(marks + TAG + "fn unique_as() {}\n", [2], "tag after a line with other line marks")
        self.assert_forbidden_text(["sample_tests.rs:2"], test=marks + "// cfg\n" + TEST_FILE)
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=marks + TEST_FILE.replace("\n", "\r\n"))
        self.assertEqual(failures, [], f"placed tag after such a line, `\\r\\n` line ends: expected [], observed {failures}")
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "t.rs").write_bytes((marks + TEST_FILE).encode("utf-8"))
            tags, _, failures = ctm.tagged_tests(folder)
            got = (tags, failures)
            expected = ({"Sample.Scope.unique_as": [(folder / "t.rs", "unique_as", 2)]}, [])
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_rust_line_indices_count_newline_characters_only(self) -> None:
        got = sorted(ctm.inert_lines("/* a\x0cb\n*/\nfn a() {}\n"))
        self.assertEqual(got, [1], f"inert_lines: expected [1], observed {got}")
        got = ctm.line_attributes("fn a() {}\x0c#[ignore]\nfn b() {}\n")
        expected = (["#[ignore]"], [[0], [], []], [False, False, True])
        self.assertEqual(got, expected, f"line_attributes: expected {expected}, observed {got}")
        got = ctm.holds_tag("x\x0c/// THEOREM_MAP: A.a\n#[test]\nfn a() {}\n")
        self.assertIs(got, False, f"holds_tag, tag text after a form feed in a line: expected False, observed {got}")
        got = ctm.line_starts("ab\x0cc\n\nd\r\ne")
        self.assertEqual(got, [5, 6, 9], f"line_starts: expected [5, 6, 9], observed {got}")

    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_nothing_behind_it_is_read(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None)
            shutil.rmtree(root / "lean")
            linked_lean(root, Path(other))
            with (
                mock.patch.object(ctm, "lean_decls", side_effect=AssertionError("a library file was read")),
                mock.patch.object(ctm.lakefile_names, "read", side_effect=AssertionError("the lakefile was read")),
            ):
                failures = ctm.check(root)
                code, out, _ = main_output(["check_theorem_map.py", str(root)])
            line = f"{root / 'lean'}: is a symlink to a folder, which the tag search does not follow"
        expected = ([line], 1, f"{line}\ncheck_theorem_map: 1 failure(s)\n")
        self.assertEqual((failures, code, out), expected, f"expected {expected!r}, observed {(failures, code, out)!r}")

    def test_opt_out_reaches_only_the_first_declaration_at_the_head_of_its_line(self) -> None:
        out = "-- WITNESS: none (r)\n"
        for lean, expected in (
            (out + "omit [Inhabited Nat] in theorem a : True := trivial\n", [("a", True)]),
            (out + "universe u in private theorem a : True := trivial\n", [("a", True)]),
            (out + "def x : Nat := 1 theorem a : True := trivial\n", [("a", False)]),
            (out + "theorem a : True := trivial theorem b : True := trivial\n", [("a", True), ("b", False)]),
            (out + "open A in theorem a : True := trivial open B in theorem b : True := trivial\n", [("a", True), ("b", False)]),
            (out + "namespace N open A in theorem a : True := trivial\nend N\n", [("N.a", False)]),
            (out + "namespace N theorem a : True := trivial\nend N\n", [("N.a", False)]),
            (out + "@[simp,\n  reducible] theorem a : True := trivial\n", [("a", False)]),
        ):
            with self.subTest(lean=lean):
                got = [(x.qualified, x.opted_out) for x in self.decls_in(lean)]
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_lines_are_the_texts_between_newline_characters(self) -> None:
        for lean, expected in (
            (
                "-- a\x0cb c\x85d\n-- WITNESS: none (r)\ntheorem a : True := trivial\ndef s := 1\x0c\ntheorem b : True := trivial\n",
                [("a", 3, True), ("b", 5, False)],
            ),
            ("-- a\rb\n-- WITNESS: none (r)\r\ntheorem a : True := trivial\r\n", [("a", 3, True)]),
            ("def s := 1\rtheorem a : True := trivial\n", [("a", 1, False)]),
        ):
            with self.subTest(lean=lean):
                got = [(x.qualified, x.line, x.opted_out) for x in self.decls_in(lean)]
                self.assertEqual(got, expected, f"{lean!r}: expected {expected}, observed {got}")

    def test_library_files_are_the_files_of_the_source_walk(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            lean = Path(tmp) / "lean"
            write_tree(
                lean,
                {
                    "Demo.lean": "",
                    "Demo/A.lean": "",
                    "Demo/Sub/B.lean": "",
                    "Demo/.lake/X.lean": "",
                    "Demo/odd.lean/C.lean": "",
                    "DemoTest/T.lean": "",
                    "Demolition.lean": "",
                    "lakefile.lean": "",
                },
            )
            write_tree(Path(other), {"L.lean": ""})
            os.symlink(other, lean / "Demo" / "linked", target_is_directory=True)
            files, unwalked = ctm.library_files(lean, "Demo")
            walked, walk_failures = ctm.lean_sources(lean)
            got = ([p.relative_to(lean).as_posix() for p in files], [(p.relative_to(lean).as_posix(), r) for p, r in unwalked])
            in_walk = (set(files) <= set(walked), unwalked == walk_failures)
        expected = (
            ["Demo.lean", "Demo/A.lean", "Demo/Sub/B.lean", "Demo/odd.lean/C.lean"],
            [("Demo/linked", "is a symlink to a folder, which the walk of lean/ does not follow")],
        )
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")
        self.assertEqual(in_walk, (True, True), f"library files in the walk, same failures: observed {in_walk}")

    def test_symlink_to_a_folder_under_lean_fails_once_and_is_not_followed(self) -> None:
        followed = "is a symlink to a folder, which the {} does not follow"
        for link, expected in (
            ("lean/Demo", [f"lean/Demo: {followed.format('tag search')}"]),
            ("lean/Demo/linked", [f"lean/Demo/linked: {followed.format('tag search')}"]),
            ("lean/Demo/.hidden/linked", [f"lean/Demo/.hidden/linked: {followed.format('walk of lean/')}"]),
            ("lean/Demo/.lake", []),
        ):
            with self.subTest(link=link), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
                root = Path(tmp)
                build(root, lean=None, row=None, test=None)
                write_tree(Path(other), {"Sample.lean": LEAN_FILE})
                (root / link).parent.mkdir(parents=True, exist_ok=True)
                os.symlink(other, root / link, target_is_directory=True)
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                self.assertEqual(failures, expected, f"symlink {link}: expected {expected}, observed {failures}")

    def test_library_with_no_file_and_a_walk_failure_gives_the_walk_failure_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "Demo.lean").unlink()
            write_tree(Path(other), {"Sample.lean": LEAN_FILE})
            (root / "lean" / ".hidden").mkdir()
            os.symlink(other, root / "lean" / ".hidden" / "Demo", target_is_directory=True)
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["lean/.hidden/Demo: is a symlink to a folder, which the walk of lean/ does not follow"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_folder_under_lean_that_cannot_be_listed_fails_once(self) -> None:
        """`os.scandir` is patched to raise `PermissionError` on the one folder of each row."""
        real = os.scandir
        for folder in ("lean/Demo/Locked", "lean/Demo/.locked"):
            with self.subTest(folder=folder), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE)
                write_tree(root, {f"{folder}/A.lean": "theorem behind : True := trivial\n"})
                denied = str(root / folder)

                def scandir(path: object = ".") -> object:
                    if str(path) == denied:
                        raise PermissionError(13, "Permission denied", denied)
                    return real(path)

                with mock.patch.object(ctm.os, "scandir", scandir):
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{folder}: cannot be read (PermissionError)"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_library_file_that_is_not_read_is_one_line_and_the_other_files_are_read(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=None, test=None)
            (root / "lean" / "Demo" / "Bad.lean").write_bytes(b"theorem bad : True := trivial\n\xff")
            os.symlink("missing.lean", root / "lean" / "Demo" / "Gone.lean")
            (root / "lean" / "Demo" / "Open.lean").write_text("theorem open_ : True := trivial\n/- open\n", encoding="utf-8")
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
            code, out, _ = main_output(["check_theorem_map.py", str(root)])
        expected = [
            "lean/Demo/Bad.lean: is not UTF-8",
            "lean/Demo/Gone.lean: cannot be read (FileNotFoundError)",
            "lean/Demo/Open.lean:2: ends inside a block comment",
            "lean/Demo/Sample.lean:3: `Sample.Scope.unique_as` has no THEOREM_MAP row and no `-- WITNESS: none (...)` opt-out",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        tail = out.splitlines()[-1:]
        self.assertEqual((code, tail), (1, ["check_theorem_map: 4 failure(s)"]), f"observed {(code, out)!r}")

    def test_theorem_map_that_is_not_read_is_one_line_and_the_other_files_are_read(self) -> None:
        """For the second row, `Path.read_bytes` is patched to raise `PermissionError` on THEOREM_MAP.md."""
        real = Path.read_bytes
        for denied, line in ((False, "THEOREM_MAP.md: is not UTF-8"), (True, "THEOREM_MAP.md: cannot be read (PermissionError)")):
            with self.subTest(denied=denied), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE)
                (root / "crates" / "x" / "src").mkdir()
                (root / "crates" / "x" / "src" / "bad.rs").write_bytes(b"\xff")
                map_path = root / "THEOREM_MAP.md"
                if not denied:
                    map_path.write_bytes(MAP_HEAD.encode("utf-8") + b"\xff")

                def read_bytes(self: Path) -> bytes:
                    if denied and self == map_path:
                        raise PermissionError(13, "Permission denied", str(self))
                    return real(self)

                with mock.patch.object(Path, "read_bytes", read_bytes):
                    rows, row_failures = ctm.map_rows(map_path)
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                got = (rows, [f.replace(f"{root}/", "") for f in row_failures], failures)
                expected = (None, [line], [line, "crates/x/src/bad.rs: is not UTF-8"])
                self.assertEqual(got, expected, f"expected {expected}, observed {got}")

    def test_tag_with_no_row_fails(self) -> None:
        other = "/// THEOREM_MAP: Sample.Scope.other\n#[test]\nfn other() {}\n"
        for test, lines in (
            (TEST_FILE + other, ["sample_tests.rs:4: `/// THEOREM_MAP: Sample.Scope.other` has no row in THEOREM_MAP.md"]),
            (
                TEST_FILE + other + other,
                [
                    "sample_tests.rs:4: `/// THEOREM_MAP: Sample.Scope.other` has no row in THEOREM_MAP.md",
                    "sample_tests.rs:7: `/// THEOREM_MAP: Sample.Scope.other` has no row in THEOREM_MAP.md",
                ],
            ),
            (
                TEST_FILE + other.replace("Sample.Scope.other", "mathlib:Foo.bar"),
                ["sample_tests.rs:4: `/// THEOREM_MAP: mathlib:Foo.bar` has no row in THEOREM_MAP.md"],
            ),
        ):
            with self.subTest(test=test):
                failures = self.run_case(lean=LEAN_FILE, row=ROW, test=test)
                got = [f.partition("/tests/formalization_lean/")[2] for f in failures]
                self.assertEqual(got, lines, f"expected {lines}, observed {failures}")

    def test_tag_of_a_mapped_id_in_a_file_that_its_row_does_not_name_fails(self) -> None:
        main = "mod sample_tests;\nmod more;\n"
        more = "\n" + TAG + "#[test]\nfn again() {}\n"
        failures = self.run_case(lean=LEAN_FILE, row=ROW, test=TEST_FILE, others={"main.rs": main, "more.rs": more})
        got = [f.partition("/tests/formalization_lean/")[2] for f in failures]
        expected = [f"more.rs:2: {OTHER_FILE}"]
        self.assertEqual(got, expected, f"expected {expected}, observed {failures}")

    def test_tag_of_a_mathlib_row_is_compared_with_a_test_column_of_the_form_only(self) -> None:
        main = "mod sample_tests;\nmod more;\n"
        more = "/// THEOREM_MAP: mathlib:Foo.bar\n#[test]\nfn bar() {}\n"
        named = "crates/x/tests/formalization_lean/sample_tests.rs::bar"
        other = "`/// THEOREM_MAP: mathlib:Foo.bar` is in a file that its row, THEOREM_MAP.md:6, does not name"
        for column, expected in (("—", []), (named, [f"more.rs:1: {other}"]), (named.replace("sample_tests", "more"), [])):
            with self.subTest(column=column):
                row = ROW + f"| mathlib:Foo.bar | {column} | — |\n"
                failures = self.run_case(lean=LEAN_FILE, row=row, test=TEST_FILE, others={"main.rs": main, "more.rs": more})
                got = [f.partition("/tests/formalization_lean/")[2] for f in failures]
                self.assertEqual(got, expected, f"column {column!r}: expected {expected}, observed {failures}")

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
            expected = [
                "THEOREM_MAP.md:5: `crates/y` is not a workspace member",
                f"{root / MEMBER / 'tests' / 'formalization_lean' / 'sample_tests.rs'}:1: {OTHER_FILE}",
            ]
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
            "lean/Demo/Sample.lean": LEAN_FILE.replace(" := trivial\n", " := trivial\ntheorem second : True := trivial\n"),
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
        expected = ["crates/z/Cargo.toml: missing", f"crates/z/tests/formalization_lean/main.rs:1: {OTHER_FILE}"]
        self.assertEqual(failures, expected, f"folder with no Cargo.toml: expected {expected}, observed {failures}")

    def test_row_of_one_member_does_not_read_the_tag_of_another(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/x", "crates/y"]\n'
        files = {
            "crates/y/Cargo.toml": LINTS + '[package]\nname = "y"\n',
            "crates/y/tests/formalization_lean/main.rs": WITNESS,
            "lean/Demo/Sample.lean": LEAN_FILE,
        }
        row = "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/main.rs::w | — |\n"
        failures = self.tree_failures(files, workspace=workspace, row=row)
        expected = [
            "THEOREM_MAP.md:5: `crates/x/tests/formalization_lean/main.rs` does not exist",
            f"crates/y/tests/formalization_lean/main.rs:1: {OTHER_FILE}",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_target_rules_are_read_from_the_cargo_toml_of_each_member(self) -> None:
        workspace = '[workspace]\nmembers = ["crates/x", "crates/y"]\n'
        gated = LINTS + '[package]\nname = "y"\n\n[[test]]\nname = "formalization_lean"\nrequired-features = ["f"]\n'
        files = {
            "crates/x/tests/formalization_lean/main.rs": WITNESS,
            "crates/y/Cargo.toml": gated,
            "crates/y/tests/formalization_lean/main.rs": WITNESS.replace("unique_as", "second"),
        }
        rows = (
            "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/main.rs::w | — |\n"
            "| Sample.Scope.second | crates/y/tests/formalization_lean/main.rs::w | — |\n"
        )
        failures = self.tree_failures(files, workspace=workspace, row=rows)
        expected = ["crates/y/Cargo.toml: [[test]] `formalization_lean` holds THEOREM_MAP witnesses and has required-features ['f']"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        files["crates/y/Cargo.toml"] = LINTS + '[package]\nname = "y"\nautotests = false\n'
        failures = self.tree_failures(files, workspace=workspace, row=rows)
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
            (None, "Cargo.toml: missing"),
            ('workspace = "x"\n', f"Cargo.toml: {NEITHER}"),
            (LINTS, f"Cargo.toml: {NEITHER}"),
            ('package = "x"\n', f"Cargo.toml: {NEITHER}"),
            ("", f"Cargo.toml: {NEITHER}"),
        ):
            with self.subTest(workspace=workspace):
                failures = self.tree_failures(witness, workspace=workspace)
                expected = [what, f"tests/formalization_lean/main.rs: {STRAY}"]
                self.assertEqual(failures, expected, f"root {workspace!r}: expected {expected}, observed {failures}")
        failures = self.tree_failures({}, workspace="[workspace\n")
        self.assertEqual(len(failures), 1, f"failures: {failures}")
        self.assertTrue(failures[0].startswith("Cargo.toml: not valid TOML: "), f"failures: {failures}")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None, workspace=CARGO)
            got = ctm.workspace_members(root)
            expected_members = ([], [f"{root / 'Cargo.toml'}: no `[workspace]` table"])
        self.assertEqual(got, expected_members, f"expected {expected_members}, observed {got}")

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

    def test_symlink_in_a_loop_below_a_search_fails_once_and_a_dangling_or_skipped_one_does_not(self) -> None:
        """Each row makes its symlinks, path → target, with no patch, in the tree of `build` with the files of
        the row, and gives the failures."""
        unexamined = "cannot be read (OSError)"
        witness = "crates/x/tests/formalization_lean"
        main = {f"{witness}/main.rs": ""}
        for links, files, expected in (
            ({"Loop": "Loop"}, {}, [f"Loop: {unexamined}"]),
            ({"docs/deep/Loop": "Loop"}, {}, [f"docs/deep/Loop: {unexamined}"]),
            ({"docs/A": "B", "docs/B": "A"}, {}, [f"docs/A: {unexamined}", f"docs/B: {unexamined}"]),
            ({f"{witness}/helpers": "helpers"}, main, [f"{witness}/helpers: {unexamined}"]),
            ({f"{witness}/deep/helpers": "helpers"}, main, [f"{witness}/deep/helpers: {unexamined}"]),
            ({f"{witness}/l.rs": "l.rs"}, {f"{witness}/main.rs": "mod l;\n"}, [f"{witness}/l.rs: {unexamined}"]),
            ({"lean/Loop": "Loop"}, {}, [f"lean/Loop: {unexamined}"]),
            ({"lean/Demo/Loop": "Loop"}, {}, [f"lean/Demo/Loop: {unexamined}"]),
            ({"lean/.hidden/Loop": "Loop"}, {}, [f"lean/.hidden/Loop: {unexamined}"]),
            ({"docs/Gone": "missing"}, {}, []),
            ({f"{witness}/Gone": "missing"}, main, []),
            ({".loop": ".loop"}, {}, []),
            ({"docs/.loop": ".loop"}, {}, []),
            ({"target": "target"}, {}, []),
            ({"lean/.lake": ".lake"}, {}, []),
            ({"docs/linked.rs": "../crates/x/src/w.rs"}, {"crates/x/src/w.rs": WITNESS}, [f"crates/x/src/w.rs: {STRAY}", f"docs/linked.rs: {STRAY}"]),
        ):
            with self.subTest(links=links), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                build(root, lean=None, row=None, test=None)
                write_tree(root, files)
                for link, target in links.items():
                    (root / link).parent.mkdir(parents=True, exist_ok=True)
                    os.symlink(target, root / link)
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                self.assertEqual(failures, expected, f"{links}: expected {expected}, observed {failures}")

    def test_name_that_a_search_lists_and_cannot_examine_is_one_line_and_is_not_read(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on `sub`, a symlink to a file, in the folder `docs`
        and then in the witness folder; then `os.lstat` on `w.rs`, a file with a tag, in each of the two."""
        witness = "crates/x/tests/formalization_lean"
        for folder, name, link in (("docs", "sub", False), (witness, "sub", False), ("docs", "w.rs", True), (witness, "w.rs", True)):
            with self.subTest(folder=folder, name=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                build(root, lean=None, row=None, test=None)
                write_tree(root, {f"{folder}/target.txt": "", f"{folder}/w.rs": WITNESS if link else ""})
                os.symlink("target.txt", root / folder / "sub")
                with denied_path(root / folder / name, link=link):
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{folder}/{name}: cannot be read (PermissionError)"]
                self.assertEqual(failures, expected, f"{folder}/{name}: expected {expected}, observed {failures}")

    def test_line_of_the_lakefile_is_added_beside_a_line_that_names_lean(self) -> None:
        """`os.scandir` is patched to raise `PermissionError` on the folder `lean`, which holds no lakefile."""
        real = os.scandir
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=None, test=None)
            (root / "lean" / "lakefile.lean").unlink()
            denied = str(root / "lean")

            def scandir(path: object = ".") -> object:
                if str(path) == denied:
                    raise PermissionError(13, "Permission denied", denied)
                return real(path)

            with mock.patch.object(ctm.os, "scandir", scandir):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["lean: cannot be read (PermissionError)", "lean/lakefile.lean: missing"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_lean_that_is_a_symlink_that_cannot_be_examined_is_one_line(self) -> None:
        """The first row makes `lean` a symlink to itself, with no patch. In the second, `lean` is a symlink to
        the file `notes.txt` and `os.stat` is patched to raise `PermissionError` on `lean`."""
        for target, closed, reason in (("lean", False, "cannot be read (OSError)"), ("notes.txt", True, "cannot be read (PermissionError)")):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                build(root, lean=None, row=None, test=None)
                shutil.rmtree(root / "lean")
                (root / "notes.txt").write_text("", encoding="utf-8")
                os.symlink(target, root / "lean")
                with denied_path(root / "lean") if closed else contextlib.nullcontext():
                    failures = ctm.check(root)
                    code, out, err = main_output(["check_theorem_map.py", str(root)])
                line = f"{root / 'lean'}: {reason}"
                expected = ([line], 1, f"{line}\ncheck_theorem_map: 1 failure(s)\n", "")
                got = (failures, code, out, err)
                self.assertEqual(got, expected, f"lean to {target}: expected {expected!r}, observed {got!r}")

    def test_lakefile_that_is_a_symlink_in_a_loop_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE)
            lakefile = root / "lean" / "lakefile.lean"
            lakefile.unlink()
            os.symlink("lakefile.lean", lakefile)
            failures = ctm.check(root)
            code, out, err = main_output(["check_theorem_map.py", str(root)])
        line = f"{lakefile}: cannot be read (OSError)"
        expected = ([line], 1, f"{line}\ncheck_theorem_map: 1 failure(s)\n", "")
        self.assertEqual((failures, code, out, err), expected, f"expected {expected!r}, observed {(failures, code, out, err)!r}")

    def test_lean_that_cannot_be_examined_keeps_its_line_beside_a_failure_of_another_path(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on the folder `lean`, and the Cargo.toml of the
        member holds no `[lints]` table."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None, cargo='[package]\nname = "x"\n')
            with denied_path(root / "lean"):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = [f"crates/x/{NO_LINTS}", "lean: cannot be read (PermissionError)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_lean_that_cannot_be_examined_keeps_its_line_beside_a_failure_whose_path_starts_with_its_text(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on the folder `lean`, and lean-bridge.toml, whose
        path starts with the text of the path of `lean`, holds an unknown key."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None)
            (root / FACTS).write_text("other = 1\n", encoding="utf-8")
            starts = str(root / FACTS).startswith(str(root / "lean"))
            with denied_path(root / "lean"):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        self.assertTrue(starts, f"expected the path of {FACTS} to start with the text of the path of lean")
        expected = [f"{FACTS}: unknown key `other`; {KEYS}", "lean: cannot be read (PermissionError)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_line_of_library_names_stays_beside_a_failure_whose_path_starts_with_the_text_of_its_subject(self) -> None:
        """In the first row the lakefile holds no line of `Demo`, and the file `lean/lakefile.lean.rs` holds a
        tag. In the second, `library_names` is patched to give a line of `lean`, and lean-bridge.toml holds an
        unknown key."""
        unfit = "lean/lakefile.lean: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"
        with self.subTest(subject="lean/lakefile.lean"), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None)
            write_tree(root, {"lean/lakefile.lean": "lean_lib «DemoTest»\n", "lean/lakefile.lean.rs": WITNESS})
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
            expected = [f"lean/lakefile.lean.rs: {STRAY}", unfit]
            self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        with self.subTest(subject="lean"), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None)
            (root / FACTS).write_text("other = 1\n", encoding="utf-8")
            line = f"{root / 'lean'}: not readable: Permission denied"
            with mock.patch.object(ctm.lakefile_names, "library_names", return_value=(None, line)):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
            expected = [f"{FACTS}: unknown key `other`; {KEYS}", "lean: not readable: Permission denied"]
            self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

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

    def test_folder_inside_a_witness_folder_that_cannot_be_listed_fails_once(self) -> None:
        """`os.scandir` is patched to raise `PermissionError` on the one folder `closed`, which is one level and
        then two levels below the witness folder."""
        real = os.scandir
        for below in ("closed", "deep/closed"):
            closed = f"crates/x/tests/formalization_lean/{below}"
            with self.subTest(below=below), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE, others={f"{below}/w.rs": WITNESS})
                denied = str(root / closed)

                def scandir(path: object = ".") -> object:
                    if str(path) == denied:
                        raise PermissionError(13, "Permission denied", denied)
                    return real(path)

                with mock.patch.object(ctm.os, "scandir", scandir):
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{closed}: cannot be read (PermissionError)"]
                self.assertEqual(failures, expected, f"{below}: expected {expected}, observed {failures}")

    def test_witness_folder_of_a_member_that_is_a_symlink_fails_once_and_no_file_behind_it_is_read(self) -> None:
        witness = "crates/x/tests/formalization_lean"
        gone = f"| Sample.Scope.gone | {witness}/gone.rs::gone | — |\n"
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW + gone, test=TEST_FILE, others={"stray.rs": "// cfg\n" + WITNESS})
            write_tree(root, {"crates/x/tests/other.rs": '#[path = "formalization_lean/sample_tests.rs"]\nmod t;\n'})
            failures, reads = linked_witness_failures(root, witness, Path(other))
        expected = [
            f"{witness}: is a symlink to a folder, which the tag search does not follow",
            f"THEOREM_MAP.md:5: `{witness}/sample_tests.rs` carries 0 `/// THEOREM_MAP: Sample.Scope.unique_as` tags; expected exactly 1",
            f"THEOREM_MAP.md:6: `{witness}/gone.rs` does not exist",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        self.assertEqual(reads, [], f"expected no read of a file behind the symlink, observed {reads}")

    def broken_witness_failures(
        self,
        kind: str,
        row: str | None = None,
        cargo: str = CARGO,
        files: dict[str, str] | None = None,
        link: str = LINKED,
    ) -> list[str]:
        """The failures of the tree of `build` with the row `row`, or no row, the member Cargo.toml `cargo`
        and each text of `files`, with no theorem, whose witness folder is a symlink of the kind `kind`:
        `dangling`, `loop` (to itself), `file` (to a file that holds a tag), `folder` or `denied`. For
        `denied`, `os.stat` is patched to raise `PermissionError` on each path below the folder that holds
        the target. With `link`, the symlink is at that path under the root in place of the witness folder.
        A `src/lib.rs` of the member holds a tag, so each run has one failure of another rule."""
        real = os.stat
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            closed = Path(other).resolve() / "closed"
            build(root, lean=None, row=row, test=None, cargo=cargo)
            write_tree(root, {"crates/x/src/lib.rs": WITNESS} | (files or {}))
            write_tree(closed, {"w/main.rs": WITNESS, "file": WITNESS})
            witness = root / link
            witness.parent.mkdir(exist_ok=True)
            targets = {"dangling": "missing", "loop": witness.name, "file": closed / "file", "denied": closed / "w"}
            os.symlink(targets.get(kind, closed / "w"), witness)

            def denied(path: object, *args: object, **kw: object) -> os.stat_result:
                if isinstance(path, (str, Path)) and kw.get("follow_symlinks", True):
                    if closed in Path(os.path.realpath(path)).parents:
                        raise PermissionError(13, "Permission denied", str(path))
                return real(path, *args, **kw)

            with mock.patch.object(os, "stat", denied if kind == "denied" else real):
                return [f.replace(f"{root}/", "") for f in ctm.check(root)]

    def test_witness_folder_that_is_a_symlink_to_no_folder_fails_once_and_the_other_failures_are_printed(self) -> None:
        table = CARGO + '\n[[test]]\nname = "formalization_lean"\n'
        for kind, reason in LINK_REASONS:
            for cargo in (CARGO, table):
                with self.subTest(kind=kind, cargo=cargo):
                    failures = self.broken_witness_failures(kind, cargo=cargo)
                    expected = [f"{LINKED}: {reason}", f"crates/x/src/lib.rs: {STRAY}"]
                    self.assertEqual(failures, expected, f"{kind}: expected {expected}, observed {failures}")

    def test_row_that_names_a_file_behind_a_symlink_to_no_folder_adds_one_line_to_the_line_of_the_symlink(self) -> None:
        for kind, reason in LINK_REASONS:
            with self.subTest(kind=kind):
                failures = self.broken_witness_failures(kind, row=f"| Sample.w | {LINKED}/main.rs::w | — |\n")
                unexamined = {"denied": "cannot be read (PermissionError)", "loop": "cannot be read (OSError)"}
                what = unexamined.get(kind, "does not exist")
                expected = [
                    f"{LINKED}: {reason}",
                    f"crates/x/src/lib.rs: {STRAY}",
                    f"THEOREM_MAP.md:5: `{LINKED}/main.rs` {what}",
                ]
                self.assertEqual(failures, expected, f"{kind}: expected {expected}, observed {failures}")

    def test_tests_folder_that_is_a_symlink_to_no_folder_fails_once_with_or_without_a_row_or_a_test_table(self) -> None:
        tests = "crates/x/tests"
        row = f"| Sample.w | {LINKED}/main.rs::w | — |\n"
        named = CARGO + '\n[[test]]\nname = "formalization_lean"\n'
        pathed = CARGO + '\n[[test]]\nname = "z"\npath = "tests/formalization_lean/main.rs"\n'
        missing, unexamined = "does not exist", "cannot be read (OSError)"
        for kind, lines, what in (
            ("dangling", [f"{tests}: is a symlink whose target cannot be read (FileNotFoundError)"], missing),
            ("loop", [f"{tests}: is a symlink whose target cannot be read (OSError)"], unexamined),
            ("file", [], missing),
            ("folder", [f"{tests}: is a symlink to a folder, which the tag search does not follow"], missing),
        ):
            for cargo in (CARGO, named, pathed):
                with self.subTest(kind=kind, cargo=cargo):
                    failures = self.broken_witness_failures(kind, cargo=cargo, link=tests)
                    expected = [*lines, f"crates/x/src/lib.rs: {STRAY}"]
                    self.assertEqual(failures, expected, f"{kind}: expected {expected}, observed {failures}")
            with self.subTest(kind=kind, row=row):
                failures = self.broken_witness_failures(kind, row=row, link=tests)
                expected = [*lines, f"crates/x/src/lib.rs: {STRAY}", f"THEOREM_MAP.md:5: `{LINKED}/main.rs` {what}"]
                self.assertEqual(failures, expected, f"{kind}: expected {expected}, observed {failures}")

    def test_path_that_cannot_be_examined_is_one_line_and_nothing_behind_it_is_read(self) -> None:
        """`os.stat`, or with `link` `os.lstat`, is patched to raise `PermissionError` on the one path of each
        row. The witness folder of its two rows holds a `main.rs` that is not UTF-8 and a file with a tag, and
        the folder `docs` and the folder `deep` hold a file with a tag."""
        star = '[workspace]\nmembers = ["crates/*"]\n'
        witness = "crates/x/tests/formalization_lean"
        for where, link, workspace, files in (
            ("Cargo.toml", False, WORKSPACE, {}),
            ("crates/x/Cargo.toml", False, WORKSPACE, {}),
            ("THEOREM_MAP.md", False, WORKSPACE, {}),
            ("lean", False, WORKSPACE, {}),
            ("lean", True, WORKSPACE, {}),
            ("docs", True, WORKSPACE, {"docs/w.rs": WITNESS}),
            (f"{witness}/deep", True, WORKSPACE, {f"{witness}/deep/w.rs": WITNESS}),
            (witness, True, WORKSPACE, {f"{witness}/w.rs": WITNESS}),
            (witness, False, WORKSPACE, {f"{witness}/w.rs": WITNESS}),
            ("crates", False, star, {}),
            ("crates/x", False, star, {}),
            ("crates/notes.d/Cargo.toml", False, star, {"crates/notes.d/Cargo.toml": CARGO}),
            ("crates/x/tests", False, WORKSPACE, {"crates/x/tests/notes.txt": ""}),
            ("crates/x/tests", True, WORKSPACE, {"crates/x/tests/notes.txt": ""}),
        ):
            with self.subTest(where=where, link=link), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                build(root, lean=None, row=None, test=None, workspace=workspace)
                write_tree(root, files)
                if where == witness:
                    (root / witness / "main.rs").write_bytes(b"\xff")
                unopened = AssertionError("the lakefile was read") if where == "lean" else None
                with (
                    denied_path(root / where, link=link),
                    mock.patch.object(ctm.lakefile_names, "read", side_effect=unopened, wraps=ctm.lakefile_names.read),
                ):
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                    code, out, err = main_output(["check_theorem_map.py", str(root)])
                expected = [f"{where}: cannot be read (PermissionError)"]
                self.assertEqual(failures, expected, f"{where}: expected {expected}, observed {failures}")
                printed = f"{root / where}: cannot be read (PermissionError)\ncheck_theorem_map: 1 failure(s)\n"
                self.assertEqual((code, out, err), (1, printed, ""), f"{where}: observed {(code, out, err)!r}")

    def test_tests_folder_that_cannot_be_examined_is_one_line_and_its_witness_folder_is_not_examined(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on the `tests` folder of the member and on its
        witness folder, which holds a file with a tag."""
        witness = "crates/x/tests/formalization_lean"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None)
            write_tree(root, {f"{witness}/w.rs": WITNESS})
            with denied_path(root / "crates/x/tests", link=True), denied_path(root / witness, link=True):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["crates/x/tests: cannot be read (PermissionError)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_folder_of_another_name_whose_cargo_toml_cannot_be_examined_is_one_line_and_no_member(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on the Cargo.toml of the folder `crates/notes.d`,
        whose witness folder holds a file with a tag."""
        tagged = "crates/notes.d/tests/formalization_lean/w.rs"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None, workspace='[workspace]\nmembers = ["crates/*"]\n')
            write_tree(root, {"crates/notes.d/Cargo.toml": CARGO, tagged: WITNESS})
            with denied_path(root / "crates/notes.d/Cargo.toml"):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["crates/notes.d/Cargo.toml: cannot be read (PermissionError)", f"{tagged}: {STRAY}"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_module_of_another_test_target_behind_a_symlink_that_cannot_be_examined_is_not_read(self) -> None:
        for source in ("mod formalization_lean { mod main; }\n", '#[path = "formalization_lean/main.rs"]\nmod b;\n'):
            with self.subTest(source=source):
                failures = self.broken_witness_failures("denied", files={"crates/x/tests/other.rs": source})
                reason = "is a symlink whose target cannot be read (PermissionError)"
                expected = [f"{LINKED}: {reason}", f"crates/x/src/lib.rs: {STRAY}"]
                self.assertEqual(failures, expected, f"{source!r}: expected {expected}, observed {failures}")

    def test_module_path_that_names_a_witness_folder_that_is_a_symlink_to_a_file_is_not_read(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None)
            write_tree(root, {"crates/x/tests/other.rs": '#[path = "formalization_lean"]\nmod b;\n'})
            target = Path(other).resolve() / "file"
            target.write_bytes(b"\xff")
            os.symlink(target, root / LINKED)
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = [f"{LINKED}: is a symlink to a file, and a witness folder is a folder"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_module_or_target_path_that_cannot_be_examined_fails_once(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on each path under the folder `closed`, which is
        outside the root. `OUT` stands for its path in the sources and in the expected lines."""
        real = os.stat
        denied_line, loop_line = "OUT/m.rs: cannot be read (PermissionError)", "{}: cannot be read (OSError)"
        table = '\n[[test]]\nname = "{}"\npath = "OUT/m.rs"\n'
        module = '#[path = "OUT/m.rs"]\nmod b;\n'
        tests = "crates/x/tests"
        for what, files, cargo, link, expected in (
            ("module path", {f"{tests}/other.rs": module}, CARGO, None, [denied_line]),
            ("target path", {}, CARGO + table.format("z"), None, [denied_line]),
            ("two targets and a module", {f"{tests}/other.rs": module}, CARGO + table.format("z") + table.format("y"), None, [denied_line]),
            ("module in a linked folder", {f"{tests}/other.rs": "mod a { mod m; }\n"}, CARGO, "a", [f"{tests}/a: {ctm.SYMLINKED}", denied_line]),
            ("loop as a module path", {f"{tests}/other.rs": '#[path = "l"]\nmod b;\n'}, CARGO, "l", [loop_line.format(f"{tests}/l")]),
            ("loop as a module", {f"{tests}/deep/main.rs": "mod l;\n"}, CARGO, "deep/l.rs", [loop_line.format(f"{tests}/deep/l.rs")]),
            ("loop as a target", {}, CARGO, "l.rs", [loop_line.format(f"{tests}/l.rs")]),
            ("loop as a named target", {}, CARGO + '\n[[test]]\nname = "l"\n', "l.rs", [loop_line.format(f"{tests}/l.rs")]),
            ("loop as the folder of a named target", {}, CARGO + '\n[[test]]\nname = "l"\n', "l", [loop_line.format(f"{tests}/l/main.rs"), loop_line.format(f"{tests}/l")]),
            ("loop as a target path", {}, CARGO + '\n[[test]]\nname = "z"\npath = "tests/l"\n', "l", [loop_line.format(f"{tests}/l")]),
            ("path that does not exist", {f"{tests}/other.rs": '#[path = "gone.rs"]\nmod b;\n#[path = "other.rs/c.rs"]\nmod c;\n'}, CARGO, None, []),
        ):
            with self.subTest(what=what), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
                root = Path(tmp).resolve()
                closed = Path(other).resolve() / "closed"
                write_tree(closed, {"m.rs": ""})
                build(root, lean=None, row=None, test=None, cargo=cargo.replace("OUT", str(closed)))
                write_tree(root, {name: text.replace("OUT", str(closed)) for name, text in files.items()})
                if link is not None:
                    (root / tests / link).parent.mkdir(parents=True, exist_ok=True)
                    os.symlink(closed if link == "a" else Path(link).name, root / tests / link)

                def denied(path: object, *args: object, **kw: object) -> os.stat_result:
                    if isinstance(path, (str, Path)) and kw.get("follow_symlinks", True):
                        if closed in Path(os.path.realpath(path)).parents:
                            raise PermissionError(13, "Permission denied", str(path))
                    return real(path, *args, **kw)

                with mock.patch.object(os, "stat", denied):
                    failures = [f.replace(f"{root}/", "").replace(str(closed), "OUT") for f in ctm.check(root)]
                self.assertEqual(sorted(failures), sorted(expected), f"{what}: expected {expected}, observed {failures}")

    def test_test_table_path_with_a_nul_character_gives_the_lines_of_a_path_that_is_not_there(self) -> None:
        witness = "crates/x/tests/formalization_lean"
        off = CARGO + "autotests = false\n"
        unreached = [
            "crates/x/Cargo.toml: autotests = false and no [[test]] table holds the THEOREM_MAP witnesses",
            f"{witness}/sample_tests.rs: {UNREACHED}",
        ]
        for cargo, expected in ((CARGO, []), (off, unreached)):
            for path in ("tests/gone.rs", "tests/a\\u0000b.rs"):
                with self.subTest(cargo=cargo, path=path), tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp).resolve()
                    build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE, cargo=f'{cargo}\n[[test]]\nname = "z"\npath = "{path}"\n')
                    named = tomllib.loads((root / MEMBER / "Cargo.toml").read_text(encoding="utf-8"))["test"][0]["path"]
                    self.assertEqual("\x00" in named, "u0000" in path, f"{path}: the table names {named!r}")
                    failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                    self.assertEqual(failures, expected, f"{path}: expected {expected}, observed {failures}")

    def test_tests_folder_that_cannot_be_examined_is_one_line_when_a_target_of_another_member_names_it(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on the `tests` folder of the member `crates/x`, which
        a `[[test]]` table of the member `crates/y` names as its `path`."""
        workspace = '[workspace]\nmembers = ["crates/x", "crates/y"]\n'
        table = CARGO + '\n[[test]]\nname = "z"\npath = "../x/tests"\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=None, row=None, test=None, workspace=workspace)
            write_tree(root, {"crates/x/tests/notes.txt": "", "crates/y/Cargo.toml": table})
            with denied_path(root / "crates/x/tests"):
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = ["crates/x/tests: cannot be read (PermissionError)"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_member_whose_witness_folder_links_to_that_of_another_member_does_not_change_the_other_member(self) -> None:
        witness = "crates/y/tests/formalization_lean"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            workspace = '[workspace]\nmembers = ["crates/x", "crates/y"]\n'
            build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE, workspace=workspace)
            write_tree(root, {"crates/y/Cargo.toml": CARGO, "crates/y/tests/other.rs": ""})
            os.symlink(root / "crates/x/tests/formalization_lean", root / witness, target_is_directory=True)
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        expected = [f"{witness}: is a symlink to a folder, which the tag search does not follow"]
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
            "deep/more.rs": TAG.replace("unique_as", "more") + "#[test]\nfn more() {}\n",
        }
        rows = (
            "| Sample.Scope.unique_as | crates/x/tests/formalization_lean/deep/witness.rs::witness | — |\n"
            "| Sample.Scope.more | crates/x/tests/formalization_lean/deep/more.rs::more | — |\n"
        )
        failures = self.run_case(lean=None, row=rows, test=None, others=others)
        self.assertEqual(failures, [], "a #[path] module and its own `mod more;` child are reached")

    def test_path_attribute_does_not_carry_past_an_item(self) -> None:
        others = {
            "main.rs": '#[path = "deep/witness.rs"]\nuse std::fmt;\nmod witness;\n',
            "deep/witness.rs": TAG + "#[test]\nfn witness() {}\n",
        }
        failures = self.run_case(lean=None, row=None, test=None, others=others)
        self.assertEqual(self.unreached(failures), [f"deep/witness.rs: {UNREACHED}"], f"failures: {failures}")

    def tree_unreached(self, files: dict[str, str]) -> list[str]:
        """The unreached tagged files of a tree holding only `files` (paths under the member's `tests/`), CARGO
        and a row that names the one file of `files` that holds `TAG`, with the fn `w`."""
        tagged = [name for name, text in files.items() if TAG in text]
        self.assertEqual(len(tagged), 1, f"expected one file with the tag, observed {tagged}")
        row = f"| Sample.Scope.unique_as | crates/x/tests/{tagged[0]}::w | — |\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=None, row=row, test=None)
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
        self.assertEqual(len(failures), 2, f"a row after a blank line counted: {failures}")
        self.assertIn("no THEOREM_MAP row", failures[0])
        self.assertTrue(failures[1].endswith(f"sample_tests.rs:1: {NO_ROW}"), f"observed {failures}")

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
        got = [f.partition("/tests/formalization_lean/")[2] for f in failures]
        expected = [f"orphan.rs: {UNREACHED}", f"orphan.rs:1: {OTHER_FILE}"]
        self.assertEqual(got, expected, f"expected {expected}, observed {failures}")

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
        expected = "check_theorem_map: ok (1 theorem(s), 2 row(s), 0 forbidden text(s))\n"
        self.assertEqual((code, out.getvalue()), (0, expected), f"expected {expected!r}, observed {out.getvalue()!r}")


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `ctm.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = ctm.main(argv)
    return code, out.getvalue(), err.getvalue()


def root_tree(root: Path, files: dict[str, str] | None = None, *, cargo: str = ROOT_CARGO, row: str = ROOT_ROW) -> None:
    """A root-mode repo tree at `root`: the root Cargo.toml `cargo`, a THEOREM_MAP.md with the row `row`, the
    lakefile of `write_lakefile`, an empty `lean/Demo.lean`, `lean/Demo/Sample.lean` with `LEAN_FILE`, and
    under `tests/formalization_lean/` a `main.rs` that declares `mod sample_tests;` and `sample_tests.rs` with
    `TEST_FILE`. Then each text of `files` at its path under `root`."""
    witness = "tests/formalization_lean"
    write_lakefile(root)
    write_tree(
        root,
        {
            "THEOREM_MAP.md": MAP_HEAD + row,
            "Cargo.toml": cargo,
            "lean/Demo.lean": "",
            "lean/Demo/Sample.lean": LEAN_FILE,
            f"{witness}/main.rs": "mod sample_tests;\n",
            f"{witness}/sample_tests.rs": TEST_FILE,
        }
        | (files or {}),
    )


class RootMode(unittest.TestCase):
    def failures(self, files: dict[str, str] | None = None, **kw: str) -> list[str]:
        """The failures of the tree of `root_tree`, with the path of the root and a `/` cut from each."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            root_tree(root, files, **kw)
            return [f.replace(f"{root}/", "") for f in ctm.check(root)]

    def test_green_root_tree_passes(self) -> None:
        failures = self.failures()
        self.assertEqual(failures, [], f"expected [], observed {failures}")
        with tempfile.TemporaryDirectory() as tmp:
            root_tree(Path(tmp))
            got = main_output(["check_theorem_map.py", tmp])
        expected = (0, "check_theorem_map: ok (1 theorem(s), 1 row(s), 0 forbidden text(s))\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_row_of_the_workspace_form_fails_and_the_line_names_the_root_form(self) -> None:
        failures = self.failures(row=ROW)
        column = "crates/x/tests/formalization_lean/sample_tests.rs::unique_as"
        expected = [f"THEOREM_MAP.md:5: test column `{column}` is not `tests/formalization_lean/<file>.rs::<fn>`"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_tag_outside_the_witness_folder_of_the_root_fails(self) -> None:
        for where in ("tests/w.rs", "src/lib.rs", "crates/y/tests/formalization_lean/main.rs"):
            with self.subTest(where=where):
                failures = self.failures({where: WITNESS})
                expected = [f"{where}: {ROOT_STRAY}"]
                self.assertEqual(failures, expected, f"tag at {where}: expected {expected}, observed {failures}")

    def test_tag_rules_run_in_the_witness_folder_of_the_root(self) -> None:
        witness = "tests/formalization_lean"
        files = {
            f"{witness}/main.rs": "mod sample_tests;\nmod more;\n",
            f"{witness}/more.rs": TEST_FILE + "/// THEOREM_MAP: Sample.Scope.other\n#[test]\nfn other() {}\n",
        }
        failures = self.failures(files)
        expected = [
            f"{witness}/more.rs:1: {OTHER_FILE}",
            f"{witness}/more.rs:4: `/// THEOREM_MAP: Sample.Scope.other` has no row in THEOREM_MAP.md",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_lints_rule_does_not_run(self) -> None:
        for lints in ("", "\n[lints]\n", "\n[lints]\nworkspace = false\n", '\n[lints.clippy]\nunwrap_used = "deny"\n'):
            with self.subTest(lints=lints):
                failures = self.failures(cargo=ROOT_CARGO + lints)
                self.assertEqual(failures, [], f"{lints!r}: expected [], observed {failures}")

    def test_test_target_rules_run_with_the_root_as_the_member(self) -> None:
        failures = self.failures(cargo=ROOT_CARGO + "autotests = false\n")
        expected = [
            "Cargo.toml: autotests = false and no [[test]] table holds the THEOREM_MAP witnesses",
            f"tests/formalization_lean/sample_tests.rs: {UNREACHED}",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        gated = ROOT_CARGO + '\n[[test]]\nname = "formalization_lean"\nrequired-features = ["f"]\n'
        failures = self.failures(cargo=gated)
        expected = ["Cargo.toml: [[test]] `formalization_lean` holds THEOREM_MAP witnesses and has required-features ['f']"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_witness_folder_of_the_root_that_is_a_symlink_fails_once_and_no_file_behind_it_is_read(self) -> None:
        witness = "tests/formalization_lean"
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            root_tree(root, {f"{witness}/stray.rs": "// cfg\n" + WITNESS})
            failures, reads = linked_witness_failures(root, witness, Path(other))
        expected = [
            f"{witness}: is a symlink to a folder, which the tag search does not follow",
            f"THEOREM_MAP.md:5: `{witness}/sample_tests.rs` carries 0 `/// THEOREM_MAP: Sample.Scope.unique_as` tags; expected exactly 1",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")
        self.assertEqual(reads, [], f"expected no read of a file behind the symlink, observed {reads}")

    def test_forbidden_text_rule_runs_in_the_witness_folder_of_the_root(self) -> None:
        failures = self.failures({"tests/formalization_lean/sample_tests.rs": "// cfg lane-y\n" + TEST_FILE, FACTS: FACTS_ONE})
        expected = ["tests/formalization_lean/sample_tests.rs:1: contains the text `cfg`, `lane-y`"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")


class CargoLayout(unittest.TestCase):
    def test_root_cargo_toml_gives_the_mode_the_members_and_the_failures(self) -> None:
        both = "Cargo.toml: has a `[package]` table beside `[workspace]`"
        for cargo, single, members, failures in (
            (ROOT_CARGO, True, ["."], []),
            (ROOT_CARGO + 'workspace = "../ws"\n', True, ["."], []),
            ('workspace = "x"\n' + ROOT_CARGO, True, ["."], []),
            (WORKSPACE, False, ["crates/x"], []),
            (WORKSPACE + "\n" + ROOT_CARGO, False, ["crates/x"], [both]),
            ("", False, [], [f"Cargo.toml: {NEITHER}"]),
            (LINTS, False, [], [f"Cargo.toml: {NEITHER}"]),
            ('package = "x"\n', False, [], [f"Cargo.toml: {NEITHER}"]),
            (None, False, [], ["Cargo.toml: missing"]),
        ):
            with self.subTest(cargo=cargo), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                if cargo is not None:
                    (root / "Cargo.toml").write_text(cargo, encoding="utf-8")
                got_single, got_members, got_failures = ctm.cargo_layout(root)
                got = (
                    got_single,
                    [m.relative_to(root).as_posix() for m in got_members],
                    [f.replace(f"{root}/", "") for f in got_failures],
                )
                expected = (single, members, failures)
                self.assertEqual(got, expected, f"{cargo!r}: expected {expected!r}, observed {got!r}")


class LibraryName(unittest.TestCase):
    def test_lakefile_that_does_not_fit_gives_the_line_of_library_names_and_no_library_file_is_read(self) -> None:
        for lakefile, line in (
            (None, "LAKEFILE: missing"),
            ("lean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
            ("lean_lib «Demo»\nlean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `DemoLint`, expected exactly 1"),
        ):
            with self.subTest(lakefile=lakefile), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=LEAN_FILE, row=None, test=None)
                path = root / "lean" / "lakefile.lean"
                path.unlink()
                if lakefile is not None:
                    path.write_text(lakefile, encoding="utf-8")
                before = tree_bytes(root)
                with mock.patch.object(ctm, "lean_decls", side_effect=AssertionError("a library file was read")):
                    failures = [f.replace(str(path), "LAKEFILE") for f in ctm.check(root)]
                    code, out, err = main_output(["check_theorem_map.py", str(root)])
                after = tree_bytes(root)
                got = (failures, code, out.replace(str(path), "LAKEFILE"), err)
                expected = ([line], 1, f"{line}\ncheck_theorem_map: 1 failure(s)\n", "")
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_library_is_the_one_that_the_lakefile_names(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=None, test=None)
            write_lakefile(root, "Other")
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
            expected = ["lean: no library file (`Other.lean` or a `.lean` file under `Other/`)"]
            self.assertEqual(failures, expected, f"library `Other`, files of `Demo`: expected {expected}, observed {failures}")
            write_tree(root, {"lean/Other/Sample.lean": LEAN_FILE, "lean/Other.lean": "theorem Other.rootThm : True := trivial\n"})
            failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
        missing = "has no THEOREM_MAP row and no `-- WITNESS: none (...)` opt-out"
        expected = [
            f"lean/Other.lean:1: `Other.rootThm` {missing}",
            f"lean/Other/Sample.lean:3: `Sample.Scope.unique_as` {missing}",
        ]
        self.assertEqual(failures, expected, f"library `Other`: expected {expected}, observed {failures}")


class ForbiddenText(unittest.TestCase):
    def failures(self, facts: str | bytes | None, test: str = TEST_FILE, others: dict[str, str] | None = None) -> list[str]:
        """The failures of the tree of `build` with the covered theorem, the witness file `test` and the files
        `others`, and with `facts` as the text or the bytes of `lean-bridge.toml`; `None` writes no such
        file. The path of the root and a `/` are cut from each failure, and so is the path of the witness
        folder."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW, test=test, others=others)
            if facts is not None:
                (root / FACTS).write_bytes(facts.encode("utf-8") if isinstance(facts, str) else facts)
            cut = (f"{root / MEMBER / 'tests' / 'formalization_lean'}/", f"{root}/")
            return [f.replace(cut[0], "").replace(cut[1], "") for f in ctm.check(root)]

    def assert_forbidden_text(
        self,
        expected: list[str],
        test: str = TEST_FILE,
        others: dict[str, str] | None = None,
        matched: str = "`cfg`, `lane-y`",
        more: tuple[str, ...] = (),
    ) -> None:
        failures = self.failures(FACTS_ONE, test, others)
        lines = [f"{where}: contains the text {matched}" for where in expected] + list(more)
        self.assertEqual(failures, lines, f"expected {lines}, observed {failures}")

    def test_forbidden_text_between_test_attr_and_fn_fails(self) -> None:
        for attr in ('#[cfg(not(feature = "lane-y"))]', '#[cfg(feature = "lane-y")]'):
            with self.subTest(attr=attr):
                self.assert_forbidden_text(["sample_tests.rs:3"], test=TAG + "#[test]\n" + attr + "\nfn unique_as() {}\n")

    def test_forbidden_text_in_inner_attribute_fails(self) -> None:
        main = '#![cfg(not(feature = "lane-y"))]\n\nmod sample_tests;\n'
        self.assert_forbidden_text(["main.rs:1"], others={"main.rs": main}, more=(f"sample_tests.rs: {UNREACHED}",))

    def test_forbidden_text_above_the_tag_fails(self) -> None:
        self.assert_forbidden_text(["sample_tests.rs:1"], test='#[cfg(not(feature = "lane-y"))]\n' + TEST_FILE)

    def test_forbidden_text_in_cfg_attr_fails(self) -> None:
        test = TAG + '#[test]\n#[cfg_attr(feature = "lane-y", allow(dead_code))]\nfn unique_as() {}\n'
        self.assert_forbidden_text(["sample_tests.rs:3"], test=test)

    def test_forbidden_text_on_a_mod_fails(self) -> None:
        test = '#[cfg(not(feature = "lane-y"))]\nmod witnesses {\n' + TEST_FILE + "}\n"
        self.assert_forbidden_text(["sample_tests.rs:1"], test=test)

    def test_forbidden_text_in_a_comment_fails(self) -> None:
        self.assert_forbidden_text(["sample_tests.rs:1"], test="// not in the lane-y lane\n" + TEST_FILE, matched="`lane-y`")

    def test_forbidden_text_is_reported_once_per_line_in_every_file(self) -> None:
        others = {"nested/helpers.rs": "\n// lane-y, lane-y\n", "main.rs": "// lane-y\nmod sample_tests;\n"}
        self.assert_forbidden_text(["main.rs:1", "nested/helpers.rs:2"], others=others, matched="`lane-y`")

    def test_file_with_no_key_or_an_empty_list_adds_no_text(self) -> None:
        for facts in (None, "", "# no key\n", "witness_forbidden_text = []\n"):
            with self.subTest(facts=facts):
                failures = self.failures(facts, "// not in the lane-y lane\n" + TEST_FILE)
                self.assertEqual(failures, [], f"{facts!r}: expected [], observed {failures}")

    def test_texts_and_cfg_of_one_line_are_listed_in_the_order_of_their_first_match(self) -> None:
        facts = 'witness_forbidden_text = ["lane-y", "b.c", "(x", "cfgs", "cfgs2"]\n'
        test = "// bxc\n// b.c cfg lane-y b.c\n// (x\n// cfgs2\n" + TEST_FILE
        failures = self.failures(facts, test)
        expected = [
            "sample_tests.rs:2: contains the text `b.c`, `cfg`, `lane-y`",
            "sample_tests.rs:3: contains the text `(x`",
            "sample_tests.rs:4: contains the text `cfgs`",
        ]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_each_failure_of_the_file_is_one_line_and_adds_no_text(self) -> None:
        key = "`witness_forbidden_text` is not a list of strings that are not empty"
        for facts, line in (
            (b"\xff", "is not UTF-8"),
            ("other = 1\n", f"unknown key `other`; {KEYS}"),
            ('witness_forbidden_text = ["lane-y"]\nb = 1\na = 2\n', f"unknown key `a`, `b`; {KEYS}"),
            ('[witness_forbidden]\ntext = ["lane-y"]\n', f"unknown key `witness_forbidden`; {KEYS}"),
            ('stack_libraries = ["Upstream"]\nstack_library = ["Upstream"]\n', f"unknown key `stack_library`; {KEYS}"),
            ('witness_forbidden_text = "lane-y"\n', key),
            ("witness_forbidden_text = [1]\n", key),
            ('witness_forbidden_text = ["lane-y", ""]\n', key),
            ('witness_forbidden_text = ["lane-y", true]\n', key),
            ('witness_forbidden_text = [["lane-y"]]\n', key),
        ):
            with self.subTest(facts=facts):
                failures = self.failures(facts, "// not in the lane-y lane\n" + TEST_FILE)
                expected = [f"{FACTS}: {line}"]
                self.assertEqual(failures, expected, f"{facts!r}: expected {expected}, observed {failures}")
        failures = self.failures('witness_forbidden_text = ["lane-y"\n', "// not in the lane-y lane\n" + TEST_FILE)
        self.assertEqual(len(failures), 1, f"expected 1 failure, observed {failures}")
        self.assertTrue(failures[0].startswith(f"{FACTS}: not valid TOML: "), f"observed {failures}")

    def test_path_of_the_file_that_cannot_be_read_is_one_failure(self) -> None:
        for kind, line in (("folder", "cannot be read (IsADirectoryError)"), ("dangling", "cannot be read (FileNotFoundError)")):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=LEAN_FILE, row=ROW, test="// not in the lane-y lane\n" + TEST_FILE)
                if kind == "folder":
                    (root / FACTS).mkdir()
                else:
                    os.symlink("missing.toml", root / FACTS)
                failures = [f.replace(f"{root}/", "") for f in ctm.check(root)]
                expected = [f"{FACTS}: {line}"]
                self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_path_of_the_file_that_cannot_be_examined_is_one_failure_and_adds_no_text(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on lean-bridge.toml, which holds the text `lane-y`
        of a line of the witness file."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=LEAN_FILE, row=ROW, test="// not in the lane-y lane\n" + TEST_FILE)
            (root / FACTS).write_text(FACTS_ONE, encoding="utf-8")
            with denied_path(root / FACTS, link=True):
                facts = ctm.repo_facts(root)
                failures = ctm.check(root)
                code, out, err = main_output(["check_theorem_map.py", str(root)])
            line = f"{root / FACTS}: cannot be read (PermissionError)"
        expected = ({"witness_forbidden_text": [], "stack_libraries": []}, line)
        self.assertEqual(facts, expected, f"repo_facts: expected {expected!r}, observed {facts!r}")
        printed = (1, f"{line}\ncheck_theorem_map: 1 failure(s)\n", "")
        self.assertEqual((failures, (code, out, err)), ([line], printed), f"observed {(failures, (code, out, err))!r}")

    def test_cfg_rule_runs_when_the_file_has_a_failure(self) -> None:
        failures = self.failures("other = 1\n", "// cfg lane-y\n" + TEST_FILE)
        expected = [f"{FACTS}: unknown key `other`; {KEYS}", "sample_tests.rs:1: contains the text `cfg`"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_key_stack_libraries_is_a_list_of_strings_that_are_not_empty_and_adds_no_text(self) -> None:
        for facts in ("stack_libraries = []\n", 'stack_libraries = ["Upstream"]\n', 'stack_libraries = ["Upstream", "lane-y"]\n'):
            with self.subTest(facts=facts):
                failures = self.failures(facts, "// not in the lane-y lane\n" + TEST_FILE)
                self.assertEqual(failures, [], f"{facts!r}: expected [], observed {failures}")
        both = 'stack_libraries = ["Upstream"]\nwitness_forbidden_text = ["lane-y"]\n'
        failures = self.failures(both, "// not in the lane-y lane\n" + TEST_FILE)
        expected = ["sample_tests.rs:1: contains the text `lane-y`"]
        self.assertEqual(failures, expected, f"expected {expected}, observed {failures}")

    def test_another_value_under_stack_libraries_is_one_line_and_adds_no_text(self) -> None:
        stack = "`stack_libraries` is not a list of strings that are not empty"
        witness = "`witness_forbidden_text` is not a list of strings that are not empty"
        for facts, line in (
            ('stack_libraries = "Upstream"\n', stack),
            ("stack_libraries = [1]\n", stack),
            ('stack_libraries = ["Upstream", ""]\n', stack),
            ('stack_libraries = [["Upstream"]]\n', stack),
            ('[stack_libraries]\nname = "Upstream"\n', stack),
            ('witness_forbidden_text = ["lane-y"]\nstack_libraries = [true]\n', stack),
            ('stack_libraries = ["Upstream"]\nwitness_forbidden_text = "lane-y"\n', witness),
            ('stack_libraries = "Upstream"\nwitness_forbidden_text = "lane-y"\n', f"{witness}; {stack}"),
        ):
            with self.subTest(facts=facts):
                failures = self.failures(facts, "// not in the lane-y lane\n" + TEST_FILE)
                expected = [f"{FACTS}: {line}"]
                self.assertEqual(failures, expected, f"{facts!r}: expected {expected}, observed {failures}")

    def test_repo_facts_gives_the_list_of_each_key_and_an_empty_list_for_each_with_a_failure(self) -> None:
        empty = {"witness_forbidden_text": [], "stack_libraries": []}
        for facts, lists, failed in (
            (None, empty, False),
            ("", empty, False),
            ('stack_libraries = ["Upstream", "Other"]\n', {"witness_forbidden_text": [], "stack_libraries": ["Upstream", "Other"]}, False),
            ('witness_forbidden_text = ["lane-y"]\nstack_libraries = ["Upstream"]\n', {"witness_forbidden_text": ["lane-y"], "stack_libraries": ["Upstream"]}, False),
            ('witness_forbidden_text = ["lane-y"]\nstack_libraries = [1]\n', empty, True),
            ('stack_libraries = ["Upstream"]\nother = 1\n', empty, True),
            ('stack_libraries = ["Upstream"\n', empty, True),
        ):
            with self.subTest(facts=facts), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                if facts is not None:
                    (root / FACTS).write_text(facts, encoding="utf-8")
                got_lists, failure = ctm.repo_facts(root)
                got = (got_lists, failure is not None, ctm.forbidden_texts(root)[0])
                expected = (lists, failed, lists["witness_forbidden_text"])
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r} with the failure {failure!r}")
        self.assertEqual(ctm.FACTS_KEYS, ("witness_forbidden_text", "stack_libraries"), f"observed {ctm.FACTS_KEYS}")

    def test_ok_line_does_not_count_the_strings_of_stack_libraries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE)
            (root / FACTS).write_text('stack_libraries = ["Upstream", "Other"]\nwitness_forbidden_text = ["lane-y"]\n', encoding="utf-8")
            got = main_output(["check_theorem_map.py", str(root)])
        expected = (0, "check_theorem_map: ok (1 theorem(s), 1 row(s), 1 forbidden text(s))\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_ok_line_holds_the_number_of_strings_of_the_list(self) -> None:
        for facts, count in (
            (None, 0),
            ("", 0),
            ("# no key\n", 0),
            ("witness_forbidden_text = []\n", 0),
            (FACTS_ONE, 1),
            ('witness_forbidden_text = ["lane-y", "b.c", "(x", "cfgs", "cfgs2"]\n', 5),
            ('witness_forbidden_text = ["lane-y", "lane-y"]\n', 2),
        ):
            with self.subTest(facts=facts), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE)
                if facts is not None:
                    (root / FACTS).write_text(facts, encoding="utf-8")
                got = main_output(["check_theorem_map.py", str(root)])
                expected = (0, f"check_theorem_map: ok (1 theorem(s), 1 row(s), {count} forbidden text(s))\n", "")
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r}")

    def test_report_gives_the_number_of_strings_of_the_list_beside_a_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row=ROW, test="// not in the lane-y lane\n" + TEST_FILE)
            (root / FACTS).write_text('witness_forbidden_text = ["lane-y", "b.c"]\n', encoding="utf-8")
            failures, theorems, rows, forbidden = ctm.report(root)
            got = (len(failures), theorems, rows, forbidden)
        self.assertEqual(got, (1, 1, 1, 2), f"expected (1, 1, 1, 2), observed {got} with the failures {failures}")
        with tempfile.TemporaryDirectory() as tmp:
            got = ctm.report(Path(tmp))
            expected = ([f"{Path(tmp) / 'THEOREM_MAP.md'}: missing"], 0, 0, 0)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ModelRoot(unittest.TestCase):
    FORM = (
        "`model_root` is not one or more segments joined by `/`, each a letter of `A-Za-z`, a digit or `_` and "
        "then zero or more of those, `-` and `.`, the first other than `lean` and `scripts`"
    )
    EMPTY = {"witness_forbidden_text": [], "stack_libraries": []}

    def read(self, facts: str | None) -> tuple[tuple[str | None, str | None], tuple[dict[str, list[str]], str | None], tuple[int, str, str]]:
        """`ctm.model_root`, `ctm.repo_facts` and the exit code, stdout and stderr of the command line, for the
        tree of `build` with the covered theorem and with `facts` as the text of `lean-bridge.toml`; `None`
        writes no such file. The path of the root and a `/` are cut from each text."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, lean=LEAN_FILE, row=ROW, test=TEST_FILE)
            if facts is not None:
                (root / FACTS).write_text(facts, encoding="utf-8")
            model, failure = ctm.model_root(root)
            lists, unfit = ctm.repo_facts(root)
            code, out, err = main_output(["check_theorem_map.py", str(root)])
        cut = f"{root}/"
        return (
            (model, None if failure is None else failure.replace(cut, "")),
            (lists, None if unfit is None else unfit.replace(cut, "")),
            (code, out.replace(cut, ""), err),
        )

    def test_key_model_root_of_the_form_is_given_and_adds_no_line(self) -> None:
        ok = (0, "check_theorem_map: ok (1 theorem(s), 1 row(s), 0 forbidden text(s))\n", "")
        for value in ("model", "crates/x/model", "a.b/c-d_e", "Lean", "x/lean", "x/scripts", "_m", "9", "m.", "src", "a/b/c/d"):
            with self.subTest(value=value):
                got = self.read(f'model_root = "{value}"\n')
                expected = ((value, None), (self.EMPTY, None), ok)
                self.assertEqual(got, expected, f"{value!r}: expected {expected!r}, observed {got!r}")
        facts = 'stack_libraries = ["Upstream"]\nmodel_root = "model"\nwitness_forbidden_text = ["lane-y"]\n'
        got = self.read(facts)
        lists = {"witness_forbidden_text": ["lane-y"], "stack_libraries": ["Upstream"]}
        expected = (("model", None), (lists, None), (0, "check_theorem_map: ok (1 theorem(s), 1 row(s), 1 forbidden text(s))\n", ""))
        self.assertEqual(got, expected, f"three keys: expected {expected!r}, observed {got!r}")

    def test_file_with_no_key_model_root_gives_none_and_no_failure(self) -> None:
        for facts in (None, "", "# model_root\n", FACTS_ONE, 'stack_libraries = ["model_root"]\n'):
            with self.subTest(facts=facts):
                got = self.read(facts)[0]
                self.assertEqual(got, (None, None), f"{facts!r}: expected (None, None), observed {got!r}")

    def test_another_value_under_model_root_is_one_line_that_names_the_file(self) -> None:
        line = f"{FACTS}: {self.FORM}"
        for value in (
            "1",
            "true",
            '["model"]',
            '""',
            '"/model"',
            '"model/"',
            '"a//b"',
            '"."',
            '".."',
            '"a/../b"',
            '"a/./b"',
            '"lean"',
            '"lean/x"',
            '"scripts"',
            '"scripts/x"',
            '".github"',
            '".github/x"',
            '".x"',
            '"a/.x"',
            '"-x"',
            '"a/-x"',
            '"a b"',
            "'a\\b'",
            "'a\"b'",
            '"a\'b"',
            '"a*"',
            '"é"',
            '"model\\n"',
            '"model\\t"',
            '{ path = "model" }',
        ):
            with self.subTest(value=value):
                got = self.read(f"model_root = {value}\n")
                expected = ((None, line), (self.EMPTY, line), (1, f"{line}\ncheck_theorem_map: 1 failure(s)\n", ""))
                self.assertEqual(got, expected, f"{value}: expected {expected!r}, observed {got!r}")

    def test_unfit_model_root_and_unfit_lists_are_one_line_and_each_list_is_empty(self) -> None:
        witness = "`witness_forbidden_text` is not a list of strings that are not empty"
        stack = "`stack_libraries` is not a list of strings that are not empty"
        for facts, text in (
            ('model_root = "lean"\nstack_libraries = "Upstream"\n', f"{stack}; {self.FORM}"),
            ('model_root = 1\nwitness_forbidden_text = [1]\nstack_libraries = [1]\n', f"{witness}; {stack}; {self.FORM}"),
            ('model_root = "model"\nwitness_forbidden_text = "lane-y"\n', witness),
            ('model_root = "lean"\nwitness_forbidden_text = ["lane-y"]\nstack_libraries = ["Upstream"]\n', self.FORM),
        ):
            with self.subTest(facts=facts):
                got = self.read(facts)[:2]
                line = f"{FACTS}: {text}"
                expected = ((None, line), (self.EMPTY, line))
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r}")

    def test_failure_of_the_file_gives_no_model_root(self) -> None:
        for facts, line in (
            ('model_root = "model"\nother = 1\n', f"{FACTS}: unknown key `other`; {KEYS}"),
            ('model_roots = ["model"]\n', f"{FACTS}: unknown key `model_roots`; {KEYS}"),
            ('[model]\nroot = "model"\n', f"{FACTS}: unknown key `model`; {KEYS}"),
        ):
            with self.subTest(facts=facts):
                got = self.read(facts)[:2]
                expected = ((None, line), (self.EMPTY, line))
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r}")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / FACTS).mkdir()
            got = ctm.model_root(root)
        expected = (None, f"{root / FACTS}: cannot be read (IsADirectoryError)")
        self.assertEqual(got, expected, f"a folder: expected {expected!r}, observed {got!r}")

    def alone(self, facts: str | bytes | None) -> tuple[tuple[object, object], tuple[object, object, object], tuple[object, object]]:
        """What `ctm.model_root_alone`, `ctm.read_facts` without `lists` and `ctm.model_root` give for a root
        whose `lean-bridge.toml` holds `facts`; `None` writes no such file. The path of the root and a `/` are
        cut from each failure."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            if isinstance(facts, bytes):
                (root / FACTS).write_bytes(facts)
            elif facts is not None:
                (root / FACTS).write_text(facts, encoding="utf-8")
            got = (ctm.model_root_alone(root), ctm.read_facts(root, lists=False), ctm.model_root(root))
        cut = f"{root}/"
        return tuple(tuple(item.replace(cut, "") if isinstance(item, str) else item for item in part) for part in got)

    def test_model_root_alone_gives_the_key_and_no_line_for_a_list_of_another_form(self) -> None:
        stack = "`stack_libraries` is not a list of strings that are not empty"
        witness = "`witness_forbidden_text` is not a list of strings that are not empty"
        for facts, model, line in (
            ('stack_libraries = "x"\n', None, stack),
            ("witness_forbidden_text = [1]\n", None, witness),
            ('model_root = "model"\nstack_libraries = "x"\n', "model", stack),
            ('model_root = "a/b"\nwitness_forbidden_text = "lane-y"\nstack_libraries = [""]\n', "a/b", f"{witness}; {stack}"),
        ):
            with self.subTest(facts=facts):
                got = self.alone(facts)
                expected = ((model, None), (self.EMPTY, model, None), (None, f"{FACTS}: {line}"))
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r}")

    def test_model_root_alone_gives_each_other_line_of_the_file_and_reads_no_list(self) -> None:
        with self.assertRaises(tomllib.TOMLDecodeError) as raised:
            tomllib.loads("model_root =\n")
        for facts, line in (
            ('model_root = "lean"\nstack_libraries = "x"\n', self.FORM),
            ('model_root = 1\nwitness_forbidden_text = [1]\n', self.FORM),
            ('stack_libraries = "x"\nother = 1\n', f"unknown key `other`; {KEYS}"),
            ("model_root =\n", f"not valid TOML: {raised.exception}"),
            (b"\xff", "is not UTF-8"),
        ):
            with self.subTest(facts=facts):
                got = self.alone(facts)[:2]
                expected = ((None, f"{FACTS}: {line}"), (self.EMPTY, None, f"{FACTS}: {line}"))
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r}")
        for facts, model in ((None, None), ("", None), ('model_root = "model"\nstack_libraries = ["Upstream"]\nwitness_forbidden_text = ["lane-y"]\n', "model")):
            with self.subTest(facts=facts):
                got = self.alone(facts)
                expected = ((model, None), (self.EMPTY, model, None), (model, None))
                self.assertEqual(got, expected, f"{facts!r}: expected {expected!r}, observed {got!r}")


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        got = main_output(["check_theorem_map.py", "root", "more"])
        expected = (2, "", "Usage: check_theorem_map.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(ctm.__file__).resolve())
            for script in scripts:
                with self.subTest(script=script), mock.patch.object(ctm, "__file__", script):
                    got = main_output(["check_theorem_map.py"])
                    expected = (1, f"{root / 'THEOREM_MAP.md'}: missing\ncheck_theorem_map: 1 failure(s)\n", "")
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = main_output(["check_theorem_map.py", str(link)])
        expected = (1, f"{real / 'THEOREM_MAP.md'}: missing\ncheck_theorem_map: 1 failure(s)\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_that_is_a_symlink_in_a_loop_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            loop = Path(tmp).resolve() / "rootloop"
            loop.symlink_to("rootloop")
            got = main_output(["check_theorem_map.py", str(loop)])
        expected = (1, f"{loop / 'THEOREM_MAP.md'}: cannot be read (OSError)\ncheck_theorem_map: 1 failure(s)\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out):
            root = Path(tmp)
            build(root, lean=LEAN_FILE, row="| Sample.Scope.unique_as | — | — |\n", test=None)
            code = ctm.main(["check_theorem_map.py", str(root)])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        line = b"THEOREM_MAP.md:5: test column `\\u2014` is not `crates/<dir>/tests/formalization_lean/<file>.rs::<fn>`\n"
        expected = (1, line + b"check_theorem_map: 1 failure(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThisRepo(unittest.TestCase):
    def test_the_table_of_this_repo_passes_with_the_default_root(self) -> None:
        names, failure = ctm.lakefile_names.library_names(REPO)
        self.assertIsNotNone(names, f"expected the library names, observed the failure {failure!r}")
        rows = len(ctm.map_rows(REPO / "THEOREM_MAP.md")[0])
        theorems = len(ctm.library_decls(REPO / "lean", names.lib)[0])
        self.assertGreater(rows, 0, f"expected one row or more in THEOREM_MAP.md, observed {rows}")
        facts = REPO / FACTS
        forbidden = len(tomllib.loads(facts.read_text(encoding="utf-8")).get("witness_forbidden_text", [])) if facts.is_file() else 0
        got = main_output(["check_theorem_map.py"])
        expected = (0, f"check_theorem_map: ok ({theorems} theorem(s), {rows} row(s), {forbidden} forbidden text(s))\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
