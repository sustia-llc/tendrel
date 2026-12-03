#!/usr/bin/env python3
"""Unit tests for lakefile_names (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names as ln  # noqa: E402

REPO = Path(__file__).resolve().parent.parent

QUOTED = """\
import Lake
open Lake DSL

package «demo» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «Demo»

lean_lib «DemoLint»

@[default_target]
lean_lib «DemoTest» where
  globs := #[.andSubmodules `DemoTest]
"""

BARE = "import Lake\nlean_lib Demo\nlean_lib DemoLint\nlean_lib DemoTest where\n"

STRING = 'import Lake\nlean_lib "Demo"\nlean_lib "DemoLint"\nlean_lib "DemoTest" where\n'

MIXED = 'import Lake\nlean_lib «Demo»\nlean_lib "DemoLint"\nlean_lib DemoTest where\n'

NAMES = ln.Names("Demo", "DemoLint", "DemoTest")


def lakefile_text(lib: str) -> str:
    """The text of a Lake configuration file with one library line for each of the names `lib`, `lib` followed
    by `Lint` and `lib` followed by `Test`."""
    return f"import Lake\nopen Lake DSL\n\nlean_lib «{lib}»\n\nlean_lib «{lib}Lint»\n\nlean_lib «{lib}Test»\n"


def write_lakefile(root: Path, lib: str = "Demo") -> Path:
    """Writes `lakefile_text(lib)` to `root/lean/lakefile.lean` and returns the path of that file. It makes the
    folder `root/lean` when it does not exist."""
    lakefile = root / "lean" / "lakefile.lean"
    lakefile.parent.mkdir(parents=True, exist_ok=True)
    lakefile.write_text(lakefile_text(lib), encoding="utf-8")
    return lakefile


def tree_bytes(root: Path) -> dict[str, bytes | None]:
    """The path under `root` of each file, folder and symbolic link below it, with the bytes of a file and
    `None` for a folder and for a symbolic link."""
    found: dict[str, bytes | None] = {}
    for path in sorted(root.rglob("*")):
        plain = path.is_file() and not path.is_symlink()
        found[path.relative_to(root).as_posix()] = path.read_bytes() if plain else None
    return found


def linked_script(tmp: Path, real: Path) -> tuple[Path, list[str]]:
    """Makes the repo root `tmp/repo` with the folder `scripts/sub` and with `scripts/<name of real>` as a
    symbolic link to the file `real`. Returns that root and two paths of the link: the plain path, and the
    path with the segments `sub/..` before the file name."""
    root = tmp / "repo"
    (root / "scripts" / "sub").mkdir(parents=True)
    link = root / "scripts" / real.name
    link.symlink_to(real)
    return root, [str(link), str(root / "scripts" / "sub" / ".." / real.name)]


def ascii_stdout() -> tuple[io.BytesIO, io.TextIOWrapper]:
    """A byte buffer and a text stream over it with the encoding `ascii` and the error handler `strict`."""
    raw = io.BytesIO()
    return raw, io.TextIOWrapper(raw, encoding="ascii", errors="strict")


LINKED_SOURCE = "module\n\npublic import Demo.Sub\n\ntheorem behind : False := sorry\n"


def linked_lean(root: Path, behind: Path) -> str:
    """Makes `root/lean` a symbolic link to the folder `behind`, which gets the lakefile of
    `lakefile_text("Demo")` and a `Demo.lean` that holds `LINKED_SOURCE`. Returns the failure line of that
    link."""
    (behind / "lakefile.lean").write_text(lakefile_text("Demo"), encoding="utf-8")
    (behind / "Demo.lean").write_text(LINKED_SOURCE, encoding="utf-8")
    (root / "lean").symlink_to(behind, target_is_directory=True)
    return f"{root / 'lean'}: is a symlink to a folder, which the walk of lean/ does not follow"


def count_line(count: int, name: str) -> str:
    return f"LAKEFILE: {count} lean_lib line(s) with the name `{name}`, expected exactly 1"


def names(
    lakefile: str | None, toml: str | None = None, directory: bool = False
) -> tuple[ln.Names | None, str | None]:
    """The result of `library_names` on a repo root whose `lean/lakefile.lean` holds `lakefile`. With `lakefile`
    `None` the lakefile does not exist. With `toml` given, `lean/lakefile.toml` holds it. With `directory`,
    the lakefile path is a directory. The path of the lakefile is replaced by `LAKEFILE` in the failure line."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "lean").mkdir()
        lake = root / "lean" / "lakefile.lean"
        if directory:
            lake.mkdir()
        elif lakefile is not None:
            lake.write_text(lakefile, encoding="utf-8")
        if toml is not None:
            (root / "lean" / "lakefile.toml").write_text(toml, encoding="utf-8")
        found, failure = ln.library_names(root)
    return found, None if failure is None else failure.replace(str(lake), "LAKEFILE")


class LibraryNames(unittest.TestCase):
    def assert_names(self, lakefile: str | None, expected: tuple[ln.Names | None, str | None], **kwargs) -> None:
        got = names(lakefile, **kwargs)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_quoted_names_give_the_three_names(self) -> None:
        self.assert_names(QUOTED, (NAMES, None))

    def test_bare_names_give_the_three_names(self) -> None:
        self.assert_names(BARE, (NAMES, None))

    def test_string_literal_names_give_the_three_names(self) -> None:
        self.assert_names(STRING, (NAMES, None))

    def test_one_name_of_each_form_gives_the_three_names(self) -> None:
        self.assert_names(MIXED, (NAMES, None))

    def test_string_literal_test_library_name_that_is_not_an_identifier_fails_without_its_quotes(self) -> None:
        expected = "LAKEFILE:3: library name `De.oTest` is not a letter followed by letters, digits or `_`"
        self.assert_names('import Lake\n\nlean_lib "De.oTest"\n', (None, expected))

    def test_names_is_frozen(self) -> None:
        found = ln.Names("Demo", "DemoLint", "DemoTest")
        with self.assertRaises(AttributeError, msg="expected an AttributeError on assignment, observed none"):
            found.lib = "Other"  # type: ignore[misc]

    def test_the_test_library_name_test_alone_leaves_no_library_name(self) -> None:
        expected = "LAKEFILE: the test library name `Test` leaves no library name without `Test`"
        self.assert_names("lean_lib «Test»\n", (None, expected))

    def test_zero_library_lines_with_the_library_name_fail(self) -> None:
        self.assert_names("lean_lib «DemoTest»\nlean_lib «DemoLint»\n", (None, count_line(0, "Demo")))

    def test_two_library_lines_with_the_library_name_fail(self) -> None:
        lakefile = "lean_lib «Demo»\nlean_lib Demo\nlean_lib «DemoLint»\nlean_lib «DemoTest»\n"
        self.assert_names(lakefile, (None, count_line(2, "Demo")))

    def test_zero_library_lines_with_the_linter_name_fail(self) -> None:
        self.assert_names("lean_lib «Demo»\nlean_lib «DemoTest»\n", (None, count_line(0, "DemoLint")))

    def test_two_library_lines_with_the_linter_name_fail(self) -> None:
        lakefile = "lean_lib «Demo»\nlean_lib «DemoLint»\nlean_lib DemoLint\nlean_lib «DemoTest»\n"
        self.assert_names(lakefile, (None, count_line(2, "DemoLint")))

    def test_the_library_name_is_checked_before_the_linter_name(self) -> None:
        self.assert_names("lean_lib «DemoTest»\n", (None, count_line(0, "Demo")))

    def test_library_line_in_a_comment_is_not_counted(self) -> None:
        for lakefile in (
            "-- lean_lib «Demo»\nlean_lib «DemoLint»\nlean_lib «DemoTest»\n",
            "/-\nlean_lib «Demo»\n-/\nlean_lib «DemoLint»\nlean_lib «DemoTest»\n",
            "@[x -- ] lean_lib «Demo»\nlean_lib «DemoLint»\nlean_lib «DemoTest»\n",
            '-- a "quote\n/-\nlean_lib «Demo»\n-/\nlean_lib «DemoLint»\nlean_lib «DemoTest»\n',
        ):
            with self.subTest(lakefile=lakefile):
                self.assert_names(lakefile, (None, count_line(0, "Demo")))

    def test_block_comment_mark_in_a_line_comment_starts_no_comment(self) -> None:
        lakefile = "-- /-\nlean_lib «Demo»\n-- -/\nlean_lib «DemoLint»\nlean_lib «DemoTest»\n"
        self.assert_names(lakefile, (NAMES, None))

    def test_missing_lakefile_fails(self) -> None:
        self.assert_names(None, (None, "LAKEFILE: missing"))

    def test_lakefile_toml_alone_is_a_missing_lakefile(self) -> None:
        toml = 'name = "demo"\n\n[[lean_lib]]\nname = "Demo"\n'
        self.assert_names(None, (None, "LAKEFILE: missing"), toml=toml)

    def test_directory_as_the_lakefile_is_not_readable(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            try:
                open(tmp, "rb").close()
                reason = None
            except OSError as exc:
                reason = exc.strerror
        self.assertIsNotNone(reason, "expected an OSError from open() on a directory, observed none")
        self.assert_names(None, (None, f"LAKEFILE: not readable: {reason}"), directory=True)

    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_the_lakefile_is_not_opened(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            line = linked_lean(root, Path(other))
            with mock.patch.object(ln, "read", side_effect=AssertionError("the lakefile was opened")):
                got = ln.library_names(root)
        expected = (None, line)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lean_that_is_a_symlink_to_no_folder_gives_the_line_of_the_lakefile(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").symlink_to(root / "gone", target_is_directory=True)
            got = ln.library_names(root)
            expected = (None, f"{root / 'lean' / 'lakefile.lean'}: missing")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_two_test_libraries_fail_before_the_other_names_are_checked(self) -> None:
        expected = "LAKEFILE: 2 lean_lib line(s) with a name that ends in `Test`, expected exactly 1"
        self.assert_names(QUOTED + "lean_lib «OtherTest»\n", (None, expected))
        self.assert_names("lean_lib «DemoTest»\nlean_lib «OtherTest»\n", (None, expected))

    def test_test_library_name_that_is_not_an_identifier_fails_with_its_line_number(self) -> None:
        expected = "LAKEFILE:3: library name `De.oTest` is not a letter followed by letters, digits or `_`"
        self.assert_names("import Lake\n\nlean_lib «De.oTest» where\n", (None, expected))

    def test_the_lakefile_is_opened_one_time(self) -> None:
        for lakefile, expected in ((QUOTED, (NAMES, None)), ("lean_lib «DemoTest»\n", (None, count_line(0, "Demo")))):
            with self.subTest(lakefile=lakefile):
                calls: list[str] = []
                original = ln.read

                def counting(path: str) -> tuple[str | None, str | None]:
                    calls.append(path)
                    return original(path)

                ln.read = counting
                try:
                    got = names(lakefile)
                finally:
                    ln.read = original
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(len(calls), 1, f"expected 1 call of read, observed {len(calls)}: {calls!r}")


class LibraryLines(unittest.TestCase):
    def test_pairs_of_a_text_with_comments_attributes_and_a_bare_name(self) -> None:
        text = (
            "import Lake\n"
            "-- lean_lib «Old»\n"
            "/-\n"
            "lean_lib «Gone»\n"
            "-/\n"
            "@[default_target]\n"
            "lean_lib «Demo»\n"
            "  @[default_target] @[other] lean_lib «DemoLint» -- the linter\n"
            "\n"
            "lean_lib DemoTest where\n"
            "  globs := #[.andSubmodules `DemoTest]\n"
            "/- note -/ lean_lib «De.o»\n"
        )
        got = ln.library_lines(text)
        expected = [(7, "Demo"), (8, "DemoLint"), (10, "DemoTest"), (12, "De.o")]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_string_literal_names_are_given_without_their_quotes(self) -> None:
        text = 'lean_lib "Demo"\n@[default_target] lean_lib "DemoLint" where\n\nlean_lib "De.o"\n'
        got = ln.library_lines(text)
        expected = [(1, "Demo"), (2, "DemoLint"), (4, "De.o")]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_text_with_no_library_line_gives_no_pair(self) -> None:
        for text in ("", "import Lake\npackage «demo» where\n", "lean_libs «Demo»\n"):
            with self.subTest(text=text):
                got = ln.library_lines(text)
                self.assertEqual(got, [], f"expected [], observed {got!r}")

    def test_line_comment_mark_in_an_attribute_or_before_the_name_leaves_no_library_line(self) -> None:
        got = ln.library_lines("@[x -- ] lean_lib «Demo»\nlean_lib -- «Demo»\n")
        self.assertEqual(got, [], f"expected [], observed {got!r}")


class RunScript(unittest.TestCase):
    USAGE = "Usage: x.py A [REPO_ROOT]"

    def run_script(self, argv: list[str], fixed: int, script: str = "x.py", **kwargs) -> tuple[int, str, str, list]:
        """The exit code, stdout and stderr of `run_script` with a report that records its arguments, prints
        `ran` and returns 7, and the recorded argument tuples."""
        calls: list[tuple] = []

        def report(*args) -> int:
            calls.append(args)
            print("ran")
            return 7

        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = ln.run_script(argv, script, self.USAGE, fixed, report, **kwargs)
        return code, out.getvalue(), err.getvalue(), calls

    def test_argument_count_that_is_not_fixed_or_one_more_prints_the_usage_line_and_returns_2(self) -> None:
        for fixed, argv in ((0, ["x.py", "a", "b"]), (1, ["x.py"]), (1, ["x.py", "a", "b", "c"]), (2, ["x.py", "a"])):
            with self.subTest(fixed=fixed, argv=argv):
                got = self.run_script(argv, fixed)
                expected = (2, "", self.USAGE + "\n", [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_report_gets_the_fixed_arguments_and_the_given_root_as_written(self) -> None:
        for fixed, argv, call in (
            (0, ["x.py", "some/root"], (Path("some/root"),)),
            (1, ["x.py", "a.log", "some/../root"], ("a.log", Path("some/../root"))),
            (2, ["x.py", "a", "b", "r"], ("a", "b", Path("r"))),
        ):
            with self.subTest(fixed=fixed, argv=argv):
                got = self.run_script(argv, fixed)
                expected = (7, "ran\n", "", [call])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_is_resolved_with_resolve_and_kept_as_written_without_it(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            for resolve, root in ((True, real), (False, link)):
                with self.subTest(resolve=resolve):
                    got = self.run_script(["x.py", str(link)], 0, resolve=resolve)[3]
                    self.assertEqual(got, [(root,)], f"expected {[(root,)]!r}, observed {got!r}")

    def test_default_root_is_two_folders_above_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(ln.__file__).resolve())
            for script in scripts:
                for fixed, argv in ((0, ["x.py"]), (1, ["x.py", "a.log"])):
                    with self.subTest(script=script, fixed=fixed):
                        got = self.run_script(argv, fixed, script=script, resolve=True)[3]
                        expected = [(*argv[1:], root)]
                        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        got = self.run_script(["x.py"], 0, script=os.path.join("scripts", "x.py"))[3]
        expected = [(Path(os.getcwd()),)]
        self.assertEqual(got, expected, f"relative script path: expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with contextlib.redirect_stdout(out):
            code = ln.run_script(["x.py"], "x.py", self.USAGE, 0, lambda root: print("unused ∀ binder") or 3)
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (3, b"unused \\u2200 binder\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_stream_with_no_reconfigure_method_runs_the_report(self) -> None:
        out = io.StringIO()
        method = getattr(out, "reconfigure", None)
        self.assertIsNone(method, f"expected a stream with no reconfigure method, observed {method!r}")
        with contextlib.redirect_stdout(out):
            code = ln.run_script(["x.py"], "x.py", self.USAGE, 0, lambda root: print("ran") or 3)
        got = (code, out.getvalue())
        expected = (3, "ran\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_error_handler_of_stdout_is_restored_when_the_report_raises(self) -> None:
        raw, out = ascii_stdout()
        seen: list[str] = []

        def report(root: Path) -> int:
            seen.append(out.errors)
            raise RuntimeError("report broke")

        with contextlib.redirect_stdout(out):
            try:
                ln.run_script(["x.py"], "x.py", self.USAGE, 0, report)
                raised = None
            except RuntimeError as exc:
                raised = str(exc)
        got = (raised, seen, out.errors)
        expected = ("report broke", ["backslashreplace"], "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThisRepo(unittest.TestCase):
    def test_the_three_libraries_of_this_repo_exist(self) -> None:
        found, failure = ln.library_names(REPO)
        self.assertIsNotNone(found, f"expected the three names, observed the failure {failure!r}")
        for path, kind in (
            (REPO / "lean" / f"{found.lib}.lean", "file"),
            (REPO / "lean" / f"{found.lint}.lean", "file"),
            (REPO / "lean" / found.test, "folder"),
        ):
            with self.subTest(path=str(path)):
                present = path.is_file() if kind == "file" else path.is_dir()
                self.assertTrue(present, f"expected the {kind} {path}, observed no such {kind}")


if __name__ == "__main__":
    unittest.main()
