#!/usr/bin/env python3
"""Unit tests for check_copies (no Lean needed)."""

from __future__ import annotations

import contextlib
import hashlib
import io
import os
import sys
import tempfile
import unittest
from collections.abc import Iterator
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_copies as cc  # noqa: E402
from test_lakefile_names import ascii_stdout, linked_script, write_lakefile  # noqa: E402

REPO = Path(__file__).resolve().parent.parent

M = "scripts/lean-bridge.sha256"
A, B, C = b'print("a")\n', b'print("b")\n', b'print("c")\n'
HA = "1c1c4ac5a0421f0eb043064dd07909ff116df495957319bebd4787936a23d090"
HB = "cce35b3fdb31c5b952816c9578332b9275ca2c65edd647c63c1f1f8ea8231300"
HC = "e956eb6c275423e0db24118f00b351d4bf953d65e8f39c1e5ac7b97feb004c31"
HEAD = "# lean-bridge 0.3.0\n"
TWO = (
    "# lean-bridge 0.3.0\n"
    "1c1c4ac5a0421f0eb043064dd07909ff116df495957319bebd4787936a23d090  scripts/a.py\n"
    "cce35b3fdb31c5b952816c9578332b9275ca2c65edd647c63c1f1f8ea8231300  scripts/b.py\n"
)
THREE = TWO + "e956eb6c275423e0db24118f00b351d4bf953d65e8f39c1e5ac7b97feb004c31  scripts/sub/c.py\n"
FILES = {"scripts/a.py": A, "scripts/b.py": B, "scripts/sub/c.py": C}

FIRST = "scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>`"
DIFFERS_A = "scripts/a.py: differs from scripts/lean-bridge.sha256"
DIFFERS_C = "scripts/sub/c.py: differs from scripts/lean-bridge.sha256"


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `cc.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = cc.main(argv)
    return code, out.getvalue(), err.getvalue()


def listing(files: dict[str, bytes], version: str = "0.3.0") -> str:
    """The manifest text of the version `version` for `files`, a map from a path to its bytes, made with
    `hashlib` and not with the module under test."""
    lines = [f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n" for name in sorted(files)]
    return f"# lean-bridge {version}\n" + "".join(lines)


def make_tree(root: Path, files: dict[str, bytes] | None = None, manifest: str | bytes | None = THREE) -> None:
    """Makes a repo at `root`: the lakefile of `write_lakefile`, each file of `files` (`FILES` when `None`), a
    map from a path under `root` to its bytes, and the manifest file with the text or bytes `manifest`, or
    no manifest file when `manifest` is `None`."""
    write_lakefile(root)
    for name, data in (FILES if files is None else files).items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_bytes(data)
    if manifest is not None:
        (root / "scripts").mkdir(exist_ok=True)
        (root / M).write_bytes(manifest.encode("utf-8") if isinstance(manifest, str) else manifest)


def run(root: Path) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of the command on the repo at `root`."""
    return main_output(["check_copies.py", str(root)])


@contextlib.contextmanager
def watched_reads(root: Path, denied: str | None = None) -> Iterator[list[str]]:
    """Replaces `cc.file_bytes` with a function that appends the path under `root` of each file it is asked
    for to the list that this context gives, raises `PermissionError(13, "Permission denied")` for the path
    `denied`, and reads each other file."""
    real = cc.file_bytes
    seen: list[str] = []

    def file_bytes(path: Path) -> bytes:
        name = Path(path).relative_to(root).as_posix()
        seen.append(name)
        if name == denied:
            raise PermissionError(13, "Permission denied", str(path))
        return real(path)

    with mock.patch.object(cc, "file_bytes", file_bytes):
        yield seen


@contextlib.contextmanager
def watched_opens(root: Path) -> Iterator[list[str]]:
    """Replaces the builtin `open` with a function that appends the path under `root` of each file below
    `root` that it is asked for to the list that this context gives, and opens the file."""
    real = open
    seen: list[str] = []

    def opened(file: object, *args: object, **kwargs: object) -> object:
        if isinstance(file, (str, os.PathLike)) and Path(file).is_relative_to(root):
            seen.append(Path(file).relative_to(root).as_posix())
        return real(file, *args, **kwargs)

    with mock.patch("builtins.open", opened):
        yield seen


class Hash(unittest.TestCase):
    def test_sha256_hex_is_the_hash_that_sha256sum_prints(self) -> None:
        for data, expected in (
            (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
            (b'print("a")\n', "1c1c4ac5a0421f0eb043064dd07909ff116df495957319bebd4787936a23d090"),
            (b'print("b")\n', "cce35b3fdb31c5b952816c9578332b9275ca2c65edd647c63c1f1f8ea8231300"),
        ):
            with self.subTest(data=data):
                got = cc.sha256_hex(data)
                self.assertEqual(got, expected, f"{data!r}: expected {expected}, observed {got}")


class Text(unittest.TestCase):
    def test_manifest_path_is_scripts_lean_bridge_sha256(self) -> None:
        self.assertEqual(
            cc.MANIFEST, "scripts/lean-bridge.sha256", f"expected scripts/lean-bridge.sha256, observed {cc.MANIFEST}"
        )

    def test_manifest_text_is_the_version_line_and_one_line_per_path_sorted_by_code_point(self) -> None:
        got = cc.manifest_text("0.3.0", {"scripts/b.py": HB, "scripts/a.py": HA})
        self.assertEqual(got, TWO, f"expected {TWO!r}, observed {got!r}")
        got = cc.manifest_text("12.0.34", {"scripts/a.py": HA, "scripts/a-b.py": HB, "scripts/B.py": HC})
        expected = (
            "# lean-bridge 12.0.34\n"
            "e956eb6c275423e0db24118f00b351d4bf953d65e8f39c1e5ac7b97feb004c31  scripts/B.py\n"
            "cce35b3fdb31c5b952816c9578332b9275ca2c65edd647c63c1f1f8ea8231300  scripts/a-b.py\n"
            "1c1c4ac5a0421f0eb043064dd07909ff116df495957319bebd4787936a23d090  scripts/a.py\n"
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_round_trip_of_a_two_file_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root, {"scripts/b.py": B, "scripts/a.py": A}, None)
            hashes = {name: cc.sha256_hex((root / name).read_bytes()) for name in ("scripts/b.py", "scripts/a.py")}
            text = cc.manifest_text("0.3.0", hashes)
            (root / M).write_text(text, encoding="utf-8")
            version, entries, failures = cc.read_manifest(root)
            ran = run(root)
        self.assertEqual(text, TWO, f"expected {TWO!r}, observed {text!r}")
        got = (version, list(entries.items()), failures, cc.parse_manifest(text))
        pairs = [("scripts/a.py", HA), ("scripts/b.py", HB)]
        expected = ("0.3.0", pairs, [], ("0.3.0", {"scripts/a.py": HA, "scripts/b.py": HB}, []))
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertEqual(entries, hashes, f"expected the entries {hashes!r}, observed {entries!r}")
        expected_run = (0, "check_copies: ok (2 file(s), lean-bridge 0.3.0)\n", "")
        self.assertEqual(ran, expected_run, f"expected {expected_run!r}, observed {ran!r}")


class Parse(unittest.TestCase):
    def test_text_that_fits_gives_the_version_and_the_entries_in_line_order(self) -> None:
        version, entries, failures = cc.parse_manifest(THREE)
        got = (version, list(entries.items()), failures)
        pairs = [("scripts/a.py", HA), ("scripts/b.py", HB), ("scripts/sub/c.py", HC)]
        expected = ("0.3.0", pairs, [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_version_is_three_runs_of_digits(self) -> None:
        for version in ("0.3.0", "12.0.34", "00.01.002"):
            with self.subTest(version=version):
                got = cc.parse_manifest(f"# lean-bridge {version}\n{HA}  scripts/a.py\n")
                expected = (version, {"scripts/a.py": HA}, [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_first_line_of_another_form_is_one_line(self) -> None:
        for first in (
            "",
            "# lean-bridge",
            "# lean-bridge ",
            "# lean-bridge 0.3",
            "# lean-bridge 0.3.0.1",
            "# lean-bridge 0.3.0 ",
            " # lean-bridge 0.3.0",
            "#lean-bridge 0.3.0",
            "#  lean-bridge 0.3.0",
            "# lean-bridge  0.3.0",
            "# lean-bridge v0.3.0",
            "# lean-bridge 0.3.x",
            "# lean-bridge 0.3.0-rc1",
            "# lean-bridge .3.0",
            "# Lean-Bridge 0.3.0",
            "# other 0.3.0",
            "# lean-bridge 0.3.0\r",
            "﻿# lean-bridge 0.3.0",
            "# lean-bridge ٠.٣.٠",
            f"{HC}  scripts/0.py",
        ):
            with self.subTest(first=first):
                got = cc.parse_manifest(f"{first}\n{HA}  scripts/a.py\n{HB}  scripts/b.py\n")
                expected = (None, {"scripts/a.py": HA, "scripts/b.py": HB}, [FIRST])
                self.assertEqual(got, expected, f"{first!r}: expected {expected!r}, observed {got!r}")

    def test_later_line_of_another_form_is_one_line(self) -> None:
        for line in (
            "",
            " ",
            HB,
            f"{HB}  ",
            f"{HB} scripts/b.py",
            f"{HB}\tscripts/b.py",
            f"{HB} *scripts/b.py",
            f"{HB.upper()}  scripts/b.py",
            f"{HB[:-1]}  scripts/b.py",
            f"{HB}0  scripts/b.py",
            f"{HB[:-1]}g  scripts/b.py",
            f" {HB}  scripts/b.py",
            f"\\{HB}  scripts/b.py",
            "# lean-bridge 0.3.0",
            "# a comment",
            "scripts/b.py",
        ):
            with self.subTest(line=line):
                got = cc.parse_manifest(f"{HEAD}{HA}  scripts/a.py\n{line}\n{HC}  scripts/sub/c.py\n")
                failures = ["scripts/lean-bridge.sha256:3: expected `<64 hex digits>  <path>`"]
                expected = ("0.3.0", {"scripts/a.py": HA, "scripts/sub/c.py": HC}, failures)
                self.assertEqual(got, expected, f"{line!r}: expected {expected!r}, observed {got!r}")

    def test_path_of_another_form_is_the_line_of_a_line_of_another_form(self) -> None:
        for path in (
            "/scripts/b.py",
            "/",
            "scripts/../b.py",
            "../b.py",
            "scripts/..",
            "scripts/./b.py",
            "./b.py",
            ".",
            "scripts//b.py",
            "scripts/b.py/",
            "scripts\\b.py",
            "\\b.py",
            "scripts/b.py\r",
            "scripts/b\tc.py",
            "scripts/b\x1f.py",
            "scripts/b\x00.py",
            "scripts/b\x0c.py",
        ):
            with self.subTest(path=path):
                got = cc.parse_manifest(f"{HEAD}{HA}  scripts/a.py\n{HB}  {path}\n{HC}  scripts/sub/c.py\n")
                failures = ["scripts/lean-bridge.sha256:3: expected `<64 hex digits>  <path>`"]
                expected = ("0.3.0", {"scripts/a.py": HA, "scripts/sub/c.py": HC}, failures)
                self.assertEqual(got, expected, f"{path!r}: expected {expected!r}, observed {got!r}")

    def test_path_of_the_form_fits(self) -> None:
        for path in (
            "b.py",
            "scripts/b c.py",
            " b.py",
            "scripts/...",
            "scripts/b..c.py",
            "scripts/.hidden",
            "scripts/b.py.",
            "scripts/é.py",
            "scripts/\x7f.py",
            "a/b/c/d/e.py",
        ):
            with self.subTest(path=path):
                got = cc.parse_manifest(f"{HEAD}{HB}  {path}\n")
                expected = ("0.3.0", {path: HB}, [])
                self.assertEqual(got, expected, f"{path!r}: expected {expected!r}, observed {got!r}")

    def test_text_is_split_at_the_newline_character_only(self) -> None:
        for path in ("scripts/a b.py", "scripts/a\u0085b.py"):
            with self.subTest(path=path):
                got = cc.parse_manifest(f"{HEAD}{HA}  {path}\n")
                expected = ("0.3.0", {path: HA}, [])
                self.assertEqual(got, expected, f"{path!r}: expected {expected!r}, observed {got!r}")
        for path in ("scripts/a\x0cb.py", "scripts/a\x1cb.py", "scripts/a\rb.py"):
            with self.subTest(path=path):
                got = cc.parse_manifest(f"{HEAD}{HA}  {path}\n")
                expected = ("0.3.0", {}, ["scripts/lean-bridge.sha256:2: expected `<64 hex digits>  <path>`"])
                self.assertEqual(got, expected, f"{path!r}: expected {expected!r}, observed {got!r}")
        got = cc.parse_manifest(TWO.replace("\n", "\r\n"))
        failures = [
            "scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>`",
            "scripts/lean-bridge.sha256:2: expected `<64 hex digits>  <path>`",
            "scripts/lean-bridge.sha256:3: expected `<64 hex digits>  <path>`",
        ]
        expected = (None, {}, failures)
        self.assertEqual(got, expected, f"CR LF line ends: expected {expected!r}, observed {got!r}")

    def test_path_that_does_not_sort_after_the_path_of_the_line_before_it_is_one_line(self) -> None:
        for paths, failures in (
            (
                ("scripts/a.py", "scripts/a.py"),
                ["scripts/lean-bridge.sha256:3: path `scripts/a.py` does not sort after the path of line 2"],
            ),
            (
                ("scripts/b.py", "scripts/a.py"),
                ["scripts/lean-bridge.sha256:3: path `scripts/a.py` does not sort after the path of line 2"],
            ),
            (
                ("scripts/a.py", "scripts/B.py"),
                ["scripts/lean-bridge.sha256:3: path `scripts/B.py` does not sort after the path of line 2"],
            ),
            (
                ("scripts/a.py", "scripts/a-b.py"),
                ["scripts/lean-bridge.sha256:3: path `scripts/a-b.py` does not sort after the path of line 2"],
            ),
            (
                ("scripts/b.py", "scripts/a.py", "scripts/c.py"),
                ["scripts/lean-bridge.sha256:3: path `scripts/a.py` does not sort after the path of line 2"],
            ),
            (
                ("scripts/c.py", "scripts/b.py", "scripts/a.py"),
                [
                    "scripts/lean-bridge.sha256:3: path `scripts/b.py` does not sort after the path of line 2",
                    "scripts/lean-bridge.sha256:4: path `scripts/a.py` does not sort after the path of line 3",
                ],
            ),
            (
                ("scripts/a.py", "scripts/b.py", "scripts/a.py"),
                ["scripts/lean-bridge.sha256:4: path `scripts/a.py` does not sort after the path of line 3"],
            ),
            (
                ("scripts/\U0001f600.py", "scripts/～.py"),
                ["scripts/lean-bridge.sha256:3: path `scripts/～.py` does not sort after the path of line 2"],
            ),
        ):
            with self.subTest(paths=paths):
                version, entries, got = cc.parse_manifest(HEAD + "".join(f"{HA}  {path}\n" for path in paths))
                self.assertEqual(got, failures, f"{paths!r}: expected {failures!r}, observed {got!r}")
                self.assertEqual(version, "0.3.0", f"{paths!r}: expected the version 0.3.0, observed {version!r}")
                listed = sorted(entries)
                self.assertEqual(listed, sorted(set(paths)), f"expected {sorted(set(paths))!r}, observed {listed!r}")

    def test_paths_in_code_point_order_fit(self) -> None:
        for paths in (
            ("scripts/B.py", "scripts/a.py"),
            ("scripts/a-b.py", "scripts/a.py"),
            ("scripts/a.py", "scripts/a.pyc"),
            ("scripts/z.py", "scripts/é.py"),
            ("scripts/～.py", "scripts/\U0001f600.py"),
            ("scripts.py", "scripts/a.py"),
        ):
            with self.subTest(paths=paths):
                version, entries, failures = cc.parse_manifest(HEAD + "".join(f"{HA}  {path}\n" for path in paths))
                got = (version, list(entries), failures)
                expected = ("0.3.0", list(paths), [])
                self.assertEqual(got, expected, f"{paths!r}: expected {expected!r}, observed {got!r}")

    def test_path_of_two_lines_has_the_hash_of_the_first(self) -> None:
        got = cc.parse_manifest(f"{HEAD}{HA}  scripts/a.py\n{HB}  scripts/a.py\n")
        failures = ["scripts/lean-bridge.sha256:3: path `scripts/a.py` does not sort after the path of line 2"]
        expected = ("0.3.0", {"scripts/a.py": HA}, failures)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_line_after_a_line_of_another_form_gets_no_sort_line(self) -> None:
        version, entries, failures = cc.parse_manifest(f"{HEAD}{HB}  scripts/b.py\n\n{HA}  scripts/a.py\n")
        got = (version, list(entries.items()), failures)
        pairs = [("scripts/b.py", HB), ("scripts/a.py", HA)]
        expected = ("0.3.0", pairs, ["scripts/lean-bridge.sha256:3: expected `<64 hex digits>  <path>`"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_text_with_no_line_after_line_1_is_one_line(self) -> None:
        got = cc.parse_manifest("# lean-bridge 0.3.0\n")
        expected = ("0.3.0", {}, ["scripts/lean-bridge.sha256: no file line"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_text_with_no_newline_at_the_end_is_one_line(self) -> None:
        got = cc.parse_manifest(TWO[:-1])
        expected = (
            "0.3.0",
            {"scripts/a.py": HA, "scripts/b.py": HB},
            ["scripts/lean-bridge.sha256: no newline at the end"],
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_each_line_that_applies_is_given_in_line_order(self) -> None:
        for text, version, failures in (
            (
                f"bad\n{HB}  scripts/b.py\n{HA}  scripts/a.py\nx",
                None,
                [
                    "scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>`",
                    "scripts/lean-bridge.sha256:3: path `scripts/a.py` does not sort after the path of line 2",
                    "scripts/lean-bridge.sha256:4: expected `<64 hex digits>  <path>`",
                    "scripts/lean-bridge.sha256: no newline at the end",
                ],
            ),
            (
                "",
                None,
                [
                    "scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>`",
                    "scripts/lean-bridge.sha256: no file line",
                    "scripts/lean-bridge.sha256: no newline at the end",
                ],
            ),
            (
                "\n",
                None,
                [
                    "scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>`",
                    "scripts/lean-bridge.sha256: no file line",
                ],
            ),
            (
                "# lean-bridge 0.3.0",
                "0.3.0",
                ["scripts/lean-bridge.sha256: no file line", "scripts/lean-bridge.sha256: no newline at the end"],
            ),
            (
                "# lean-bridge 0.3.0\n\n",
                "0.3.0",
                ["scripts/lean-bridge.sha256:2: expected `<64 hex digits>  <path>`"],
            ),
        ):
            with self.subTest(text=text):
                got = cc.parse_manifest(text)
                got = (got[0], got[2])
                expected = (version, failures)
                self.assertEqual(got, expected, f"{text!r}: expected {expected!r}, observed {got!r}")


class ManifestFile(unittest.TestCase):
    def test_manifest_that_is_missing_is_one_line(self) -> None:
        for scripts in (True, False):
            with self.subTest(scripts=scripts), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                make_tree(root, FILES if scripts else {}, None)
                got = run(root)
                expected = (1, "scripts/lean-bridge.sha256: missing\ncheck_copies: failed (1 failure(s))\n", "")
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_manifest_that_is_not_readable_is_one_line_with_the_error_text(self) -> None:
        with self.subTest(case="a folder"), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root, manifest=None)
            (root / M).mkdir()
            got = run(root)
            expected = (
                1,
                "scripts/lean-bridge.sha256: not readable: Is a directory\ncheck_copies: failed (1 failure(s))\n",
                "",
            )
            self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        with self.subTest(case="a read that fails"), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            make_tree(root)
            with watched_reads(root, denied=M) as seen:
                got = run(root)
            expected = (
                1,
                "scripts/lean-bridge.sha256: not readable: Permission denied\ncheck_copies: failed (1 failure(s))\n",
                "",
            )
            self.assertEqual((got, seen), (expected, [M]), f"expected {(expected, [M])!r}, observed {(got, seen)!r}")

    def test_manifest_that_is_a_symlink_is_one_line_and_is_not_opened(self) -> None:
        for dangling in (False, True):
            with self.subTest(dangling=dangling), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve() / "repo"
                make_tree(root, manifest=None)
                target = root.parent / "elsewhere.sha256"
                if not dangling:
                    target.write_text(THREE, encoding="utf-8")
                (root / M).symlink_to(target)
                with watched_reads(root) as seen:
                    got = run(root)
                expected = (1, "scripts/lean-bridge.sha256: is a symlink\ncheck_copies: failed (1 failure(s))\n", "")
                self.assertEqual((got, seen), (expected, []), f"expected {(expected, [])!r}, observed {(got, seen)!r}")

    def test_manifest_that_is_not_utf8_is_one_line_and_no_form_line_follows(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root, manifest=b"\xff lean-bridge\n\n" + HA.encode("ascii") + b"  scripts/a.py")
            got = run(root)
        expected = (1, "scripts/lean-bridge.sha256: is not UTF-8\ncheck_copies: failed (1 failure(s))\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_form_lines_are_printed_in_line_order_and_no_listed_file_is_read(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            make_tree(root, manifest=f"lean-bridge 0.3.0\n{HB}  scripts/b.py\n{HB}  scripts/a.py\n\n{HC}  scripts/gone.py")
            with watched_reads(root) as seen:
                got = run(root)
        out = (
            "scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>`\n"
            "scripts/lean-bridge.sha256:3: path `scripts/a.py` does not sort after the path of line 2\n"
            "scripts/lean-bridge.sha256:4: expected `<64 hex digits>  <path>`\n"
            "scripts/lean-bridge.sha256: no newline at the end\n"
            "check_copies: failed (4 failure(s))\n"
        )
        expected = ((1, out, ""), [M])
        self.assertEqual((got, seen), expected, f"expected {expected!r}, observed {(got, seen)!r}")

    def test_manifest_with_no_file_line_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root, manifest="# lean-bridge 0.3.0\n")
            got = run(root)
        expected = (1, "scripts/lean-bridge.sha256: no file line\ncheck_copies: failed (1 failure(s))\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_one_form_line_stops_the_read_of_each_listed_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            make_tree(root, manifest=THREE[:-1])
            (root / "scripts" / "a.py").unlink()
            (root / "scripts" / "b.py").write_bytes(b"other\n")
            with watched_reads(root) as seen:
                got = run(root)
        out = "scripts/lean-bridge.sha256: no newline at the end\ncheck_copies: failed (1 failure(s))\n"
        expected = ((1, out, ""), [M])
        self.assertEqual((got, seen), expected, f"expected {expected!r}, observed {(got, seen)!r}")


class Copies(unittest.TestCase):
    def test_tree_that_fits_exits_0_with_the_count_and_the_version(self) -> None:
        for files, version, line in (
            (FILES, "0.3.0", "check_copies: ok (3 file(s), lean-bridge 0.3.0)\n"),
            ({"scripts/a.py": A}, "12.0.34", "check_copies: ok (1 file(s), lean-bridge 12.0.34)\n"),
            (
                {"README.md": A, "lean/Demo/X.lean": B, "docs/a b.md": C, "docs/é.md": b""},
                "0.3.0",
                "check_copies: ok (4 file(s), lean-bridge 0.3.0)\n",
            ),
        ):
            with self.subTest(files=sorted(files)), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                make_tree(root, files, listing(files, version))
                got = run(root)
                expected = (0, line, "")
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_tree_of_the_literal_manifest_fits(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root)
            got = run(root)
        expected = (0, "check_copies: ok (3 file(s), lean-bridge 0.3.0)\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_listed_path_behind_a_symlinked_folder_is_one_line_with_the_shortest_prefix(self) -> None:
        with (
            self.subTest(link="scripts/sub"),
            tempfile.TemporaryDirectory() as tmp,
            tempfile.TemporaryDirectory() as other,
        ):
            root = Path(tmp)
            make_tree(root, {"scripts/a.py": b"other\n", "scripts/b.py": B})
            (Path(other) / "c.py").write_bytes(C)
            (root / "scripts" / "sub").symlink_to(other, target_is_directory=True)
            got = run(root)
            out = (
                "scripts/a.py: differs from scripts/lean-bridge.sha256\n"
                "scripts/sub/c.py: is behind the symlink `scripts/sub`\n"
                "check_copies: failed (2 failure(s))\n"
            )
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
        with self.subTest(link="scripts"), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            write_lakefile(root)
            (Path(other) / "sub").mkdir()
            for name, data in (("a.py", A), ("b.py", B), ("sub/c.py", C), ("lean-bridge.sha256", THREE.encode("utf-8"))):
                (Path(other) / name).write_bytes(data)
            (root / "scripts").symlink_to(other, target_is_directory=True)
            got = run(root)
            out = (
                "scripts/a.py: is behind the symlink `scripts`\n"
                "scripts/b.py: is behind the symlink `scripts`\n"
                "scripts/sub/c.py: is behind the symlink `scripts`\n"
                "check_copies: failed (3 failure(s))\n"
            )
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
        with self.subTest(link="x and x/y"), tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            files = {"x/y/z.py": A}
            make_tree(root, {}, listing(files))
            (Path(other) / "inner").mkdir()
            (Path(other) / "inner" / "z.py").write_bytes(A)
            (Path(other) / "outer").mkdir()
            (Path(other) / "outer" / "y").symlink_to(Path(other) / "inner", target_is_directory=True)
            (root / "x").symlink_to(Path(other) / "outer", target_is_directory=True)
            got = run(root)
            out = "x/y/z.py: is behind the symlink `x`\ncheck_copies: failed (1 failure(s))\n"
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_listed_path_that_is_missing_is_one_line(self) -> None:
        with self.subTest(missing="a file"), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root)
            (root / "scripts" / "a.py").unlink()
            (root / "scripts" / "sub" / "c.py").write_bytes(b"other\n")
            got = run(root)
            out = f"scripts/a.py: missing\n{DIFFERS_C}\ncheck_copies: failed (2 failure(s))\n"
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
        with self.subTest(missing="a folder"), tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root, {}, listing({"gone/x.py": A, "y.py": B}))
            got = run(root)
            out = "gone/x.py: missing\ny.py: missing\ncheck_copies: failed (2 failure(s))\n"
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_listed_path_that_is_a_symlink_is_one_line_and_is_not_opened(self) -> None:
        for dangling in (False, True):
            with self.subTest(dangling=dangling), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve() / "repo"
                make_tree(root)
                target = root.parent / "a.py"
                if not dangling:
                    target.write_bytes(A)
                (root / "scripts" / "a.py").unlink()
                (root / "scripts" / "a.py").symlink_to(target)
                (root / "scripts" / "sub" / "c.py").write_bytes(b"other\n")
                with watched_reads(root) as seen:
                    got = run(root)
                out = f"scripts/a.py: is a symlink\n{DIFFERS_C}\ncheck_copies: failed (2 failure(s))\n"
                expected = ((1, out, ""), [M, "scripts/b.py", "scripts/sub/c.py"])
                self.assertEqual((got, seen), expected, f"expected {expected!r}, observed {(got, seen)!r}")

    def test_listed_path_that_is_no_regular_file_is_one_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root)
            (root / "scripts" / "a.py").unlink()
            (root / "scripts" / "a.py").mkdir()
            (root / "scripts" / "sub" / "c.py").write_bytes(b"other\n")
            got = run(root)
        out = f"scripts/a.py: is not a regular file\n{DIFFERS_C}\ncheck_copies: failed (2 failure(s))\n"
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_listed_file_that_is_not_readable_is_one_line_with_the_error_text(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            make_tree(root)
            (root / "scripts" / "sub" / "c.py").write_bytes(b"other\n")
            with watched_reads(root, denied="scripts/a.py"):
                got = run(root)
        out = f"scripts/a.py: not readable: Permission denied\n{DIFFERS_C}\ncheck_copies: failed (2 failure(s))\n"
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_listed_path_with_a_prefix_that_cannot_be_entered_is_one_line_with_the_error_text(self) -> None:
        long = "n" * 256
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = {"scripts/b.py/x.py": A, f"scripts/{long}/x.py": A, f"scripts/{long}.py": A, "scripts/z.py": A}
            make_tree(root, {"scripts/b.py": B, "scripts/z.py": b"other\n"}, listing(files))
            got = run(root)
        out = (
            "scripts/b.py/x.py: not readable: Not a directory\n"
            f"scripts/{long}.py: not readable: File name too long\n"
            f"scripts/{long}/x.py: not readable: File name too long\n"
            "scripts/z.py: differs from scripts/lean-bridge.sha256\n"
            "check_copies: failed (4 failure(s))\n"
        )
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_listed_file_with_other_bytes_differs_and_a_file_that_fits_gives_no_line(self) -> None:
        for data in (b'print("A")\n', b'print("a")\n\n', b'print("a")', b"", b'print("a")\r\n', b'print("a")\n\x00'):
            with self.subTest(data=data), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                make_tree(root)
                (root / "scripts" / "a.py").write_bytes(data)
                (root / "scripts" / "sub" / "c.py").write_bytes(b"other\n")
                got = run(root)
                out = (
                    "scripts/a.py: differs from scripts/lean-bridge.sha256\n"
                    "scripts/sub/c.py: differs from scripts/lean-bridge.sha256\n"
                    "check_copies: failed (2 failure(s))\n"
                )
                self.assertEqual(got, (1, out, ""), f"{data!r}: expected {(1, out, '')!r}, observed {got!r}")

    def test_file_with_carriage_returns_is_hashed_with_its_bytes(self) -> None:
        files = {"scripts/a.py": b'print("a")\r\n', "scripts/b.py": b"one\rtwo\n"}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_tree(root, files, listing(files))
            got = run(root)
        expected = (0, "check_copies: ok (2 file(s), lean-bridge 0.3.0)\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_file_that_the_manifest_does_not_list_is_not_opened(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            make_tree(root)
            (root / "scripts" / "own.py").write_bytes(b"own\n")
            (root / "scripts" / "sub" / "own.py").write_bytes(b"own\n")
            (root / "scripts" / "dangling.py").symlink_to(root / "nowhere.py")
            (root / "scripts" / "folder").mkdir()
            (root / "other.py").write_bytes(b"other\n")
            with watched_opens(root) as seen:
                got = run(root)
        expected = (
            (0, "check_copies: ok (3 file(s), lean-bridge 0.3.0)\n", ""),
            ["lean/lakefile.lean", M, "scripts/a.py", "scripts/b.py", "scripts/sub/c.py"],
        )
        self.assertEqual((got, seen), expected, f"expected {expected!r}, observed {(got, seen)!r}")

    def test_listed_paths_below_a_model_root_are_compared_and_no_lakefile_of_that_root_is_opened(self) -> None:
        linter, plant = "crates/x/model/lean/SimLint.lean", "crates/x/model/lean/SimTest/Plant/P.lean"
        files = {".github/workflows/lean-model.yml": A, linter: B, plant: C, "scripts/a.py": A}
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            make_tree(root, files, listing(files))
            with watched_opens(root) as seen:
                fits = run(root)
            (root / linter).write_bytes(b"other\n")
            (root / plant).rename(Path(other) / "P.lean")
            (root / plant).parent.rmdir()
            (root / plant).parent.symlink_to(other, target_is_directory=True)
            got = run(root)
        expected = (
            (0, "check_copies: ok (4 file(s), lean-bridge 0.3.0)\n", ""),
            ["lean/lakefile.lean", M, ".github/workflows/lean-model.yml", linter, plant, "scripts/a.py"],
            (
                1,
                "crates/x/model/lean/SimLint.lean: differs from scripts/lean-bridge.sha256\n"
                "crates/x/model/lean/SimTest/Plant/P.lean: is behind the symlink `crates/x/model/lean/SimTest/Plant`\n"
                "check_copies: failed (2 failure(s))\n",
                "",
            ),
        )
        self.assertEqual((fits, seen, got), expected, f"expected {expected!r}, observed {(fits, seen, got)!r}")


class Lakefile(unittest.TestCase):
    CASES = (
        (None, "LAKEFILE: missing"),
        ("lean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
    )

    def lines(self, lakefile: str | None, change: str) -> tuple[int, str, str]:
        """The exit code, stdout and stderr of the command on the tree of `make_tree` whose lakefile holds
        `lakefile`, or does not exist for `None`, with the path of the lakefile replaced by `LAKEFILE`. With
        `change` `copies`, `scripts/a.py` is missing and `scripts/sub/c.py` has other bytes. With `change`
        `manifest`, the manifest is missing."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            make_tree(root, manifest=None if change == "manifest" else THREE)
            path = root / "lean" / "lakefile.lean"
            path.unlink()
            if lakefile is not None:
                path.write_text(lakefile, encoding="utf-8")
            if change == "copies":
                (root / "scripts" / "a.py").unlink()
                (root / "scripts" / "sub" / "c.py").write_bytes(b"other\n")
            code, out, err = run(root)
        return code, out.replace(str(path), "LAKEFILE"), err

    def test_lakefile_that_does_not_fit_gives_its_line_and_then_the_copy_lines(self) -> None:
        for lakefile, line in self.CASES:
            with self.subTest(lakefile=lakefile):
                got = self.lines(lakefile, "copies")
                out = f"{line}\nscripts/a.py: missing\n{DIFFERS_C}\ncheck_copies: failed (3 failure(s))\n"
                self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_lakefile_that_does_not_fit_gives_its_line_and_then_the_manifest_line(self) -> None:
        for lakefile, line in self.CASES:
            with self.subTest(lakefile=lakefile):
                got = self.lines(lakefile, "manifest")
                out = f"{line}\nscripts/lean-bridge.sha256: missing\ncheck_copies: failed (2 failure(s))\n"
                self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_lakefile_that_does_not_fit_fails_a_tree_whose_copies_fit(self) -> None:
        for lakefile, line in self.CASES:
            with self.subTest(lakefile=lakefile):
                got = self.lines(lakefile, "none")
                out = f"{line}\ncheck_copies: failed (1 failure(s))\n"
                self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        got = main_output(["check_copies.py", "root", "more"])
        expected = (2, "", "Usage: check_copies.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(cc.__file__).resolve())
            write_lakefile(root)
            (root / "scripts" / "a.py").write_bytes(A)
            (root / M).write_text(f"# lean-bridge 0.3.0\n{HA}  scripts/a.py\n", encoding="utf-8")
            for script in scripts:
                with self.subTest(script=script), mock.patch.object(cc, "__file__", script):
                    got = main_output(["check_copies.py"])
                    expected = (0, "check_copies: ok (1 file(s), lean-bridge 0.3.0)\n", "")
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = main_output(["check_copies.py", str(link)])
        out = (
            f"{real / 'lean' / 'lakefile.lean'}: missing\n"
            "scripts/lean-bridge.sha256: missing\n"
            "check_copies: failed (2 failure(s))\n"
        )
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(out):
            root = Path(tmp)
            make_tree(root, {}, f"# lean-bridge 0.3.0\n{HA}  scripts/é.py\n")
            code = cc.main(["check_copies.py", str(root)])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"scripts/\\xe9.py: missing\ncheck_copies: failed (1 failure(s))\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThisRepo(unittest.TestCase):
    def test_the_command_with_the_default_root_passes_on_the_manifest_of_this_repo_or_reports_that_it_has_none(
        self,
    ) -> None:
        manifest = REPO / "scripts" / "lean-bridge.sha256"
        got = main_output(["check_copies.py"])
        if not os.path.lexists(manifest):
            expected = (1, "scripts/lean-bridge.sha256: missing\ncheck_copies: failed (1 failure(s))\n", "")
            self.assertEqual(got, expected, f"no manifest: expected {expected!r}, observed {got!r}")
            return
        lines = manifest.read_text(encoding="utf-8").removesuffix("\n").split("\n")
        version = lines[0].removeprefix("# lean-bridge ")
        listed = [line[66:] for line in lines[1:]]
        expected = (0, f"check_copies: ok ({len(listed)} file(s), lean-bridge {version})\n", "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        for name in ("scripts/check_copies.py", "scripts/test_check_copies.py"):
            with self.subTest(name=name):
                self.assertIn(name, listed, f"expected the path {name} in the manifest, observed {listed}")


if __name__ == "__main__":
    unittest.main()
