#!/usr/bin/env python3
"""Unit tests for check_fingerprints (no Lean needed)."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_fingerprints as cf  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_script, tree_bytes, write_lakefile  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
SCRIPT = "check_fingerprints.py"
TABLE_HEAD = "| Lean id | Rust test | anchor |\n|---|---|---|\n"
TABLE = TABLE_HEAD + "| Demo.t | x | y |\n| Demo.u | x | y |\n| mathlib:Nat.add_comm | — | — |\n"
TOOLCHAIN = "leanprover/lean4:v4.36.0\n"
REQUIRE = 'require "leanprover-community" / "mathlib" @ git "v4.36.0"\n'
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
UPSTREAM_REV = "128f5276db44e5ca7faaa81fdea0a13c66752b02"
HEADER = ["# lean-bridge fingerprints 1", "# lean leanprover/lean4:v4.36.0", f"# mathlib v4.36.0 {REV}"]
UPSTREAM_PIN = f"# Upstream v0.5.8 {UPSTREAM_REV}"
UPSTREAM = {"name": "Upstream", "subDir": "lean", "inputRev": "v0.5.8", "rev": UPSTREAM_REV}
D = "Demo.d\tdef\t13\tT Demo.d"
E = "Demo.e\tdef\t14\tT Demo.e"
T = "Demo.t\ttheorem\t11\tT Demo.t"
U = "Demo.u\ttheorem\t12\tT Demo.u"
N = "Nat.add_comm\ttheorem\t15\tT Nat.add_comm"
GREEN_LINES = [D, E, T, U, N]
ROWS = ["ROW\town\tDemo.t\tDemo.t", "ROW\town\tDemo.u\tDemo.u", "ROW\tmathlib\tNat.add_comm\tNat.add_comm"]
OK = "check_fingerprints: ok (5 line(s))\n"
PORT_SHA256 = "f5d934046da8824f40d8424684d5e22d750f3e28d40796c934367547becae30d"
LICENSE_SHA256 = "5d918028533f6fc0c9d5efab85bf6bd2e6d2dfea0be98d95be109722018cf193"
NOTICE = """# The Lean declarations userNameOf, hasInternalPrefix, ownerOf, readByName,
# levelHash, exprHash, constHash, declHash, isReported, auxSuffixes,
# nameComponentStrings, declarationLeaf, isAuxiliary, moduleNameOf?,
# isSyntheticCompanionLeaf and kindOf of the probe text below are taken from
# CausalSmith/StatementScan.lean and LibraryIndexCore.lean of
# https://github.com/Jiyuan-Tan/CausalSmith at commit
# a7085d88d2e4b30003db7097ca374f4718da0f01.
#
#   Causalean
#   Copyright 2026 Jiyuan Tan
#   This product includes software developed as part of the Causalean project
#   (https://github.com/Jiyuan-Tan/CausalSmith).
#
# Licensed under the Apache License, Version 2.0. The text of the license is
# at the end of this file.
#
# Changes: exprHash, constHash and declHash are `partial def` in place of
# `unsafe def`; the table of seen subterms has the key `ExprStructEq` in
# place of `ptrAddrUnsafe`; `main` is replaced by the walk of the rows.
"""
LICENSE_MARK = """# The license of the Lean declarations that the notice at the head of this
# file names. Each line below is `# ` and a line of the license text, or `#`
# for an empty line of it.
#
"""


def lock(lines: list[str] | None = None, header: list[str] | None = None) -> str:
    """The text of a tracked file: each line of `header`, `HEADER` by default, then each line of `lines`,
    `GREEN_LINES` by default, each ended by a newline."""
    return "".join(f"{row}\n" for row in [*(HEADER if header is None else header), *(GREEN_LINES if lines is None else lines)])


GREEN = lock()


def line(member_id: str, kind: str, digits: str, deps: str = "", text: str | None = None, name: str | None = None) -> str:
    """A `LINE` row of the probe. The name is the id and the print is `T <id>` by default."""
    return "\t".join(("LINE", member_id, name or member_id, kind, digits, deps, text or f"T {member_id}"))


LINES = [
    line("Demo.t", "theorem", "11", "Demo.d"),
    line("Demo.u", "theorem", "12", "Demo.d,Demo.e"),
    line("Nat.add_comm", "theorem", "15"),
    line("Demo.d", "def", "13"),
    line("Demo.e", "def", "14"),
]


def output(*rows: str, end: str | None = None) -> str:
    """The probe output with the rows `rows`, `ROWS` and `LINES` by default, and an `END` row that holds
    `end`, the number of `LINE` rows by default."""
    rows = rows or (*ROWS, *LINES)
    count = str(sum(1 for row in rows if row.startswith("LINE\t"))) if end is None else end
    return "".join(f"{row}\n" for row in (*rows, f"END\t{count}"))


def tree() -> cf.Tree:
    """The tree that `output()` gives over `TABLE`."""
    lines = {row.split("\t")[0]: cf.Line(*row.split("\t")) for row in GREEN_LINES}
    deps = {"Demo.t": ("Demo.d",), "Demo.u": ("Demo.d", "Demo.e"), "Nat.add_comm": (), "Demo.d": (), "Demo.e": ()}
    rows = {"Demo.t": "Demo.t", "Demo.u": "Demo.u", "mathlib:Nat.add_comm": "Nat.add_comm"}
    return cf.Tree(list(HEADER), lines, deps, rows)


def manifest(*packages: dict[str, object], mathlib: bool = True) -> str:
    """The text of a Lake manifest with the package `mathlib`, unless `mathlib` is false, and `packages`."""
    first = [{"name": "mathlib", "subDir": None, "inputRev": "v4.36.0", "rev": REV}] if mathlib else []
    return json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [*first, *packages]})


def build(
    root: Path,
    table: str | None = TABLE,
    facts: str | None = None,
    manifest_text: str | None = None,
    toolchain: str | None = TOOLCHAIN,
    stack: tuple[str, ...] = (),
    require: str = REQUIRE,
) -> None:
    """The repo tree of one case: the lakefile of `Demo` with the text `require` before it,
    `lean/lean-toolchain` with `toolchain`, `lean/lake-manifest.json` with `manifest_text`, `manifest()` by default, THEOREM_MAP.md with `table`,
    lean-bridge.toml with `facts`, and for each name of `stack` the lakefile of that library in
    `lean/.lake/packages/<name>/lean`. `None` writes no such file."""
    lakefile = write_lakefile(root)
    lakefile.write_text(require + lakefile.read_text(encoding="utf-8"), encoding="utf-8")
    if toolchain is not None:
        (root / "lean" / "lean-toolchain").write_text(toolchain, encoding="utf-8")
    (root / "lean" / "lake-manifest.json").write_text(manifest() if manifest_text is None else manifest_text, encoding="utf-8")
    if table is not None:
        (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
    if facts is not None:
        (root / "lean-bridge.toml").write_text(facts, encoding="utf-8")
    for name in stack:
        write_lakefile(root / "lean" / ".lake" / "packages" / name, name)


def lake(stdout: str, code: int = 0, stderr: str = "", calls: list[list[str]] | None = None, probes: list[str] | None = None, fresh: int = 0):
    """A `run_lake` whose build check exits `fresh` with the stderr `stale` when `fresh` is not 0, and whose
    probe run exits `code` with `stdout` and `stderr`. It adds each call, without the path of the probe, to
    `calls` and the text of each probe to `probes`."""

    def fake_run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        if calls is not None:
            calls.append(args[:-1] if args[0] == "env" else args)
        if args[0] == "env":
            if probes is not None:
                probes.append(Path(args[2]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(["lake", *args], code, stdout, stderr)
        return subprocess.CompletedProcess(["lake", *args], fresh, "", "stale" if fresh else "")

    return fake_run_lake


def main_output(argv: list[str], run_lake=None) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `cf.main(argv)` with `run_lake` as `pa.run_lake`, `lake(output())`
    by default."""
    out, err = io.StringIO(), io.StringIO()
    patch = mock.patch.object(cf.pa, "run_lake", run_lake or lake(output()))
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err), patch:
        code = cf.main(argv)
    return code, out.getvalue(), err.getvalue()


def run_mode(
    text: str | bytes | None, *flags: str, run_lake=None, mode: int | None = None, **case: object
) -> tuple[tuple[int, str, str], bytes | None, set[str]]:
    """Runs `cf.main` with `flags` on the tree of `build(**case)` with `text` as THEOREM_MAP.lock; `None`
    writes no such file, and `mode` gives it those permission bits. Returns the result of `main_output` with
    the path of the root and a `/` cut from stdout, the bytes of THEOREM_MAP.lock after the run, and the
    paths under the root whose bytes or presence changed."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        build(root, **case)
        if text is not None:
            (root / cf.LOCK).write_bytes(text.encode("utf-8") if isinstance(text, str) else text)
        if mode is not None:
            os.chmod(root / cf.LOCK, mode)
        before = tree_bytes(root)
        code, out, err = main_output([SCRIPT, *flags, str(root)], run_lake)
        after = tree_bytes(root)
        changed = {path for path in set(before) | set(after) if before.get(path, b"-") != after.get(path, b"-")}
        return (code, out.replace(f"{root}/", ""), err), after.get(cf.LOCK), changed


def failed(*failures: str, count: int = 5) -> tuple[int, str, str]:
    """The result of a run that prints `failures` and the `failure(s)` line over `count` line(s)."""
    lines = [*failures, f"check_fingerprints: {len(failures)} failure(s) over {count} line(s)"]
    return 1, "".join(f"{row}\n" for row in lines), ""


class States(unittest.TestCase):
    def assert_check(self, text: str | bytes | None, *failures: str, **case: object) -> None:
        got, after, changed = run_mode(text, **case)
        expected = failed(*failures) if failures else (0, OK, "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertEqual(changed, set(), f"expected no changed path, observed {changed}")

    def test_file_with_the_bytes_of_the_output_passes(self) -> None:
        self.assert_check(GREEN)

    def test_member_with_no_line_is_no_tracked_line(self) -> None:
        self.assert_check(lock([D, T, U, N]), "THEOREM_MAP.lock: no tracked line: `Demo.e` (def, hash 14)")

    def test_line_with_another_hash_is_changed_and_names_the_rows_whose_closure_holds_it(self) -> None:
        for lines, number, member, held in (
            ([D.replace("13", "99"), E, T, U, N], 4, "Demo.d", "`Demo.t`, `Demo.u`"),
            ([D, E.replace("14", "99"), T, U, N], 5, "Demo.e", "`Demo.u`"),
            ([D, E, T.replace("11", "99"), U, N], 6, "Demo.t", "`Demo.t`"),
            ([D, E, T, U, N.replace("15", "99")], 8, "Nat.add_comm", "`mathlib:Nat.add_comm`"),
        ):
            with self.subTest(member=member):
                tree_hash = dict(row.split("\t")[::2][:2] for row in GREEN_LINES)[member]
                self.assert_check(
                    lock(lines),
                    f"THEOREM_MAP.lock:{number}: changed: `{member}`: the hash is 99 in the file and {tree_hash} in "
                    f"the tree; rows whose closure holds it: {held}",
                )

    def test_line_with_another_hash_and_another_kind_and_print_is_one_changed_line(self) -> None:
        self.assert_check(
            lock(["Demo.d\ttheorem\t99\tother", E, T, U, N]),
            "THEOREM_MAP.lock:4: changed: `Demo.d`: the hash is 99 in the file and 13 in the tree; "
            "rows whose closure holds it: `Demo.t`, `Demo.u`",
        )

    def test_line_with_the_hash_of_the_tree_and_another_kind_or_print_is_stale(self) -> None:
        kind = "the kind is `theorem` in the file and `def` in the tree"
        text = "the print is `T Demo.x` in the file and `T Demo.d` in the tree"
        for row, what in (
            ("Demo.d\ttheorem\t13\tT Demo.d", kind),
            ("Demo.d\tdef\t13\tT Demo.x", text),
            ("Demo.d\ttheorem\t13\tT Demo.x", f"{kind}; {text}"),
        ):
            with self.subTest(row=row):
                self.assert_check(lock([row, E, T, U, N]), f"THEOREM_MAP.lock:4: stale: `Demo.d`: {what}")

    def test_header_line_after_the_first_that_is_not_the_line_of_the_tree_is_stale(self) -> None:
        lean, mathlib = HEADER[1], HEADER[2]
        old_lean, old_mathlib = "# lean leanprover/lean4:v4.35.0", "# mathlib v4.35.0 " + "0" * 40
        stale = "THEOREM_MAP.lock:{}: stale: the header line is {}, and the tree gives {}"
        for header, failures in (
            ([HEADER[0], old_lean, mathlib], [stale.format(2, f"`{old_lean}`", f"`{lean}`")]),
            ([HEADER[0], lean, old_mathlib], [stale.format(3, f"`{old_mathlib}`", f"`{mathlib}`")]),
            ([HEADER[0], lean], [stale.format(3, "no line", f"`{mathlib}`")]),
            ([*HEADER, UPSTREAM_PIN], [stale.format(4, f"`{UPSTREAM_PIN}`", "no line")]),
            ([HEADER[0], mathlib, lean], [stale.format(2, f"`{mathlib}`", f"`{lean}`"), stale.format(3, f"`{lean}`", f"`{mathlib}`")]),
            ([HEADER[0], lean, mathlib + " "], [stale.format(3, f"`{mathlib} `", f"`{mathlib}`")]),
        ):
            with self.subTest(header=header):
                self.assert_check(lock(header=header), *failures)

    def test_pin_of_a_stack_library_that_moved_is_stale(self) -> None:
        moved = {**UPSTREAM, "inputRev": "v0.5.9", "rev": "9" * 40}
        case = {"facts": 'stack_libraries = ["Upstream"]\n', "manifest_text": manifest(moved), "stack": ("Upstream",)}
        self.assert_check(
            lock(header=[*HEADER, UPSTREAM_PIN]),
            f"THEOREM_MAP.lock:4: stale: the header line is `{UPSTREAM_PIN}`, and the tree gives `# Upstream v0.5.9 {'9' * 40}`",
            **case,
        )
        self.assert_check(lock(header=[*HEADER, f"# Upstream v0.5.9 {'9' * 40}"]), **case)

    def test_line_whose_id_is_the_id_of_no_member_is_no_statement(self) -> None:
        self.assert_check(
            lock([D, E, T, U, "Demo.z\tdef\t1\tT", N]),
            "THEOREM_MAP.lock:8: no statement: `Demo.z` is no member of the closure",
        )

    def test_line_with_another_field_count_is_malformed(self) -> None:
        missing = "THEOREM_MAP.lock: no tracked line: `Demo.e` (def, hash 14)"
        for row, count in (("Demo.e\tdef\t14", 3), ("Demo.e\tdef\t14\tT Demo.e\tmore", 5), ("", 1), ("# lean x", 1)):
            with self.subTest(row=row):
                self.assert_check(
                    lock([D, row, T, U, N]),
                    f"THEOREM_MAP.lock:5: malformed: {count} field(s) between tabs, expected 4",
                    missing,
                )

    def test_line_with_the_id_of_an_earlier_line_is_malformed_and_is_not_compared(self) -> None:
        self.assert_check(
            lock([D, "Demo.d\tdef\t99\tother", E, T, U, N]),
            "THEOREM_MAP.lock:5: malformed: duplicate id `Demo.d` (first at line 4)",
        )

    def test_line_whose_id_is_before_the_id_of_the_line_before_it_is_malformed(self) -> None:
        self.assert_check(
            lock([E, D, T, U, N]), "THEOREM_MAP.lock:5: malformed: `Demo.d` is not after `Demo.e` in the order of the ids"
        )
        self.assert_check(
            lock([D, E, T, U, N, "Demo.z\tdef\t1\tT"]),
            "THEOREM_MAP.lock:9: malformed: `Demo.z` is not after `Nat.add_comm` in the order of the ids",
            "THEOREM_MAP.lock:9: no statement: `Demo.z` is no member of the closure",
        )

    def test_last_line_with_no_newline_is_malformed(self) -> None:
        self.assert_check(GREEN[:-1], "THEOREM_MAP.lock:8: malformed: no newline ends the last line")
        self.assert_check(
            GREEN + "x",
            "THEOREM_MAP.lock:9: malformed: no newline ends the last line",
            "THEOREM_MAP.lock:9: malformed: 1 field(s) between tabs, expected 4",
        )

    def test_first_line_that_is_no_format_line_is_one_line_and_no_line_is_compared(self) -> None:
        rest = lock(["Demo.d\tdef\t99\tother", "Demo.e\tdef"], header=["# lean other"])
        for first in ("", "x", "# lean-bridge fingerprints", "# lean-bridge fingerprints 1 ", " # lean-bridge fingerprints 1", "# lean-bridge fingerprints one", "#lean-bridge fingerprints 1"):
            with self.subTest(first=first):
                self.assert_check(
                    f"{first}\n{rest}", "THEOREM_MAP.lock:1: malformed: the first line is not `# lean-bridge fingerprints <n>`"
                )
        self.assert_check("", "THEOREM_MAP.lock:1: malformed: the first line is not `# lean-bridge fingerprints <n>`")

    def test_format_number_other_than_the_one_of_the_script_is_one_line_and_no_line_is_compared(self) -> None:
        rest = lock(["Demo.d\tdef\t99\tother", "Demo.e\tdef"], header=["# lean other"])
        for number in ("2", "0", "01", "11"):
            with self.subTest(number=number):
                self.assert_check(
                    f"# lean-bridge fingerprints {number}\n{rest}",
                    f"THEOREM_MAP.lock:1: format {number}, and this script reads and writes format 1; no line is compared",
                )
        self.assertEqual(cf.FORMAT, "1", f"observed {cf.FORMAT!r}")

    def test_file_that_is_missing_or_is_not_read_is_one_line(self) -> None:
        self.assert_check(None, "THEOREM_MAP.lock: missing; `--init` makes the first write")
        self.assert_check(GREEN.encode("utf-8") + b"\xff\n", "THEOREM_MAP.lock: is not UTF-8")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            (root / cf.LOCK).mkdir()
            got = main_output([SCRIPT, str(root)])
        expected = failed(f"{root / cf.LOCK}: cannot be read (IsADirectoryError)")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_each_difference_is_one_line_in_the_order_malformed_header_ids(self) -> None:
        text = lock(["Demo.d\tdef\t99\tT Demo.d", "Demo.a\tdef\t1\tT", "Demo.t\tdef\t11\tT Demo.t", "broken", U], header=[*HEADER, "# x"])
        self.assert_check(
            text,
            "THEOREM_MAP.lock:6: malformed: `Demo.a` is not after `Demo.d` in the order of the ids",
            "THEOREM_MAP.lock:8: malformed: 1 field(s) between tabs, expected 4",
            "THEOREM_MAP.lock:4: stale: the header line is `# x`, and the tree gives no line",
            "THEOREM_MAP.lock:6: no statement: `Demo.a` is no member of the closure",
            "THEOREM_MAP.lock:5: changed: `Demo.d`: the hash is 99 in the file and 13 in the tree; rows whose closure holds it: `Demo.t`, `Demo.u`",
            "THEOREM_MAP.lock: no tracked line: `Demo.e` (def, hash 14)",
            "THEOREM_MAP.lock:7: stale: `Demo.t`: the kind is `def` in the file and `theorem` in the tree",
            "THEOREM_MAP.lock: no tracked line: `Nat.add_comm` (theorem, hash 15)",
        )


class ByteIdentity(unittest.TestCase):
    def test_each_edit_of_one_character_of_a_green_file_fails(self) -> None:
        self.assertEqual(cf.compare(tree(), cf.parse_lock(GREEN)), [], "expected no failure on the green text")
        self.assertEqual(cf.render(tree().header, tree().lines), GREEN, "expected the green text from `render`")
        passed: list[str] = []
        edits = 0
        for place in range(len(GREEN) + 1):
            texts = [GREEN[:place] + new + GREEN[place:] for new in ("x", "\t", "\n", "#", "1", " ")]
            if place < len(GREEN):
                texts.append(GREEN[:place] + GREEN[place + 1 :])
                texts.extend(GREEN[:place] + new + GREEN[place + 1 :] for new in ("x", "\t", "\n", "1") if new != GREEN[place])
            for text in texts:
                edits += 1
                if not cf.compare(tree(), cf.parse_lock(text)):
                    passed.append(text)
        self.assertEqual(passed, [], f"expected a failure for each of {edits} edits, observed none for {passed!r}")

    def test_file_that_passes_holds_the_bytes_of_the_output(self) -> None:
        got, after, changed = run_mode(None, cf.INIT)
        self.assertEqual((got, after, changed), ((0, "check_fingerprints: wrote THEOREM_MAP.lock (5 line(s))\n", ""), GREEN.encode("utf-8"), {cf.LOCK}))
        for text in (GREEN, GREEN.replace("\n", "\r\n"), GREEN.replace("\t", "  "), GREEN + "\n", "\ufeff" + GREEN, GREEN.replace("# lean ", "#  lean ")):
            with self.subTest(text=text):
                got = run_mode(text)[0]
                self.assertEqual(got[0] == 0, text == GREEN, f"{text!r}: observed {got!r}")


class Init(unittest.TestCase):
    def test_init_writes_the_output_with_the_permission_bits_of_a_new_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            got = main_output([SCRIPT, cf.INIT, str(root)])
            path = root / cf.LOCK
            written = path.read_bytes()
            bits = stat.S_IMODE(path.stat().st_mode)
            names = sorted(p.name for p in root.iterdir())
            checked = main_output([SCRIPT, str(root)])
        mask = os.umask(0)
        os.umask(mask)
        expected = ((0, "check_fingerprints: wrote THEOREM_MAP.lock (5 line(s))\n", ""), GREEN.encode("utf-8"), 0o666 & ~mask)
        self.assertEqual((got, written, bits), expected, f"expected {expected!r}, observed {(got, written, bits)!r}")
        self.assertEqual(names, ["THEOREM_MAP.lock", "THEOREM_MAP.md", "lean"], f"observed {names}")
        self.assertEqual(checked, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {checked!r}")

    def test_init_over_a_path_that_is_taken_writes_nothing_and_runs_no_lake(self) -> None:
        for kind in ("file", "green", "folder", "dangling"):
            calls: list[list[str]] = []
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                build(root)
                path = root / cf.LOCK
                if kind == "folder":
                    path.mkdir()
                elif kind == "dangling":
                    os.symlink("missing.lock", path)
                else:
                    path.write_text(GREEN if kind == "green" else "other\n", encoding="utf-8")
                before = tree_bytes(root)
                got = main_output([SCRIPT, cf.INIT, str(root)], lake(output(), calls=calls))
                after = tree_bytes(root)
                expected = failed(f"{path}: exists; `--init` makes the first write and replaces no file", count=0)
                self.assertEqual((got, calls), (expected, []), f"expected {(expected, [])!r}, observed {(got, calls)!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_init_over_a_path_that_cannot_be_examined_writes_nothing_and_runs_no_lake(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on the path of THEOREM_MAP.lock, which no file
        has."""
        calls: list[list[str]] = []
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            path = root / cf.LOCK
            before = tree_bytes(root)
            with denied(path, link=True):
                got = main_output([SCRIPT, cf.INIT, str(root)], lake(output(), calls=calls))
            after = tree_bytes(root)
        expected = failed(f"{path}: cannot be read (PermissionError)", count=0)
        self.assertEqual((got, calls), (expected, []), f"expected {(expected, [])!r}, observed {(got, calls)!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_init_with_a_tree_failure_writes_nothing(self) -> None:
        got, after, changed = run_mode(None, cf.INIT, run_lake=lake(output(*ROWS, *LINES, end="4")))
        expected = failed("probe printed 5 LINE row(s) and its END row holds 4", count=0)
        self.assertEqual((got, after, changed), (expected, None, set()), f"observed {(got, after, changed)!r}")


MIXED_HEADER = [HEADER[0], HEADER[1], "# mathlib v4.35.0 " + "0" * 40]
D_CHANGED = "Demo.d\ttheorem\t99\tother print"
T_CHANGED = "Demo.t\ttheorem\t97\tT Demo.t"
U_STALE = "Demo.u\tdef\t12\told print"
Z_GONE = "Demo.z\tdef\t1\tT"
MIXED = lock([D_CHANGED, T_CHANGED, U_STALE, Z_GONE, N], header=MIXED_HEADER)


class Accept(unittest.TestCase):
    def test_accept_writes_the_line_of_each_given_id_and_keeps_each_other_line_and_the_header(self) -> None:
        got, after, changed = run_mode(MIXED, cf.ACCEPT, "Demo.d,Demo.e", mode=0o600)
        expected = (
            (0, "check_fingerprints: accepted 2 line(s) of THEOREM_MAP.lock\n", ""),
            lock([D, E, T_CHANGED, U_STALE, Z_GONE, N], header=MIXED_HEADER).encode("utf-8"),
            {cf.LOCK},
        )
        self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_accept_keeps_the_permission_bits_of_the_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            path = root / cf.LOCK
            path.write_text(MIXED, encoding="utf-8")
            os.chmod(path, 0o600)
            code = main_output([SCRIPT, cf.ACCEPT, "Demo.e", str(root)])[0]
            bits = stat.S_IMODE(path.stat().st_mode)
        self.assertEqual((code, bits), (0, 0o600), f"expected (0, 0o600), observed ({code}, {bits:o})")

    def test_accept_of_an_id_whose_line_has_the_hash_of_the_tree_fails_and_writes_nothing(self) -> None:
        refused = "`{}`: line {} of THEOREM_MAP.lock has the hash of the tree, {}; `--accept` writes a line with no tracked line or with another hash"
        for ids, failures in (
            ("Demo.u", [refused.format("Demo.u", 6, 12)]),
            ("Nat.add_comm", [refused.format("Nat.add_comm", 8, 15)]),
            ("Demo.d,Demo.u,Demo.e", [refused.format("Demo.u", 6, 12)]),
        ):
            with self.subTest(ids=ids):
                got, after, changed = run_mode(MIXED, cf.ACCEPT, ids)
                expected = (failed(*failures), MIXED.encode("utf-8"), set())
                self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_accept_of_an_id_that_is_no_member_fails_and_writes_nothing(self) -> None:
        refused = "`{}`: is no member of the closure, and `--accept` writes the line of a member"
        for ids, failures in (
            ("Demo.z", [refused.format("Demo.z")]),
            ("Demo.d,Demo.nope,mathlib:Nat.add_comm", [refused.format("Demo.nope"), refused.format("mathlib:Nat.add_comm")]),
        ):
            with self.subTest(ids=ids):
                got, after, changed = run_mode(MIXED, cf.ACCEPT, ids)
                expected = (failed(*failures), MIXED.encode("utf-8"), set())
                self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_id_given_twice_counts_one_time(self) -> None:
        got, after, _ = run_mode(lock([D, T, U, N]), cf.ACCEPT, "Demo.e,Demo.e")
        expected = ((0, "check_fingerprints: accepted 1 line(s) of THEOREM_MAP.lock\n", ""), GREEN.encode("utf-8"))
        self.assertEqual((got, after), expected, f"expected {expected!r}, observed {(got, after)!r}")


class Refresh(unittest.TestCase):
    def test_refresh_rewrites_the_header_and_each_stale_line_removes_each_line_of_no_member_and_keeps_the_others(self) -> None:
        got, after, changed = run_mode(MIXED, cf.REFRESH)
        done = "check_fingerprints: refreshed THEOREM_MAP.lock (1 line(s) rewritten, 1 line(s) removed, 1 header line(s) changed)\n"
        expected = ((0, done, ""), lock([D_CHANGED, T_CHANGED, U, N]).encode("utf-8"), {cf.LOCK})
        self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_refresh_of_a_file_with_the_bytes_to_write_does_not_write(self) -> None:
        for text in (GREEN, lock([D_CHANGED, T_CHANGED, U, N])):
            with self.subTest(text=text), mock.patch.object(cf, "write_text", side_effect=AssertionError("a write ran")):
                got, after, changed = run_mode(text, cf.REFRESH)
                done = "check_fingerprints: refreshed THEOREM_MAP.lock (0 line(s) rewritten, 0 line(s) removed, 0 header line(s) changed)\n"
                expected = ((0, done, ""), text.encode("utf-8"), set())
                self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_refresh_then_accept_of_each_failing_id_gives_the_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            (root / cf.LOCK).write_text(MIXED, encoding="utf-8")
            codes = [main_output([SCRIPT, *flags, str(root)])[0] for flags in ([cf.REFRESH], [cf.ACCEPT, "Demo.d,Demo.e,Demo.t"], [])]
            after = (root / cf.LOCK).read_text(encoding="utf-8")
        self.assertEqual((codes, after), ([0, 0, 0], GREEN), f"expected {([0, 0, 0], GREEN)!r}, observed {(codes, after)!r}")


class WriteRefusals(unittest.TestCase):
    def test_accept_and_refresh_write_nothing_on_a_file_that_is_missing_malformed_or_of_another_format(self) -> None:
        first = "THEOREM_MAP.lock:1: malformed: the first line is not `# lean-bridge fingerprints <n>`"
        other = "THEOREM_MAP.lock:1: format 2, and this script reads and writes format 1; no line is compared"
        for flags in ([cf.ACCEPT, "Demo.e"], [cf.REFRESH]):
            for text, failures in (
                (None, ["THEOREM_MAP.lock: missing; `--init` makes the first write"]),
                (lock([D, T, U, N])[:-1], ["THEOREM_MAP.lock:7: malformed: no newline ends the last line"]),
                (lock([D, "broken", T, U, N]), ["THEOREM_MAP.lock:5: malformed: 1 field(s) between tabs, expected 4"]),
                (lock([D, D, T, U, N]), ["THEOREM_MAP.lock:5: malformed: duplicate id `Demo.d` (first at line 4)"]),
                (lock([T, D, U, N]), ["THEOREM_MAP.lock:5: malformed: `Demo.d` is not after `Demo.t` in the order of the ids"]),
                (lock([D, T, U, N], header=HEADER[1:]), [first]),
                (lock([D, T, U, N], header=["# lean-bridge fingerprints 2", *HEADER[1:]]), [other]),
                (b"\xff", ["THEOREM_MAP.lock: is not UTF-8"]),
            ):
                with self.subTest(flags=flags, text=text):
                    got, after, changed = run_mode(text, *flags)
                    before = text.encode("utf-8") if isinstance(text, str) else text
                    expected = (failed(*failures), before, set())
                    self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_tracked_file_whose_path_cannot_be_examined_is_one_line_and_is_not_written_in_each_mode_but_show(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on the path of THEOREM_MAP.lock, which holds
        `MIXED`."""
        shown = lake(output(*ROWS, *LINES, *Show.SHOWN))
        for flags, run_lake in (([], None), ([cf.ACCEPT, "Demo.e"], None), ([cf.REFRESH], None), ([cf.SHOW, "Demo.t"], shown)):
            with self.subTest(flags=flags), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                build(root)
                path = root / cf.LOCK
                path.write_text(MIXED, encoding="utf-8")
                with denied(path, link=True):
                    got = main_output([SCRIPT, *flags, str(root)], run_lake)
                kept = path.read_text(encoding="utf-8")
                expected = failed(f"{path}: cannot be read (PermissionError)")
                if flags[:1] == [cf.SHOW]:
                    expected = (0, "Demo.t\ttype\t@Z Demo.d\nDemo.t\tvalue\t-\ncheck_fingerprints: ok (1 id(s) shown)\n", "")
                self.assertEqual((got, kept), (expected, MIXED), f"expected {(expected, MIXED)!r}, observed {(got, kept)!r}")

    def test_each_write_mode_writes_nothing_on_a_tree_failure(self) -> None:
        twice = output(*ROWS, *LINES, line("Demo.t", "theorem", "11", name="_private.Demo.A.0.Demo.t"))
        failure = "`Demo.t`: the user name of 2 members of the closure (`Demo.t`, `_private.Demo.A.0.Demo.t`)"
        for flags, text in (([cf.INIT], None), ([cf.ACCEPT, "Demo.e"], MIXED), ([cf.REFRESH], MIXED), ([cf.SHOW, "Demo.t"], MIXED), ([], MIXED)):
            with self.subTest(flags=flags):
                got, after, changed = run_mode(text, *flags, run_lake=lake(twice))
                expected = (failed(failure, count=0), None if text is None else text.encode("utf-8"), set())
                self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")

    def test_write_that_raises_keeps_the_file_and_leaves_no_temporary_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / cf.LOCK
            path.write_text("before\n", encoding="utf-8")
            with mock.patch.object(cf.os, "replace", side_effect=OSError("no replace")), self.assertRaises(OSError):
                cf.write_text(path, "after\n")
            got = tree_bytes(Path(tmp))
        self.assertEqual(got, {cf.LOCK: b"before\n"}, f"observed {got!r}")


class Show(unittest.TestCase):
    SHOWN = [
        "SHOW\tDemo.d\ttype\t@X Nat",
        "SHOW\tDemo.d\tvalue\t@Y Nat",
        "SHOW\tDemo.t\ttype\t@Z Demo.d",
        "SHOW\tDemo.t\tvalue\t-",
    ]

    def test_show_prints_the_explicit_prints_of_each_given_id_and_reads_no_tracked_file(self) -> None:
        probes: list[str] = []
        for text in (None, "not a tracked file"):
            with self.subTest(text=text):
                got, after, changed = run_mode(text, cf.SHOW, "Demo.t,Demo.d,Demo.t", run_lake=lake(output(*ROWS, *LINES, *self.SHOWN), probes=probes))
                shown = "Demo.t\ttype\t@Z Demo.d\nDemo.t\tvalue\t-\nDemo.d\ttype\t@X Nat\nDemo.d\tvalue\t@Y Nat\n"
                expected = ((0, shown + "check_fingerprints: ok (2 id(s) shown)\n", ""), None if text is None else text.encode("utf-8"), set())
                self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")
        end = '#eval fingerprintMain [`Demo] ["Demo.t", "Demo.u"] ["Nat.add_comm"] ["Demo.t", "Demo.d"]\n'
        self.assertEqual([p[-len(end) :] for p in probes], [end, end], f"expected the end {end!r}, observed {[p[-len(end):] for p in probes]!r}")

    def test_show_of_an_id_that_is_no_member_or_has_no_show_row_fails(self) -> None:
        got = run_mode(None, cf.SHOW, "Demo.nope,Demo.e,Demo.d", run_lake=lake(output(*ROWS, *LINES, *self.SHOWN[:1])))[0]
        expected = failed(
            "`Demo.nope`: is no member of the closure",
            "`Demo.e`: probe printed no SHOW row of its type",
            "`Demo.e`: probe printed no SHOW row of its value",
            "`Demo.d`: probe printed no SHOW row of its value",
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_probe_prints_the_type_and_the_value_with_pp_explicit(self) -> None:
        for text in (
            "def printExpr (explicit : Bool) (e : Expr) : MetaM String := do\n  let fmt ←\n    if explicit then\n      withOptions (fun o => o.setBool `pp.explicit true) (Meta.ppExpr e)\n    else\n      Meta.ppExpr e\n",
            "    if shown.contains m.user then\n      let pt ← printExpr true m.ci.type\n",
            "        if !m.inScope then none\n        else match m.ci with\n          | .thmInfo _ => none\n          | ci => ci.value? (allowOpaque := true)\n",
            "        let pv ← printExpr true v\n",
            '      | none => IO.println s!"SHOW\\t{m.user}\\tvalue\\t-"\n',
        ):
            self.assertIn(text, cf.WALK, f"expected {text!r} in the walk")


class ProbeText(unittest.TestCase):
    def test_port_holds_the_bytes_of_the_two_verbatim_sections(self) -> None:
        observed = hashlib.sha256(cf.PORT.encode("utf-8")).hexdigest()
        self.assertEqual(observed, PORT_SHA256, f"expected the sha256 {PORT_SHA256}, observed {observed}")
        first, last = "/-! ## `LibraryIndexCore.lean`, verbatim -/\n", "end StatementScan\n"
        ends = (cf.PORT[: len(first)], cf.PORT[-len(last) :])
        self.assertEqual(ends, (first, last), f"expected {(first, last)!r}, observed {ends!r}")

    def test_hash_functions_are_partial_def_with_the_key_expr_struct_eq(self) -> None:
        for text in (
            "partial def exprHash (ps : List Name) (e : Expr) : M UInt64 := do\n  let key : ExprStructEq := ⟨e⟩\n",
            "partial def constHash (n : Name) : M UInt64 := do\n",
            "partial def declHash (ci : ConstantInfo) : M UInt64 := do\n",
            "  seen : Std.HashMap ExprStructEq UInt64 := {}\n",
        ):
            self.assertIn(text, cf.PORT, f"expected {text!r} in the port")
        counts = {word: cf.PROBE.count(word) for word in ("partial def", "unsafe", "ptrAddr")}
        self.assertEqual(counts, {"partial def": 3, "unsafe": 0, "ptrAddr": 0}, f"observed {counts}")

    def test_probe_has_no_module_line_one_open_line_and_no_heartbeat_limit(self) -> None:
        probe = cf.probe_source(["Demo", "Upstream"], ["Demo.t", 'a"b\\c'], ["Nat.add_comm"], [])
        head = "import Lean\nimport Demo\n\nopen Lean\n\n/-! ## `LibraryIndexCore.lean`, verbatim -/\n"
        end = 'set_option maxHeartbeats 0 in\n#eval fingerprintMain [`Demo, `Upstream] ["Demo.t", "a\\"b\\\\c"] ["Nat.add_comm"] []\n'
        self.assertEqual(probe[: len(head)], head, f"expected the head {head!r}, observed {probe[: len(head)]!r}")
        self.assertEqual(probe[-len(end) :], end, f"expected the end {end!r}, observed {probe[-len(end) :]!r}")
        lines = probe.split("\n")
        counts = (lines.count("module"), sum(1 for row in lines if row.startswith("open ")), sum(1 for row in lines if row.startswith("import ")), probe.count("@L@"))
        self.assertEqual(counts, (0, 1, 2, 0), f"expected (0, 1, 2, 0), observed {counts}")

    def test_walk_reads_a_member_outside_the_scope_as_its_type_and_hashes_each_member_from_a_new_state(self) -> None:
        for text in (
            "    | some m => libs.any (·.isPrefixOf m)\n",
            "    let hci : ConstantInfo :=\n      if isIn then ci\n      else .thmInfo { ci.toConstantVal with value := ci.type, all := [n] }\n",
            "    let fresh : StatementScan.St := {}\n    let (h, st) := (StatementScan.declHash hci).run ctx |>.run fresh\n",
            "      if isIn then (st.deps.toArray.filter (· != n)).qsort fun a b => userOf a < userOf b\n      else #[]\n",
            '    let kind := (← kindOf env n ci).getD "-"\n',
            "  return (fmt.pretty 100000).replace \"\\n\" \" \"\n",
            '    IO.println s!"LINE\\t{m.user}\\t{m.name}\\t{m.kind}\\t{m.hash}\\t{depsStr}\\t{p}"\n',
            '  IO.println s!"END\\t{order.size}"\n',
        ):
            self.assertIn(text, cf.WALK, f"expected {text!r} in the walk")

    def test_walk_pushes_the_deps_of_a_member_onto_the_queue(self) -> None:
        text = "    order := order.push n\n    for d in deps do\n      queue := queue.push d\n  for n in order do\n"
        self.assertIn(text, cf.WALK, f"expected {text!r} in the walk")

    def test_walk_resolves_a_mathlib_row_by_its_name_outside_the_scope_and_an_own_row_by_its_user_name(self) -> None:
        own = (
            "  for row in own do\n"
            "    match byUser.getD (plain row) #[] with\n"
            '    | #[] => IO.println s!"NOROW\\town\\t{row}\\tnone"\n'
            "    | #[n] =>\n"
            '      IO.println s!"ROW\\town\\t{row}\\t{userOf n}"\n'
            "      queue := queue.push n\n"
            '    | _ => IO.println s!"NOROW\\town\\t{row}\\tmany"\n'
        )
        mathlib = (
            "  for row in mathlib do\n"
            "    let n := row.toName\n"
            "    if !env.contains n then\n"
            '      IO.println s!"NOROW\\tmathlib\\t{row}\\tnone"\n'
            "    else if inScope n then\n"
            '      IO.println s!"NOROW\\tmathlib\\t{row}\\tscope"\n'
            "    else\n"
            '      IO.println s!"ROW\\tmathlib\\t{row}\\t{userOf n}"\n'
            "      queue := queue.push n\n"
        )
        for text in (own, mathlib):
            self.assertIn(text, cf.WALK, f"expected {text!r} in the walk")

    def test_script_starts_with_the_notice_and_ends_with_the_license_text(self) -> None:
        text = Path(cf.__file__).read_text(encoding="utf-8")
        head = "#!/usr/bin/env python3\n" + NOTICE + '"""'
        self.assertEqual(text[: len(head)], head, f"expected the head {head!r}, observed {text[: len(head)]!r}")
        self.assertEqual(text.count(LICENSE_MARK), 1, f"expected 1 mark of the license block, observed {text.count(LICENSE_MARK)}")
        block = text.split(LICENSE_MARK)[1].split("\n")
        self.assertEqual(block[-1], "", f"expected a newline at the end of the script, observed {block[-1]!r}")
        other = [row for row in block[:-1] if row != "#" and not row.startswith("# ")]
        self.assertEqual(other, [], f"expected each line of the block to be a comment line, observed {other!r}")
        license_text = "".join(f"{row[2:]}\n" for row in block[:-1])
        observed = (hashlib.sha256(license_text.encode("utf-8")).hexdigest(), len(block) - 1, block[188])
        expected = (LICENSE_SHA256, 201, "#    Copyright 2026 Jiyuan Tan")
        self.assertEqual(observed, expected, f"expected {expected!r}, observed {observed!r}")


class ParseOutput(unittest.TestCase):
    def test_rows(self) -> None:
        r = cf.parse_output(output(*ROWS, "NOROW\town\tDemo.gone\tnone", *LINES, "SHOW\tDemo.d\ttype\t@X"))
        got = (r.rows, r.norows, r.shown, r.end, r.malformed, r.members[1], len(r.members))
        expected = (
            {("own", "Demo.t"): "Demo.t", ("own", "Demo.u"): "Demo.u", ("mathlib", "Nat.add_comm"): "Nat.add_comm"},
            {("own", "Demo.gone"): "none"},
            {("Demo.d", "type"): "@X"},
            "5",
            [],
            cf.Member("Demo.u", "Demo.u", "theorem", "12", ("Demo.d", "Demo.e"), "T Demo.u"),
            5,
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_line_that_is_no_row_is_not_read(self) -> None:
        noise = "warning: Upstream: repository has local changes:\n  /r/lean/.lake/packages/Upstream\nLINES\ta\nLINE\nROWS\ta\tb\tc\nEND\n\n"
        r = cf.parse_output(noise)
        got = (r.members, r.rows, r.norows, r.shown, r.end, r.malformed)
        self.assertEqual(got, ([], {}, {}, {}, None, []), f"observed {got!r}")

    def test_warning_lines_of_lake_before_the_rows_are_not_read(self) -> None:
        warning = "warning: Upstream: repository has local changes:\n  /r/lean/.lake/packages/Upstream\n"
        for run_lake in (lake(warning + output()), lake(output(), stderr=warning), lake(output() + warning)):
            got = run_mode(GREEN, run_lake=run_lake)[0]
            self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")

    def test_row_with_the_wrong_field_count_is_one_failure(self) -> None:
        for row in (
            "LINE\tDemo.x\tDemo.x\tdef\t1\t\tT\twith a tab",
            "LINE\tDemo.x\tDemo.x\tdef\t1\t",
            "ROW\town\tDemo.x",
            "NOROW\town\tDemo.x\tnone\tmore",
            "SHOW\tDemo.d\ttype",
            "END\t5\tmore",
        ):
            with self.subTest(row=row):
                got = run_mode(GREEN, run_lake=lake(output(*ROWS, *LINES, row, end="5")))[0]
                expected = failed(f"probe printed a `{row.split(chr(9))[0]}` row with the wrong field count: {row!r}", count=0)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class TreeFailures(unittest.TestCase):
    def assert_tree(self, failures: list[str], run_lake=None, calls: list[list[str]] | None = None, **case: object) -> None:
        got, after, changed = run_mode(GREEN, run_lake=run_lake, **case)
        expected = (failed(*failures, count=0), GREEN.encode("utf-8"), set())
        self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")
        if calls is not None:
            self.assertEqual(calls, [], f"expected no `lake` call, observed {calls}")

    def test_read_tree_gives_the_lines_the_deps_and_the_rows(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cf.pa, "run_lake", lake(output())):
            build(Path(tmp))
            got = cf.read_tree(Path(tmp))
        self.assertEqual(got, (tree(), []), f"expected {(tree(), [])!r}, observed {got!r}")

    def test_read_tree_with_row_ids_takes_the_rows_from_them_one_time_each_and_does_not_read_the_table(self) -> None:
        rows = output("ROW\town\tDemo.u\tDemo.u", "ROW\town\tDemo.t\tDemo.t", LINES[1], LINES[0], LINES[3], LINES[4])
        full = tree()
        lines = {member_id: full.lines[member_id] for member_id in ("Demo.d", "Demo.e", "Demo.t", "Demo.u")}
        deps = {member_id: full.deps[member_id] for member_id in lines}
        expected = (cf.Tree(list(HEADER), lines, deps, {"Demo.u": "Demo.u", "Demo.t": "Demo.t"}), [])
        end = '#eval fingerprintMain [`Demo] ["Demo.u", "Demo.t"] [] []\n'
        for table in (TABLE, None, "| Lean id |\n| Demo.t | x |\n"):
            probes: list[str] = []
            with self.subTest(table=table), tempfile.TemporaryDirectory() as tmp:
                build(Path(tmp), table=table)
                with (
                    mock.patch.object(cf.pa, "run_lake", lake(rows, probes=probes)),
                    mock.patch.object(cf.ctm, "map_rows", side_effect=AssertionError("the table was read")),
                ):
                    got = cf.read_tree(Path(tmp), row_ids=["Demo.u", "Demo.t", "Demo.u"])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                order = list(got[0].rows)
                self.assertEqual(order, ["Demo.u", "Demo.t"], f"expected the rows in the order ['Demo.u', 'Demo.t'], observed {order}")
                self.assertEqual(probes[0][-len(end) :], end, f"expected the end {end!r}, observed {probes[0][-len(end) :]!r}")

    def test_read_tree_with_no_row_id_gives_no_line(self) -> None:
        probes: list[str] = []
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cf.pa, "run_lake", lake("END\t0\n", probes=probes)):
            build(Path(tmp))
            got = cf.read_tree(Path(tmp), row_ids=[])
        expected = (cf.Tree(list(HEADER), {}, {}, {}), [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        end = "#eval fingerprintMain [`Demo] [] [] []\n"
        self.assertEqual(probes[0][-len(end) :], end, f"expected the end {end!r}, observed {probes[0][-len(end) :]!r}")

    def test_failure_of_an_id_of_row_ids_names_its_first_place_in_them(self) -> None:
        rows = output(ROWS[0], "NOROW\town\tDemo.gone\tnone", LINES[0], LINES[3])
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cf.pa, "run_lake", lake(rows)):
            build(Path(tmp), table=None)
            got = cf.read_tree(Path(tmp), row_ids=["Demo.t", "Demo.gone", "Demo.t", "Demo.gone"])
        expected = (None, ["THEOREM_MAP.md:2: `Demo.gone` is not the user name of a constant of a module in scope (`Demo`)"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        calls: list[list[str]] = []
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cf.pa, "run_lake", lake(output(), calls=calls)):
            build(Path(tmp), table=None)
            got = cf.read_tree(Path(tmp), row_ids=["Demo.t", "mathlib:not a name", "a\tb"])
        expected = (
            None,
            [
                "THEOREM_MAP.md:2: `mathlib:not a name`: the text after `mathlib:` is not a Lean name",
                "THEOREM_MAP.md:3: `a\tb`: check_fingerprints does not accept a tab in an id",
            ],
        )
        self.assertEqual((got, calls), (expected, []), f"expected {(expected, [])!r}, observed {(got, calls)!r}")

    def test_two_members_with_one_user_name_are_one_failure(self) -> None:
        twice = output(*ROWS, *LINES, line("Demo.d", "def", "13", name="_private.Demo.B.0.Demo.d"), line("Demo.d", "def", "77", name="_private.Demo.C.0.Demo.d"))
        names = "`Demo.d`, `_private.Demo.B.0.Demo.d`, `_private.Demo.C.0.Demo.d`"
        self.assert_tree([f"`Demo.d`: the user name of 3 members of the closure ({names})"], lake(twice))

    def test_member_with_no_kind_is_one_failure(self) -> None:
        for kind in ("-", "none", "", "Theorem"):
            with self.subTest(kind=kind):
                rows = output(*ROWS, *LINES[:4], line("Demo.e", kind, "14"))
                kinds = "theorem, def, instance, structure, class, inductive, axiom, opaque"
                self.assert_tree([f"`Demo.e`: the constant has none of the kinds {kinds}"], lake(rows))
        self.assertEqual(cf.KINDS, ("theorem", "def", "instance", "structure", "class", "inductive", "axiom", "opaque"))

    def test_member_whose_id_holds_a_comma_is_one_failure(self) -> None:
        rows = output(*ROWS, *LINES, line("Demo.«a,b»", "def", "16"))
        self.assert_tree(["`Demo.«a,b»`: the id holds `,`, and `--accept` and `--show` cannot name it"], lake(rows))

    def test_end_row_that_is_missing_or_holds_another_number_is_one_failure(self) -> None:
        self.assert_tree(["probe printed no END row"], lake("".join(f"{row}\n" for row in (*ROWS, *LINES))))
        no_row = [f"THEOREM_MAP.md:{number}: `{lean_id}`: probe printed no ROW row" for number, lean_id in ((3, "Demo.t"), (4, "Demo.u"), (5, "mathlib:Nat.add_comm"))]
        self.assert_tree(["probe printed no END row", *no_row], lake(""))
        self.assert_tree(["probe printed 5 LINE row(s) and its END row holds 6"], lake(output(*ROWS, *LINES, end="6")))
        self.assert_tree(["probe printed 5 LINE row(s) and its END row holds 05"], lake(output(*ROWS, *LINES, end="05")))

    def test_row_id_that_the_probe_does_not_resolve_is_one_failure(self) -> None:
        t, u, n = ROWS
        lines = [LINES[1], LINES[2], LINES[3], LINES[4]]
        for row, text in (
            ("NOROW\town\tDemo.t\tnone", " is not the user name of a constant of a module in scope (`Demo`)"),
            ("NOROW\town\tDemo.t\tmany", " is the user name of more than one constant of the modules in scope (`Demo`)"),
            ("NOROW\town\tDemo.t\tscope", ": probe printed a NOROW row with the reason 'scope'"),
            ("NOROW\tmathlib\tDemo.t\tnone", ": probe printed no ROW row"),
            ("ROW\town\tDemo.t\tDemo.gone", ": probe printed a ROW row and no LINE row of `Demo.gone`"),
        ):
            with self.subTest(row=row):
                self.assert_tree([f"THEOREM_MAP.md:3: `Demo.t`{text}"], lake(output(row, u, n, *lines)))
        lines = [LINES[0], LINES[1], LINES[3], LINES[4]]
        for row, text in (
            ("NOROW\tmathlib\tNat.add_comm\tnone", " is not a constant of the environment of the probe"),
            ("NOROW\tmathlib\tNat.add_comm\tscope", " names a constant of a module in scope (`Demo`); a `mathlib:` row names a constant outside it"),
            ("ROW\town\tNat.add_comm\tNat.add_comm", ": probe printed no ROW row"),
        ):
            with self.subTest(row=row):
                self.assert_tree([f"THEOREM_MAP.md:5: `mathlib:Nat.add_comm`{text}"], lake(output(t, u, row, *lines)))

    def test_mathlib_row_is_sent_with_its_prefix_removed_and_is_a_row_under_its_id_of_the_table(self) -> None:
        probes: list[str] = []
        got = run_mode(lock([D, E, T, U, N.replace("15", "99")]), run_lake=lake(output(), probes=probes))[0]
        expected = failed(
            "THEOREM_MAP.lock:8: changed: `Nat.add_comm`: the hash is 99 in the file and 15 in the tree; "
            "rows whose closure holds it: `mathlib:Nat.add_comm`"
        )
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        end = '#eval fingerprintMain [`Demo] ["Demo.t", "Demo.u"] ["Nat.add_comm"] []\n'
        self.assertEqual(probes[0][-len(end) :], end, f"expected the end {end!r}, observed {probes[0][-len(end) :]!r}")
        sent = cf.sent_ids({"Demo.t": 3, "mathlib:Nat.add_comm": 4, "mathlib:Foo.«a b»": 5})
        expected_sent = ({"Demo.t": ("own", "Demo.t"), "mathlib:Nat.add_comm": ("mathlib", "Nat.add_comm"), "mathlib:Foo.«a b»": ("mathlib", "Foo.«a b»")}, [])
        self.assertEqual(sent, expected_sent, f"expected {expected_sent!r}, observed {sent!r}")

    def test_id_of_the_table_that_the_probe_cannot_get_is_one_failure_and_no_lake_runs(self) -> None:
        calls: list[list[str]] = []
        table = TABLE + "| Demo.a\tb | x | y |\n| mathlib:not a name | — | — |\n| mathlib: | — | — |\n| Demo.t | x | y |\n"
        self.assert_tree(
            [
                "THEOREM_MAP.md:9: duplicate row for `Demo.t` (first at line 3)",
                "THEOREM_MAP.md:6: `Demo.a\tb`: check_fingerprints does not accept a tab in an id",
                "THEOREM_MAP.md:7: `mathlib:not a name`: the text after `mathlib:` is not a Lean name",
                "THEOREM_MAP.md:8: `mathlib:`: the text after `mathlib:` is not a Lean name",
            ],
            lake(output(), calls=calls),
            calls,
            table=table,
        )

    def test_table_that_is_missing_is_one_failure(self) -> None:
        calls: list[list[str]] = []
        self.assert_tree(["THEOREM_MAP.md: missing"], lake(output(), calls=calls), calls, table=None)

    def test_table_that_cannot_be_examined_is_one_failure_and_no_lake_runs(self) -> None:
        """`os.stat` is patched to raise `PermissionError` on THEOREM_MAP.md."""
        calls: list[list[str]] = []
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            (root / cf.LOCK).write_text(GREEN, encoding="utf-8")
            with denied(root / "THEOREM_MAP.md"):
                got = main_output([SCRIPT, str(root)], lake(output(), calls=calls))
            after = (root / cf.LOCK).read_text(encoding="utf-8")
        expected = failed(f"{root / 'THEOREM_MAP.md'}: cannot be read (PermissionError)", count=0)
        self.assertEqual((got, calls, after), (expected, [], GREEN), f"expected {(expected, [], GREEN)!r}, observed {(got, calls, after)!r}")

    def test_lakefile_that_does_not_fit_gives_the_line_of_library_names_first(self) -> None:
        calls: list[list[str]] = []
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, table=None)
            (root / "lean" / "lakefile.lean").write_text("lean_lib «DemoTest»\n", encoding="utf-8")
            got = main_output([SCRIPT, str(root)], lake(output(), calls=calls))
        expected = failed(
            f"{root / 'lean' / 'lakefile.lean'}: 0 lean_lib line(s) with the name `Demo`, expected exactly 1",
            f"{root / 'THEOREM_MAP.md'}: missing",
            count=0,
        )
        self.assertEqual((got, calls), (expected, []), f"expected {(expected, [])!r}, observed {(got, calls)!r}")

    def test_build_that_is_stale_is_one_failure_and_no_probe_runs(self) -> None:
        calls: list[list[str]] = []
        self.assert_tree(["lean build is stale or missing; run `env -C lean lake build Demo`:\nstale"], lake(output(), calls=calls, fresh=1))
        self.assertEqual(calls, [["build", "--no-build", "Demo"]], f"lake calls were {calls}")

    def test_build_check_then_the_probe_run_in_the_lean_folder(self) -> None:
        calls: list[list[str]] = []
        folders: list[Path] = []

        def run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            folders.append(lean_dir)
            return lake(output(), calls=calls)(args, lean_dir, env)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            (root / cf.LOCK).write_text(GREEN, encoding="utf-8")
            code = main_output([SCRIPT, str(root)], run_lake)[0]
        got = (code, calls, folders)
        expected = (0, [["build", "--no-build", "Demo"], ["env", "lean"]], [root / "lean", root / "lean"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lake_that_cannot_run_and_probe_that_fails_are_one_failure(self) -> None:
        def no_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            raise OSError("no lake")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root)
            got = main_output([SCRIPT, str(root)], no_lake)
        expected = failed(f"could not run `lake` in {root / 'lean'}: no lake", count=0)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assert_tree(["lean exited 1:\n" + output().rstrip() + "\nboom"], lake(output(), code=1, stderr="boom\n"))

    def test_build_failure_is_none_for_the_exit_code_0_and_one_line_for_another_code_and_for_a_lake_that_cannot_run(self) -> None:
        lean = Path("some") / "lean"
        calls: list[tuple[list[str], Path]] = []
        stale = "lean build is stale or missing; run `env -C lean lake build Other`:\nout\nerr"
        for result, expected in (
            (0, None),
            (1, stale),
            (3, stale),
            (OSError("no lake"), f"could not run `lake` in {lean}: no lake"),
            (subprocess.TimeoutExpired(["lake"], 900), f"could not run `lake` in {lean}: {subprocess.TimeoutExpired(['lake'], 900)}"),
        ):

            def run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None, result: object = result) -> subprocess.CompletedProcess[str]:
                calls.append((args, lean_dir))
                if isinstance(result, BaseException):
                    raise result
                return subprocess.CompletedProcess(["lake", *args], result, "out\n", "err\n\n")

            with self.subTest(result=result), mock.patch.object(cf.pa, "run_lake", run_lake):
                got = cf.build_failure(lean, "Other")
                self.assertEqual(got, expected, f"a build check that gives {result!r}: expected {expected!r}, observed {got!r}")
        expected_calls = [(["build", "--no-build", "Other"], lean)] * 5
        self.assertEqual(calls, expected_calls, f"lake calls: expected {expected_calls!r}, observed {calls!r}")

    def test_toolchain_file_that_is_not_one_word_is_one_failure(self) -> None:
        for toolchain, reason in ((None, "cannot be read (FileNotFoundError)"), ("", "is not one word"), ("a b\n", "is not one word"), ("\n\n", "is not one word")):
            calls: list[list[str]] = []
            with self.subTest(toolchain=toolchain):
                self.assert_tree([f"lean/lean-toolchain: {reason}"], lake(output(), calls=calls), calls, toolchain=toolchain)
        got = run_mode(GREEN, toolchain="  leanprover/lean4:v4.36.0 \n\n")[0]
        self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")

    def test_manifest_that_does_not_pin_mathlib_is_one_failure(self) -> None:
        entry = {"name": "mathlib", "subDir": None, "inputRev": "v4.36.0", "rev": REV}
        for text, reason in (
            ("{", None),
            ("[]", "no `packages` list"),
            ('{"packages": {}}', "no `packages` list"),
            (manifest(mathlib=False), "0 package(s) with the name `mathlib`, expected exactly 1"),
            (manifest(entry), "2 package(s) with the name `mathlib`, expected exactly 1"),
            (manifest({**entry, "inputRev": None}, mathlib=False), "package `mathlib`: `inputRev` is not a string of one word"),
            (manifest({**entry, "rev": "a b"}, mathlib=False), "package `mathlib`: `rev` is not a string of one word"),
            (manifest({"name": "mathlib", "inputRev": "v4.36.0"}, mathlib=False), "package `mathlib`: `rev` is not a string of one word"),
        ):
            calls: list[list[str]] = []
            with self.subTest(text=text):
                got = run_mode(GREEN, run_lake=lake(output(), calls=calls), manifest_text=text)[0]
                if reason is None:
                    start = "lean/lake-manifest.json: not valid JSON: "
                    self.assertEqual((got[0], got[1][: len(start)], got[1].count("\n")), (1, start, 2), f"observed {got!r}")
                else:
                    expected = failed(f"lean/lake-manifest.json: {reason}", count=0)
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(calls, [], f"expected no `lake` call, observed {calls}")

    def test_lakefile_whose_one_mathlib_line_has_the_input_rev_of_the_manifest_passes(self) -> None:
        for require in (
            REQUIRE,
            '  require  "leanprover-community"/"mathlib"  @  git  "v4.36.0" -- the pin\n',
            "-- " + REQUIRE.replace("v4.36.0", "v4.35.0") + REQUIRE,
            "/- " + REQUIRE + REQUIRE + "-/\n" + REQUIRE,
            REQUIRE + 'require «Upstream» from git "https://example.org/mathlib" @ "v0.5.8" / "lean"\n',
        ):
            with self.subTest(require=require):
                got = run_mode(GREEN, require=require)[0]
                self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")

    def test_mathlib_tag_that_is_not_the_input_rev_of_the_manifest_is_one_failure(self) -> None:
        entry = {"name": "mathlib", "subDir": None, "inputRev": "v4.35.0", "rev": REV}
        for require, text, line, tag, rev in (
            (REQUIRE.replace("v4.36.0", "v4.37.0"), None, 1, "v4.37.0", "v4.36.0"),
            ("-- a\n\n" + REQUIRE, manifest(entry, mathlib=False), 3, "v4.36.0", "v4.35.0"),
            (REQUIRE.replace("v4.36.0", ""), None, 1, "", "v4.36.0"),
            (REQUIRE.replace("v4.36.0", "v4.36.0 "), None, 1, "v4.36.0 ", "v4.36.0"),
            (REQUIRE.replace("v4.36.0", REV), None, 1, REV, "v4.36.0"),
        ):
            calls: list[list[str]] = []
            with self.subTest(require=require, text=text):
                failure = f"lean/lakefile.lean:{line}: the tag of `mathlib` is `{tag}`, and its `inputRev` in lean/lake-manifest.json is `{rev}`"
                self.assert_tree([failure], lake(output(), calls=calls), calls, require=require, manifest_text=text)

    def test_number_of_mathlib_lines_other_than_1_is_one_failure(self) -> None:
        for require, count in (
            ("", 0),
            ("-- " + REQUIRE, 0),
            ("/-\n" + REQUIRE + "-/\n", 0),
            ('require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"\n', 0),
            (REQUIRE.replace("git ", ""), 0),
            (REQUIRE.replace('"mathlib"', '"batteries"'), 0),
            (REQUIRE.replace('"v4.36.0"', '"v4.36.0" / "lean"'), 0),
            (REQUIRE.replace('"v4.36.0"', '"v4.36.0" x'), 0),
            (REQUIRE + REQUIRE, 2),
            (REQUIRE + REQUIRE.replace("v4.36.0", "v4.35.0"), 2),
        ):
            calls: list[list[str]] = []
            with self.subTest(require=require):
                form = 'require "leanprover-community" / "mathlib" @ git "<tag>"'
                failure = f"lean/lakefile.lean: {count} line(s) of the form `{form}`, expected exactly 1"
                self.assert_tree([failure], lake(output(), calls=calls), calls, require=require)

    def test_each_write_mode_and_show_write_nothing_on_a_mathlib_tag_that_is_not_the_input_rev(self) -> None:
        failure = "lean/lakefile.lean:1: the tag of `mathlib` is `v4.37.0`, and its `inputRev` in lean/lake-manifest.json is `v4.36.0`"
        for flags, text in (([cf.INIT], None), ([cf.ACCEPT, "Demo.e"], MIXED), ([cf.REFRESH], MIXED), ([cf.SHOW, "Demo.t"], MIXED)):
            with self.subTest(flags=flags):
                got, after, changed = run_mode(text, *flags, require=REQUIRE.replace("v4.36.0", "v4.37.0"))
                expected = (failed(failure, count=0), None if text is None else text.encode("utf-8"), set())
                self.assertEqual((got, after, changed), expected, f"expected {expected!r}, observed {(got, after, changed)!r}")


class StackLibraries(unittest.TestCase):
    FACTS = 'stack_libraries = ["Upstream"]\n'

    def test_library_of_a_stack_package_is_in_scope_and_has_a_pin_line(self) -> None:
        for facts, stack, libs, header in (
            (self.FACTS, ("Upstream",), "`Demo, `Upstream", [*HEADER, UPSTREAM_PIN]),
            (None, ("Upstream",), "`Demo", HEADER),
            ("stack_libraries = []\n", ("Upstream",), "`Demo", HEADER),
            ('witness_forbidden_text = ["x"]\n', ("Upstream",), "`Demo", HEADER),
            ('model_root = "model"\n', ("Upstream",), "`Demo", HEADER),
            ('model_root = "model"\n' + self.FACTS, ("Upstream",), "`Demo, `Upstream", [*HEADER, UPSTREAM_PIN]),
        ):
            probes: list[str] = []
            calls: list[list[str]] = []
            with self.subTest(facts=facts):
                got, after, _ = run_mode(None, cf.INIT, run_lake=lake(output(), probes=probes, calls=calls), facts=facts, manifest_text=manifest(UPSTREAM), stack=stack)
                end = f'#eval fingerprintMain [{libs}] ["Demo.t", "Demo.u"] ["Nat.add_comm"] []\n'
                observed = (got[0], probes[0][-len(end) :], after, calls, probes[0][:25])
                expected = (0, end, lock(header=header).encode("utf-8"), [["build", "--no-build", "Demo"], ["env", "lean"]], "import Lean\nimport Demo\n\n")
                self.assertEqual(observed, expected, f"expected {expected!r}, observed {observed!r}")

    def test_stack_libraries_are_read_one_time_each_in_sorted_order(self) -> None:
        other = {"name": "Alpha", "subDir": "lean", "inputRev": "main", "rev": "a" * 40}
        probes: list[str] = []
        facts = 'stack_libraries = ["Upstream", "Alpha", "Upstream"]\n'
        got, after, _ = run_mode(None, cf.INIT, run_lake=lake(output(), probes=probes), facts=facts, manifest_text=manifest(UPSTREAM, other), stack=("Upstream", "Alpha"))
        end = '#eval fingerprintMain [`Demo, `Alpha, `Upstream] ["Demo.t", "Demo.u"] ["Nat.add_comm"] []\n'
        observed = (got[0], probes[0][-len(end) :], after)
        expected = (0, end, lock(header=[*HEADER, f"# Alpha main {'a' * 40}", UPSTREAM_PIN]).encode("utf-8"))
        self.assertEqual(observed, expected, f"expected {expected!r}, observed {observed!r}")

    def test_library_name_of_a_stack_package_is_the_name_of_its_lakefile(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, facts='stack_libraries = ["upstream-pkg"]\n', manifest_text=manifest({**UPSTREAM, "name": "upstream-pkg"}))
            write_lakefile(root / "lean" / ".lake" / "packages" / "upstream-pkg", "Upstream")
            got = cf.read_pins(root, ["upstream-pkg"])
        expected = ([*HEADER, f"# upstream-pkg v0.5.8 {UPSTREAM_REV}"], ["Upstream"], [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_stack_library_that_the_manifest_or_its_folder_does_not_give_is_one_failure_and_no_lake_runs(self) -> None:
        folder = "lean/.lake/packages/Upstream/lean"
        for facts, text, stack, failure in (
            (self.FACTS, manifest(), ("Upstream",), "lean/lake-manifest.json: 0 package(s) with the name `Upstream`, expected exactly 1"),
            (self.FACTS, manifest({**UPSTREAM, "subDir": None}), ("Upstream",), 'lean/lake-manifest.json: package `Upstream`: `subDir` is null, and a stack library has "lean"'),
            (self.FACTS, manifest({**UPSTREAM, "subDir": "."}), ("Upstream",), 'lean/lake-manifest.json: package `Upstream`: `subDir` is ".", and a stack library has "lean"'),
            (self.FACTS, manifest({**UPSTREAM, "rev": None}), ("Upstream",), "lean/lake-manifest.json: package `Upstream`: `rev` is not a string of one word"),
            (self.FACTS, manifest(UPSTREAM), (), f"{folder}/lakefile.lean: missing"),
            ('stack_libraries = ["mathlib"]\n', manifest(), (), 'lean/lake-manifest.json: package `mathlib`: `subDir` is null, and a stack library has "lean"'),
            ('stack_libraries = ["a b"]\n', manifest({**UPSTREAM, "name": "a b"}), (), "lean-bridge.toml: `stack_libraries`: 'a b' is not one word"),
            ('stack_libraries = "Upstream"\n', manifest(UPSTREAM), ("Upstream",), "lean-bridge.toml: `stack_libraries` is not a list of strings that are not empty"),
            ('stack_library = ["Upstream"]\n', manifest(UPSTREAM), ("Upstream",), "lean-bridge.toml: unknown key `stack_library`; the keys are `witness_forbidden_text`, `stack_libraries` and `model_root`"),
            (
                'model_root = "lean"\n' + self.FACTS,
                manifest(UPSTREAM),
                ("Upstream",),
                "lean-bridge.toml: `model_root` is not one or more segments joined by `/`, each a letter of `A-Za-z`, a digit or `_` "
                "and then zero or more of those, `-` and `.`, the first other than `lean` and `scripts`",
            ),
        ):
            calls: list[list[str]] = []
            with self.subTest(facts=facts, failure=failure):
                got, after, changed = run_mode(GREEN, run_lake=lake(output(), calls=calls), facts=facts, manifest_text=text, stack=stack)
                expected = (failed(failure, count=0), GREEN.encode("utf-8"), set(), [])
                self.assertEqual((got, after, changed, calls), expected, f"expected {expected!r}, observed {(got, after, changed, calls)!r}")

    def test_lakefile_of_a_stack_package_that_does_not_fit_is_the_line_of_library_names(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            build(root, facts=self.FACTS, manifest_text=manifest(UPSTREAM), stack=("Upstream",))
            lakefile = root / "lean" / ".lake" / "packages" / "Upstream" / "lean" / "lakefile.lean"
            lakefile.write_text("lean_lib «Upstream»\n", encoding="utf-8")
            got = cf.read_pins(root, ["Upstream"])
        expected = (HEADER, [], [f"{lakefile}: 0 lean_lib line(s) with a name that ends in `Test`, expected exactly 1"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class RowsHolding(unittest.TestCase):
    def test_rows_whose_closure_holds_a_member_in_the_order_of_the_table(self) -> None:
        deps = {"A.r1": ("A.d1",), "A.r2": ("A.d2",), "A.r3": (), "A.d1": ("A.d2", "A.d3"), "A.d2": ("A.d1",), "A.d3": ()}
        rows = {"A.r2": "A.r2", "mathlib:M.x": "M.x", "A.r1": "A.r1", "A.r3": "A.r3"}
        found = cf.Tree([], {}, deps, rows)
        got = {member: cf.rows_holding(found, member) for member in ("A.d1", "A.d2", "A.d3", "A.r1", "A.r3", "M.x", "A.none")}
        expected = {
            "A.d1": ["A.r2", "A.r1"],
            "A.d2": ["A.r2", "A.r1"],
            "A.d3": ["A.r2", "A.r1"],
            "A.r1": ["A.r1"],
            "A.r3": ["A.r3"],
            "M.x": ["mathlib:M.x"],
            "A.none": [],
        }
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class CommandLine(unittest.TestCase):
    USAGE = "Usage: check_fingerprints.py [--init | --refresh | --accept ID[,ID…] | --show ID[,ID…]] [REPO_ROOT]\n"

    def test_wrong_argument_form_exits_2_with_the_usage_line(self) -> None:
        for args in (
            ["--bogus"],
            ["-x", "root"],
            ["--accept"],
            ["--show"],
            ["--accept", ""],
            ["--accept", "A,,B"],
            ["--accept", ",A"],
            ["--show", "A,", "root"],
            ["--init", "root", "more"],
            ["--refresh", "root", "more"],
            ["--accept", "A", "root", "more"],
            ["root", "--init"],
            ["root", "more"],
            ["--init", "--refresh", "root"],
        ):
            with self.subTest(args=args), mock.patch.object(cf, "run", side_effect=AssertionError("run ran")):
                got = main_output([SCRIPT, *args])
                expected = (2, "", self.USAGE)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_each_argument_form_gives_run_the_flag_the_ids_and_the_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            default = Path(os.path.abspath(cf.__file__)).parent.parent
            for args, expected in (
                ([], (None, [], default)),
                ([str(root)], (None, [], root)),
                (["--init"], ("--init", [], default)),
                (["--refresh", str(root)], ("--refresh", [], root)),
                (["--accept", "A,B,A"], ("--accept", ["A", "B"], default)),
                (["--show", "A", str(root)], ("--show", ["A"], root)),
                (["--accept", "--init", str(root)], ("--accept", ["--init"], root)),
            ):
                run = mock.Mock(return_value=(["done"], 3, []))
                with self.subTest(args=args), mock.patch.object(cf, "run", run):
                    got = (main_output([SCRIPT, *args]), run.call_args_list)
                    wanted = ((0, "done\n", ""), [mock.call(*expected)])
                    self.assertEqual(got, wanted, f"expected {wanted!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(cf.__file__).resolve())
            for script in scripts:
                run = mock.Mock(return_value=([], 3, ["x"]))
                with self.subTest(script=script), mock.patch.object(cf, "__file__", script), mock.patch.object(cf, "run", run):
                    got = (main_output([SCRIPT]), run.call_args_list)
                    expected = ((1, "x\ncheck_fingerprints: 1 failure(s) over 3 line(s)\n", ""), [mock.call(None, [], root)])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        run = mock.Mock(return_value=(["done"], 0, []))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cf, "run", run):
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = (main_output([SCRIPT, "--refresh", str(link)]), run.call_args_list)
        expected = ((0, "done\n", ""), [mock.call("--refresh", [], real)])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with mock.patch.object(cf, "run", return_value=([], 0, ["unused ∀ binder"])), contextlib.redirect_stdout(out):
            code = cf.main([SCRIPT, "root"])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"unused \\u2200 binder\ncheck_fingerprints: 1 failure(s) over 0 line(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


def this_repo(text: str | None, table: str | None = TABLE) -> tuple[int, int, str]:
    """The number of failures and the number of errors of the test of `ThisRepo`, and the text of its first
    failure or error, the empty string with neither. `REPO` is a new folder that holds THEOREM_MAP.lock with
    `text` and THEOREM_MAP.md with `table`; `None` writes no such file."""
    result = unittest.TestResult()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if text is not None:
            (root / cf.LOCK).write_text(text, encoding="utf-8")
        if table is not None:
            (root / "THEOREM_MAP.md").write_text(table, encoding="utf-8")
        with mock.patch.object(sys.modules[__name__], "REPO", root):
            ThisRepo("test_tracked_file_of_this_repo_has_the_form_of_the_output").run(result)
    found = [trace for _, trace in (*result.failures, *result.errors)]
    return len(result.failures), len(result.errors), found[0] if found else ""


class ThisRepoTest(unittest.TestCase):
    def test_repo_with_no_tracked_file_is_one_failure_and_no_error_and_the_message_holds_the_init_flag(self) -> None:
        failures, errors, trace = this_repo(None)
        got = (failures, errors, cf.INIT in trace)
        self.assertEqual(got, (1, 0, True), f"expected 1 failure, 0 errors and `{cf.INIT}` in the message, observed {got!r} and {trace!r}")

    def test_tracked_file_that_does_not_have_the_form_of_the_output_is_one_failure(self) -> None:
        for name, text in (
            ("no format line", lock(header=HEADER[1:])),
            ("another format number", lock(header=["# lean-bridge fingerprints 2", *HEADER[1:]])),
            ("three fields", lock(["Demo.d\tdef\t13", E, T, U, N])),
            ("a second line of one id", lock([D, D, E, T, U, N])),
            ("not in the order of the ids", lock([E, D, T, U, N])),
            ("no newline at the end", GREEN.removesuffix("\n")),
            ("a kind outside the kinds", lock([D.replace("def", "lemma"), E, T, U, N])),
            ("a hash that is no number", lock([D.replace("13", "1x"), E, T, U, N])),
        ):
            with self.subTest(name=name):
                failures, errors, trace = this_repo(text)
                self.assertEqual((failures, errors), (1, 0), f"{name}: expected 1 failure and 0 errors, observed {(failures, errors)!r} and {trace!r}")

    def test_tracked_file_of_the_output_passes(self) -> None:
        got = this_repo(GREEN)
        self.assertEqual(got, (0, 0, ""), f"expected no failure and no error, observed {got!r}")

    def test_tracked_file_with_no_member_line_passes_for_a_table_with_no_row_and_fails_for_a_table_with_a_row(self) -> None:
        for table, expected in ((TABLE_HEAD, (0, 0)), (TABLE, (1, 0))):
            with self.subTest(table=table):
                failures, errors, trace = this_repo(lock([]), table)
                self.assertEqual((failures, errors), expected, f"expected {expected!r} failures and errors, observed {(failures, errors)!r} and {trace!r}")


class ThisRepo(unittest.TestCase):
    def test_tracked_file_of_this_repo_has_the_form_of_the_output(self) -> None:
        path = REPO / cf.LOCK
        if not path.is_file():
            self.fail(f"expected the tracked file {path}, observed no file at that path; `{SCRIPT} {cf.INIT}` makes the first write")
        text = path.read_bytes().decode("utf-8")
        found = cf.parse_lock(text)
        failures = [failure for failure in [cf.format_failure(found), *found.malformed] if failure]
        self.assertEqual(failures, [], f"expected no failure of the form, observed {failures}")
        lines = {member_id: tracked for member_id, (tracked, _) in found.lines.items()}
        rows = cf.ctm.map_rows(REPO / "THEOREM_MAP.md")[0] or {}
        if rows:
            self.assertTrue(lines, f"expected one member line or more in {cf.LOCK} for the {len(rows)} row(s) of THEOREM_MAP.md, observed {len(lines)}")
        rendered = cf.render(found.header, lines)
        self.assertEqual(rendered, text, f"expected the file to be the render of its lines, observed {rendered!r} for {text!r}")
        kinds = sorted({tracked.kind for tracked in lines.values()} - set(cf.KINDS))
        hashes = sorted(tracked.hash for tracked in lines.values() if not tracked.hash.isdecimal())
        self.assertEqual((kinds, hashes), ([], []), f"expected each kind in {cf.KINDS} and each hash a number, observed {(kinds, hashes)}")


if __name__ == "__main__":
    unittest.main()
