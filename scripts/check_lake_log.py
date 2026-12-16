#!/usr/bin/env python3
"""Check a `lake build` log for warning lines, for error lines and for the audit line of the test library.

Reads `REPO_ROOT/lean/lakefile.lean` and takes the library names `<L>`,
`<L>Lint` and `<T>` from it with `lakefile_names.library_names`. A given
REPO_ROOT is used as written, symbolic links not resolved. REPO_ROOT
defaults to the parent of the folder of the absolute path of this script, `.`
and `..` segments removed, symbolic links not resolved. `<T>` is the name of
the one library line whose name ends in `Test`, and it is a letter followed by
letters, digits or `_`; `<L>` is `<T>` without `Test` and is not empty; one
library line has the name `<L>` and one has the name `<L>Lint`; `<t>` is `<T>`
with its first letter in lower case. The module `lakefile_names` is a file of
the folder of this script, symbolic links resolved.

Reads the file at LOG as UTF-8, undecodable bytes replaced, and splits it into
lines at `\\n`. It removes each control sequence from a line: `ESC [`, then
bytes from `0` to `?`, then bytes from space to `/`, then one byte from `@`
to `~`. It then splits the line into pieces at `\\r`. A warning is a piece
that contains `warning:`, or the line itself when it contains `warning:` and
no piece does. An error line is a piece that contains `error:`, or the line
itself when it contains `error:` and no piece does. A piece that contains
both texts is a warning and an error line. An audit piece starts with
`info: <T>/Audit.lean:<n>:<n>: <t> audit: <n> files, <n> imported`. A replay
piece holds, at some position, `] Replayed <T>.Audit` with no letter, digit,
`_`, `.` or `:` directly after it. The count of audit pieces of a log with
one replay piece or more is 0.

Exit 0 when the log has no warning, no error line and a count of audit
pieces of exactly 1, printing
`check_lake_log: ok (1 audit line, 0 warning lines, 0 error lines)`; exit 1
otherwise, printing `LOG:line: <the text>` per warning, then
`LOG:line: <the text>` per error line, then
`LOG:line: <T>.Audit was replayed, and its audit line is not counted` per
replay piece, then
`LOG: <n> audit line(s), expected exactly 1` when the count is not 1, then
`check_lake_log: failed (<n> warning line(s), <n> error line(s), <n> audit line(s))`; or, when
the log cannot be read, `LOG: missing` / `LOG: not readable: <error>`, then
`check_lake_log: failed (log not read)`; or, when `library_names` gives a
failure line, that line, which names the lakefile, then
`check_lake_log: failed (library names not read)`, with the log not read;
exit 2, printing the usage line on stderr, when the argument count is not 1 or
2. While it runs, a character that stdout cannot encode is printed as a
backslash escape.

Usage: check_lake_log.py LOG [REPO_ROOT]
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names  # noqa: E402

USAGE = "Usage: check_lake_log.py LOG [REPO_ROOT]"
WARNING = "warning:"
ERROR = "error:"
CSI_RE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")


def audit_re(name: str) -> re.Pattern[str]:
    """The pattern of the start of the audit line of the test library `name`:
    `info: <name>/Audit.lean:<n>:<n>: <name with a lower-case first letter> audit: <n> files, <n> imported`."""
    lower = name[0].lower() + name[1:]
    return re.compile(
        rf"info: {re.escape(name)}/Audit\.lean:[0-9]+:[0-9]+: {re.escape(lower)} audit: [0-9]+ files, [0-9]+ imported"
    )


def replay_re(name: str) -> re.Pattern[str]:
    """The pattern of the replay of the audit module of the test library `name`: `] Replayed <name>.Audit`
    with no letter, digit, `_`, `.` or `:` directly after it."""
    return re.compile(rf"\] Replayed {re.escape(name)}\.Audit(?![\w.:])")


def marked(line: str, pieces: list[str], mark: str) -> list[str]:
    """The pieces of `pieces` that contain `mark`; when none does and `line` contains `mark`, the one text
    `line` with one trailing `\\r` removed."""
    hits = [piece for piece in pieces if mark in piece]
    if not hits and mark in line:
        hits = [line.removesuffix("\r")]
    return hits


def scan(
    text: str, audit: re.Pattern[str], replay: re.Pattern[str]
) -> tuple[list[tuple[int, str]], list[tuple[int, str]], list[int], int]:
    """The (line number, text) pairs of the warnings of `text`, in order, those of its error lines, in order,
    the line number of each piece that `replay` matches at some position, in order, and the count of audit
    pieces: the number of pieces that `audit` matches at their start, or 0 when `replay` matches one piece or
    more. Lines are the parts of `text` between `\\n`. The pieces of a line are its parts between `\\r`,
    after each match of `CSI_RE` is removed from the line. The warnings of a line are its pieces that contain
    `warning:`; when no piece does and the line itself contains `warning:`, the one warning is the line with
    one trailing `\\r` removed. The error lines of a line are read the same way with `error:`."""
    warnings: list[tuple[int, str]] = []
    errors: list[tuple[int, str]] = []
    replays: list[int] = []
    audits = 0
    for lineno, line in enumerate(text.split("\n"), start=1):
        pieces = CSI_RE.sub("", line).split("\r")
        warnings.extend((lineno, hit) for hit in marked(line, pieces, WARNING))
        errors.extend((lineno, hit) for hit in marked(line, pieces, ERROR))
        replays.extend(lineno for piece in pieces if replay.search(piece))
        audits += sum(1 for piece in pieces if audit.match(piece))
    return warnings, errors, replays, 0 if replays else audits


def report(log: str, root: Path) -> int:
    """Prints the lines of the module docstring for the log at `log` and the repo root `root`, and gives the
    exit code 0 or 1 that it states."""
    names, failure = lakefile_names.library_names(root)
    if names is None:
        print(failure)
        print("check_lake_log: failed (library names not read)")
        return 1
    text, failure = lakefile_names.read(log)
    if text is None:
        print(failure)
        print("check_lake_log: failed (log not read)")
        return 1
    warnings, errors, replays, audits = scan(text, audit_re(names.test), replay_re(names.test))
    for lineno, piece in [*warnings, *errors]:
        print(f"{log}:{lineno}: {piece}")
    for lineno in replays:
        print(f"{log}:{lineno}: {names.test}.Audit was replayed, and its audit line is not counted")
    if audits != 1:
        print(f"{log}: {audits} audit line(s), expected exactly 1")
    if warnings or errors or audits != 1:
        counts = f"{len(warnings)} warning line(s), {len(errors)} error line(s), {audits} audit line(s)"
        print(f"check_lake_log: failed ({counts})")
        return 1
    print("check_lake_log: ok (1 audit line, 0 warning lines, 0 error lines)")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 1, report)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
