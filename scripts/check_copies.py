#!/usr/bin/env python3
"""Compare each file that the manifest `scripts/lean-bridge.sha256` of a repo
lists with the sha256 hash of its line.

The manifest is a UTF-8 text, split at `"\\n"` only. Line 1 is
`# lean-bridge <version>`, where `<version>` is three runs of the digits `0-9`
joined by `.`. Each later line is a file line: 64 characters of `0-9a-f`, two
spaces and a path. A path is one or more segments joined by `/`. A segment is
not empty, is not `.` or `..`, and holds no backslash and no character below
U+0020. The path of a file line sorts after the path of the line before it, by
code point. The text has one line or more after line 1, and it ends with
`"\\n"`. A path is read from REPO_ROOT.

The lines of the manifest, each that applies. One of
`scripts/lean-bridge.sha256: missing`, `: not readable: <strerror>`,
`: is a symlink` and `: is not UTF-8`, with no other line of the manifest
after it. Else, in line order:
``scripts/lean-bridge.sha256:1: expected the line `# lean-bridge <n>.<n>.<n>` ``;
``scripts/lean-bridge.sha256:<n>: expected `<64 hex digits>  <path>` `` per
later line of another form, an empty line among them;
``scripts/lean-bridge.sha256:<n>: path `<p>` does not sort after the path of line <n-1>``
per file line that follows a file line and whose path does not sort after the
path of that line; `scripts/lean-bridge.sha256: no file line` when the text has
no line after line 1; `scripts/lean-bridge.sha256: no newline at the end`.

It prints, in this order: the failure line of
`lakefile_names.library_names` when that fails; the lines of the manifest;
and, when the manifest has no line, per listed path, in manifest order, the
first that applies of ``<path>: is behind the symlink `<prefix>` `` when a
prefix of one or more segments of the path, the path itself left out, is a
symlink, with the shortest such prefix, `<path>: missing`,
`<path>: is a symlink`, `<path>: is not a regular file`,
`<path>: not readable: <strerror>`, and
`<path>: differs from scripts/lean-bridge.sha256` when the sha256 hash of the
bytes of the file is not the hash of its line. With a line of the manifest, no
listed file is opened. Below REPO_ROOT it opens `lean/lakefile.lean`, the
manifest and the listed files.

Exit 0 when it prints none of these lines, printing
`check_copies: ok (<n> file(s), lean-bridge <version>)` with the number of
listed paths; exit 1 otherwise, printing
`check_copies: failed (<k> failure(s))` with the number of those lines; exit
2, printing the usage line on stderr, when the argument count is not 0 or 1.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape. The module `lakefile_names`
is a file of the folder of this script, symbolic links resolved.

Usage: check_copies.py [REPO_ROOT]
"""

from __future__ import annotations

import hashlib
import os
import re
import stat
import sys
from collections.abc import Mapping
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names  # noqa: E402

USAGE = "Usage: check_copies.py [REPO_ROOT]"
MANIFEST = "scripts/lean-bridge.sha256"
FIRST_RE = re.compile(r"# lean-bridge ([0-9]+\.[0-9]+\.[0-9]+)")
FILE_RE = re.compile(r"([0-9a-f]{64})  (.+)")


def sha256_hex(data: bytes) -> str:
    """The sha256 hash of the bytes `data`, as 64 characters of `0-9a-f`."""
    return hashlib.sha256(data).hexdigest()


def manifest_text(version: str, hashes: Mapping[str, str]) -> str:
    """The manifest text for the plugin version `version` and the map `hashes` from a path to its hash: the
    line `# lean-bridge <version>`, then per path, sorted by code point, the line of the hash, two spaces and
    the path. Each line ends with `"\\n"`."""
    lines = [f"# lean-bridge {version}\n", *(f"{hashes[path]}  {path}\n" for path in sorted(hashes))]
    return "".join(lines)


def is_path(path: str) -> bool:
    """Whether `path` is one or more segments joined by `/`, where a segment is not empty, is not `.` or `..`,
    and holds no backslash and no character below U+0020."""
    return all(
        segment not in ("", ".", "..") and "\\" not in segment and min(segment) >= " " for segment in path.split("/")
    )


def parse_manifest(text: str) -> tuple[str | None, dict[str, str], list[str]]:
    """The version, the entries and the failure lines of the manifest text `text`, whose lines are the texts
    between its `"\\n"` characters. The version is that of line 1, or `None` when line 1 is not
    `# lean-bridge <version>`. The entries map the path of each later line of the form
    `<64 hex digits>  <path>` to its hash, in line order; a path of two such lines has the hash of the first.
    The failure lines, each that applies, in this order: line 1 is of another form; per later line, in line
    order, that it is of another form, or that the line before it is a file line of that form and its path
    does not sort after the path of that line, by code point; `text` has no line after line 1; `text` does
    not end with `"\\n"`. Each failure line starts with `MANIFEST`."""
    lines = text.split("\n")
    ended = text.endswith("\n")
    if ended:
        lines.pop()
    failures: list[str] = []
    first = FIRST_RE.fullmatch(lines[0])
    if first is None:
        failures.append(f"{MANIFEST}:1: expected the line `# lean-bridge <n>.<n>.<n>`")
    entries: dict[str, str] = {}
    before: str | None = None
    for lineno, line in enumerate(lines[1:], start=2):
        match = FILE_RE.fullmatch(line)
        if match is None or not is_path(match.group(2)):
            failures.append(f"{MANIFEST}:{lineno}: expected `<64 hex digits>  <path>`")
            before = None
            continue
        digest, path = match.groups()
        if before is not None and not path > before:
            failures.append(f"{MANIFEST}:{lineno}: path `{path}` does not sort after the path of line {lineno - 1}")
        entries.setdefault(path, digest)
        before = path
    if len(lines) == 1:
        failures.append(f"{MANIFEST}: no file line")
    if not ended:
        failures.append(f"{MANIFEST}: no newline at the end")
    return (None if first is None else first.group(1)), entries, failures


def file_bytes(path: Path) -> bytes:
    """The bytes of the file at `path`."""
    with open(path, "rb") as handle:
        return handle.read()


def read_manifest(root: Path) -> tuple[str | None, dict[str, str], list[str]]:
    """The version, the entries and the failure lines of the manifest file `root/MANIFEST`. When the file is
    missing, is not readable, is a symlink or is not UTF-8, it gives `None`, no entry and the one line
    `MANIFEST: missing`, `MANIFEST: not readable: <strerror>`, `MANIFEST: is a symlink` or
    `MANIFEST: is not UTF-8`, the first that applies; a symlink is not opened. Otherwise it gives
    `parse_manifest` of the bytes of the file, decoded as UTF-8."""
    path = root.joinpath(*MANIFEST.split("/"))
    try:
        if stat.S_ISLNK(os.lstat(path).st_mode):
            return None, {}, [f"{MANIFEST}: is a symlink"]
        data = file_bytes(path)
    except FileNotFoundError:
        return None, {}, [f"{MANIFEST}: missing"]
    except OSError as exc:
        return None, {}, [f"{MANIFEST}: not readable: {exc.strerror or exc}"]
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return None, {}, [f"{MANIFEST}: is not UTF-8"]
    return parse_manifest(text)


def file_failure(root: Path, path: str, digest: str) -> str | None:
    """The failure line of the manifest path `path` with the hash `digest` in the repo at `root`, or `None`.
    The first that applies: a prefix of one or more segments of `path`, `path` itself left out, is a symlink,
    with the shortest such prefix; `root/path` is missing; it is a symlink; it is no regular file; it is not
    readable; `sha256_hex` of its bytes is not `digest`. A file behind a symlink and a symlink are not
    opened. A prefix that is missing gives the line of a missing path, and each other `OSError` on a prefix
    gives the line of a path that is not readable."""
    parts = path.split("/")
    target = root.joinpath(*parts)
    try:
        for end in range(1, len(parts)):
            if stat.S_ISLNK(os.lstat(root.joinpath(*parts[:end])).st_mode):
                return f"{path}: is behind the symlink `{'/'.join(parts[:end])}`"
        mode = os.lstat(target).st_mode
        if stat.S_ISLNK(mode):
            return f"{path}: is a symlink"
        if not stat.S_ISREG(mode):
            return f"{path}: is not a regular file"
        data = file_bytes(target)
    except FileNotFoundError:
        return f"{path}: missing"
    except OSError as exc:
        return f"{path}: not readable: {exc.strerror or exc}"
    if sha256_hex(data) != digest:
        return f"{path}: differs from {MANIFEST}"
    return None


def report(root: Path) -> tuple[list[str], int, str | None]:
    """The failure lines of the repo at `root`, the number of paths that its manifest lists, and the version
    of its manifest. The failure lines, in order: the failure line of `lakefile_names.library_names(root)`;
    the failure lines of `read_manifest(root)`; and, when `read_manifest` gives no line, the line of
    `file_failure` per entry, in manifest order."""
    failures: list[str] = []
    names, failure = lakefile_names.library_names(root)
    if names is None:
        failures.append(failure)
    version, entries, unread = read_manifest(root)
    failures.extend(unread)
    if not unread:
        for path, digest in entries.items():
            line = file_failure(root, path, digest)
            if line is not None:
                failures.append(line)
    return failures, len(entries), version


def command(root: Path) -> int:
    failures, count, version = report(root)
    for line in failures:
        print(line)
    if failures:
        print(f"check_copies: failed ({len(failures)} failure(s))")
        return 1
    print(f"check_copies: ok ({count} file(s), lean-bridge {version})")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
