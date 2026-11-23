#!/usr/bin/env python3
"""Find `sorry`/`admit`/`native_decide` terms, the word `native` (as in
`decide +native` or `(config := { native := true })`) and `axiom`
declarations in the Lean sources under lean/.

Scans every `*.lean` file under lean/ outside lean/.lake, after blanking line
comments (`--`), nested block comments and docstrings (`/- … -/`), string
literals (`"…"`, raw `r"…"` / `r#"…"#`; the `{…}` holes of a string that
directly follows an identifier ending in `!`, such as `s!`, `m!` or `f!`, stay
code) and char literals. Exit 0 when lean/ is a directory that holds such a
file, no hit occurs and no file ends inside a block comment, a string
literal, a `{…}` hole or a raw string literal, printing the number of files
scanned; exit 1 otherwise, printing `path:line: <kind>` per hit and per file
that ends inside one of those, with the line where the innermost one opens.

Usage: check_lean_source.py [REPO_ROOT]
"""

from __future__ import annotations

import os
import re
import sys
from pathlib import Path

MODIFIERS = r"(?:(?:private|protected|public|scoped|meta|noncomputable|unsafe|partial|nonrec)\s+)*"
PREFIX = r"(?:(?:open|set_option)\b[^\n]*?\bin\s+)*(?:@\[[^\]]*\]\s*)*"
SORRY_RE = re.compile(r"(?<![\w.'`«])(sorry|admit|native_decide)(?![\w'»])")
NATIVE_RE = re.compile(r"(?<![\w.'`«])native(?![\w'»])")
CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW_RE = re.compile(r'r(#*)"')
AXIOM_RE = re.compile(rf"^\s*{PREFIX}{MODIFIERS}axiom\b")


class Unterminated(ValueError):
    """A Lean source that ends inside `what`, which opens at line `line`; `path` is its file when known."""

    def __init__(self, line: int, what: str, path: Path | None = None) -> None:
        super().__init__(f"{'' if path is None else f'{path}:'}{line}: ends inside {what}")
        self.line = line
        self.what = what
        self.path = path


def blank_code(src: str) -> tuple[str, tuple[int, str] | None]:
    """`src` with comments and string literals replaced by spaces, newlines kept, and, when `src` ends inside a
    block comment, a string literal, a `{…}` hole of an interpolated string or a raw string literal, the line
    where the innermost such construct opens and its description, else `None`. A string is interpolated when
    its opening quote directly follows an identifier that ends in `!`."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    comment_start = 0
    raw_start: int | None = None
    # frames: ("code", brace depth, start) or ("str", interpolated, start); bottom frame is code.
    frames: list[tuple[str, int, int]] = [("code", 0, 0)]
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        kind, val, start = frames[-1]
        in_string = kind == "str"
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif in_string:
            if c == "\\" and nxt:
                out.append("  " if nxt != "\n" else " \n")
                i += 2
            else:
                if c == '"':
                    frames.pop()
                elif c == "{" and val:
                    frames.append(("code", 0, i))
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "}" and len(frames) > 1:
            if val == 0:
                frames.pop()
            else:
                frames[-1] = ("code", val - 1, start)
            out.append(" " if val == 0 else c)
            i += 1
        elif c == "{" and len(frames) > 1:
            frames[-1] = ("code", val + 1, start)
            out.append(c)
            i += 1
        elif c == "/" and nxt == "-":
            depth = 1
            comment_start = i
            out.append("  ")
            i += 2
        elif c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif c == '"':
            interpolated = i > 1 and src[i - 1] == "!" and (src[i - 2].isalnum() or src[i - 2] == "_")
            frames.append(("str", int(interpolated), i))
            out.append(" ")
            i += 1
        elif c in "'r" and not (i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'.")):
            m = (CHAR_RE if c == "'" else RAW_RE).match(src, i)
            if m is None:
                out.append(c)
                i += 1
                continue
            end = m.end()
            if c == "r":
                close = src.find('"' + m.group(1), end)
                if close < 0:
                    raw_start = i
                end = n if close < 0 else close + 1 + len(m.group(1))
            out.append(re.sub(r"[^\n]", " ", src[i:end]))
            i = end
        else:
            out.append(c)
            i += 1
    still_open: tuple[int, str] | None = None
    if raw_start is not None:
        still_open = (raw_start, "a raw string literal")
    elif depth > 0:
        still_open = (comment_start, "a block comment")
    elif len(frames) > 1:
        kind, _, start = frames[-1]
        still_open = (start, "a string literal" if kind == "str" else "a `{…}` hole of an interpolated string")
    if still_open is not None:
        still_open = (src.count("\n", 0, still_open[0]) + 1, still_open[1])
    return "".join(out), still_open


def strip_code(src: str) -> str:
    """`src` with comments and string literals replaced by spaces, newlines kept (`blank_code`). Raises
    `Unterminated` when `src` ends inside a block comment, a string literal, a `{…}` hole or a raw string
    literal."""
    text, still_open = blank_code(src)
    if still_open is not None:
        raise Unterminated(*still_open)
    return text


def code_hits(code: str) -> list[tuple[int, str]]:
    """The (line, kind) hits in `code`, a Lean source that `blank_code` blanked."""
    hits: list[tuple[int, str]] = []
    for lineno, line in enumerate(code.splitlines(), start=1):
        for m in SORRY_RE.finditer(line):
            hits.append((lineno, m.group(1)))
        for _ in NATIVE_RE.finditer(line):
            hits.append((lineno, "native"))
        if AXIOM_RE.match(line):
            hits.append((lineno, "axiom declaration"))
    return hits


def scan(text: str) -> list[tuple[int, str]]:
    """The (line, kind) hits of the Lean source `text`. Raises `Unterminated` when `text` ends inside a block
    comment, a string literal, a `{…}` hole or a raw string literal."""
    return code_hits(strip_code(text))


def lean_sources(lean: Path) -> list[Path]:
    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(lean):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        found.extend(Path(dirpath) / f for f in filenames if f.endswith(".lean"))
    return sorted(found)


def check(root: Path) -> list[str]:
    """The failures of the repo at `root`: `lean/` is not a directory, or holds no `.lean` file outside `.lake`;
    else, per file in line order, each hit of its blanked source and, when the file ends inside a block comment,
    a string literal, a `{…}` hole or a raw string literal, that construct at the line where it opens."""
    lean = root / "lean"
    if not lean.is_dir():
        return [f"{lean}: not a directory"]
    sources = lean_sources(lean)
    if not sources:
        return [f"{lean}: no `.lean` file outside `.lake`"]
    failures: list[str] = []
    for path in sources:
        code, still_open = blank_code(path.read_text(encoding="utf-8"))
        hits = code_hits(code)
        if still_open is not None:
            hits.append((still_open[0], f"ends inside {still_open[1]}"))
            hits.sort(key=lambda hit: hit[0])
        for lineno, kind in hits:
            failures.append(f"{path.relative_to(root)}:{lineno}: {kind}")
    return failures


def main(argv: list[str]) -> int:
    root = Path(argv[1]).resolve() if len(argv) > 1 else Path(__file__).resolve().parent.parent
    failures = check(root)
    for f in failures:
        print(f)
    if failures:
        print(f"check_lean_source: {len(failures)} hit(s)")
        return 1
    print(f"check_lean_source: ok ({len(lean_sources(root / 'lean'))} file(s))")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
