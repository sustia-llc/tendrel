#!/usr/bin/env python3
"""Find the words `sorry`, `admit`, `native_decide` and `sorryAx`, the word
`native` (as in `decide +native` or `(config := { native := true })`), the
words `opaque`, `unsafe`, `partial`, `implemented_by` and `extern`, and the
keyword `axiom` in the Lean sources under lean/.

Scans every `*.lean` file under lean/ that the walk of `lean_sources` finds,
after blanking line
comments (`--`), nested block comments and docstrings (`/- … -/`), string
literals (`"…"`, raw `r"…"` / `r#"…"#`; the `{…}` holes of a string that
directly follows an identifier ending in `!`, such as `s!`, `m!` or `f!`, stay
code) and char literals. Each of these words is a hit wherever it stands in
the blanked code with no word character, `.`, `'`, backtick or `«` directly
before it and no word character, `'` or `»` directly after it: inside a
bracket, inside an attribute `@[…]`, and as the name of a definition, a field
or a variable. So `unsafe (f x)`, `@[extern "c"]`, `@[implemented_by f]` and
`def extern : Nat := 1` are hits, and `partial_fixpoint` and `unsafeCast` are
not. The kind of such a hit is the word. The word `implemented_by` is also a
hit, of the same kind, when written `«implemented_by»`, inside an attribute
and in each other position with no `.`, backtick or `«` directly before the
`«`. The word `sorryAx` is also a hit when written `«sorryAx»`, with the same
condition, and when written `_root_.sorryAx` or `_root_.«sorryAx»`, with the
condition of a word before the `_root_`. A form that ends in `»` is a hit with
each character after it, so `exact«sorryAx»x` and `@[«implemented_by»f]` hold
a hit. The keyword `axiom` is a
hit where it starts a command (`command_scan`): outside each `«…»`, with no
bracket `(`, `[`, `{` or `⟨` open before it in the file, and not directly after
a word of `NAME_BEFORE`. The keyword scan reads a file to the bracket that
stays open: no `axiom` after that bracket is a hit, and the file is one failure
line. The walk does not enter a folder named `.lake` and
does not follow a symlink to a folder; a lean/ that is a symlink to a folder is
one failure line, and no file is read. A lean/ that cannot be examined is the
one failure line `<path>: cannot be read (<class>)`, with the class of the
error, and no file is read. A path that the walk lists below lean/, whose
name is not `.lake` and which cannot be examined, is one such line: a folder,
which the walk does not enter, a file, and a symlink, also when it is the
target of the symlink that cannot be examined, as for a symlink in a loop. A
symlink whose target does not exist is no such line. Exit 0 when lean/ is a
directory that holds such a file, the walk lists every folder that it enters
and meets no symlink to a folder outside `.lake` and no path that cannot be
examined,
`lakefile_names.library_names` reads the library names of
lean/lakefile.lean, every file is read as UTF-8, no hit occurs and no file
ends inside a block comment, a
string literal, a `{…}` hole, a raw string literal or a bracket of its blanked
code that stays open, printing the number of
files scanned; exit 1 otherwise, printing `path:line: <kind>` per hit and per
file that ends inside one of those, with the line where the innermost one
opens, or, for a file that ends inside none of the first four, the line of the
first bracket that stays open,
one line with the path per file that cannot be read or is not UTF-8,
per folder that the walk cannot list, per path that cannot be examined and
per symlink to a folder; or those
lines of the walk and the one failure line of `library_names`, with no
file scanned, and without that line when a line of the walk is for the path
of lean/lakefile.lean; exit
2, printing the usage line on stderr, when the argument count is not 0 or 1.
The last line of an exit 0 is `check_lean_source: ok (<n> file(s))`, and the
last line of an exit 1 is `check_lean_source: <n> failure(s)`, with the number
of lines before it.
A line number counts the `"\\n"` characters before the hit.

The word `sorryAx` is not a hit in a file of the folder `lean/<T>/Plant/` or
of a folder below it, where `<T>` is the test library name that
`library_names` reads; `sorry`, `admit`, `native_decide`, `native`, `opaque`,
`unsafe`, `partial`, `implemented_by`, `extern` and `axiom` are hits in such a
file.

The word `partial` is not a hit in the one file whose path from REPO_ROOT is
`lean/<L>Lint.lean`, where `<L>Lint` is the linter library name that
`library_names` reads; `opaque`, `unsafe`, `implemented_by` and `extern` are
hits in that file, and `partial` is a hit in each other file, a file of the
name `<L>Lint.lean` in another folder included.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape. The module `lakefile_names`
is a file of the folder of this script, symbolic links resolved.

Usage: check_lean_source.py [REPO_ROOT]
"""

from __future__ import annotations

import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names  # noqa: E402

USAGE = "Usage: check_lean_source.py [REPO_ROOT]"

WORD_START = r"(?<![\w.'`«])"
WORD_END = r"(?![\w'»])"
QUOTED_START = r"(?<![.`«])"
SORRY_AX = "sorryAx"
SORRY_RE = re.compile(
    rf"{WORD_START}(sorry|admit|native_decide|opaque|unsafe|partial|implemented_by|extern){WORD_END}"
    rf"|{QUOTED_START}«(implemented_by)»"
    rf"|(?:{WORD_START}_root_\.|{QUOTED_START})«{SORRY_AX}»"
    rf"|{WORD_START}(?:_root_\.)?{SORRY_AX}{WORD_END}"
)
NATIVE_RE = re.compile(rf"{WORD_START}native{WORD_END}")
CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW_RE = re.compile(r'r(#*)"')
PLANT = "Plant"
PLANT_EXEMPT = SORRY_AX
LINT_EXEMPT = "partial"

# The characters of a Lean identifier, from the Lean 4.37.1 source `src/lean/Init/Meta/Defs.lean`: `isLetterLike`
# (line 101), `isSubScriptAlnum` (line 114), `isIdFirst` (line 120) and `isIdRest` (line 133). `Char.isAlpha` and
# `Char.isAlphanum` are the ASCII letters and digits (`src/lean/Init/Data/Char/Basic.lean`, lines 121 and 146).
LETTER_LIKE = (
    "α-κμ-ω"  # 0x3b1 to 0x3c9 without 0x3bb
    "Α-ΟΡ΢Τ-Ω"  # 0x391 to 0x3a9 without 0x3a0 and 0x3a3
    "ϊ-ϻ"
    "ἀ-῾"
    "℀-⅏"
    "\U0001d49c-\U0001d59f"
    "À-ÖØ-öø-ÿ"  # 0xc0 to 0xff without 0xd7 and 0xf7
    "Ā-ſ"
)
SUBSCRIPT = "₀-₉ₐ-ₜᵢ-ᵪⱼ"
ID_FIRST = "A-Za-z_" + LETTER_LIKE
ID_REST = ID_FIRST + "0-9'!?" + SUBSCRIPT
COMPONENT = rf"(?:[{ID_FIRST}][{ID_REST}]*|«[^»\n]*»)"
NAME = rf"{COMPONENT}(?:\.{COMPONENT})*"
NAME_BEFORE = frozenset(
    "fun λ ∀ ∃ let have def abbrev instance opaque axiom structure class inductive".split()
)


def command_word_re(words: str) -> re.Pattern[str]:
    """The pattern that `command_words` reads for the words of `words`, a regular expression alternation such
    as `theorem|lemma`."""
    return re.compile(
        rf"«[^»\n]*»|(?P<open>[(\[{{⟨])|(?P<close>[)\]}}⟩])|{WORD_START}(?P<word>{words}){WORD_END}"
    )


AXIOM_RE = command_word_re("axiom")


def word_before(code: str, pos: int) -> str:
    """The word that ends before the index `pos` of `code`, white space skipped: the longest run of letters,
    digits, `_`, `'`, `!` and `?` that ends there, or `""` when `.`, a backtick or `«` stands directly before
    that run; with no such run, the one character there, or `""` at the start of `code`."""
    end = pos
    while end and code[end - 1].isspace():
        end -= 1
    start = end
    while start and (code[start - 1].isalnum() or code[start - 1] in "_'!?"):
        start -= 1
    if start == end:
        return code[max(end - 1, 0) : end]
    return "" if start and code[start - 1] in ".`«" else code[start:end]


def command_scan(code: str, pattern: re.Pattern[str]) -> tuple[list[tuple[int, int]], int | None]:
    """The (start, end) index pairs, in order, of the words of `pattern` (`command_word_re`) that start a
    command in `code`, a Lean source that `blank_code` blanked, and the index of the bracket that stays open,
    or `None`. A word of `pattern` stands with no word
    character, `.`, `'`, backtick or `«` directly before it and no word character, `'` or `»` directly after
    it, and outside each `«…»` that opens and closes on one line. It starts a command when both hold: no
    bracket is open at it, where each `(`, `[`, `{` and `⟨` outside a `«…»` before it in `code` opens a bracket
    and each `)`, `]`, `}` and `⟩` closes the last open one, of any kind, or none when none is open, so a word
    in a syntax quotation `` `( … ) `` starts no command; and `word_before` at the word is not in
    `NAME_BEFORE`, the words after which Lean reads a name or a binder. The bracket that stays open is the
    first opening bracket of `code` that is open at the end of `code`; no word after it starts a command."""
    found: list[tuple[int, int]] = []
    opened: list[int] = []
    for m in pattern.finditer(code):
        if m.group("open"):
            opened.append(m.start())
        elif m.group("close"):
            if opened:
                opened.pop()
        elif m.group("word") and not opened and word_before(code, m.start("word")) not in NAME_BEFORE:
            found.append(m.span("word"))
    return found, opened[0] if opened else None


def command_words(code: str, pattern: re.Pattern[str]) -> list[tuple[int, int]]:
    """The index pairs of `command_scan(code, pattern)`."""
    return command_scan(code, pattern)[0]


def open_bracket(code: str) -> tuple[int, str] | None:
    """For `code`, a Lean source that `blank_code` blanked: the line of the bracket that stays open
    (`command_scan`) and the description ``a bracket `<the bracket character>` with no closing bracket``, or
    `None` when no bracket stays open. A line number counts the `"\\n"` characters before the bracket."""
    at = command_scan(code, AXIOM_RE)[1]
    if at is None:
        return None
    return code.count("\n", 0, at) + 1, f"a bracket `{code[at]}` with no closing bracket"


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
    """The (line, kind) hits in `code`, a Lean source that `blank_code` blanked. The lines of `code` are the
    texts between its `"\\n"` characters, numbered from 1. A word stands with no word character, `.`, `'`,
    backtick or `«` directly before it and no word character, `'` or `»` directly after it. Per line the hits
    are: each word `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, `implemented_by` and
    `extern`, with the word as the kind, each word `«implemented_by»`, with the kind `implemented_by`, and
    each word `sorryAx`, `«sorryAx»`, `_root_.sorryAx` and `_root_.«sorryAx»`, with the kind `sorryAx`, in the
    order of the line. A form that starts with `«` has the one condition that no `.`, backtick or `«` stands
    directly before it, and a form that ends in `»` has no condition on the character after it;
    then each word `native`, with the kind `native`; then each `axiom` among `command_words(code, AXIOM_RE)`,
    with the kind `axiom declaration`."""
    hits: list[tuple[int, str]] = []
    axioms = [code.count("\n", 0, start) + 1 for start, _ in command_words(code, AXIOM_RE)]
    for lineno, line in enumerate(code.split("\n"), start=1):
        for m in SORRY_RE.finditer(line):
            hits.append((lineno, m.group(1) or m.group(2) or SORRY_AX))
        for _ in NATIVE_RE.finditer(line):
            hits.append((lineno, "native"))
        hits.extend((lineno, "axiom declaration") for _ in range(axioms.count(lineno)))
    return hits


def scan(text: str) -> list[tuple[int, str]]:
    """The (line, kind) hits of the Lean source `text`. Raises `Unterminated` when `text` ends inside a block
    comment, a string literal, a `{…}` hole or a raw string literal."""
    return code_hits(strip_code(text))


def lean_sources(lean: Path) -> tuple[list[Path], list[tuple[Path, str]]]:
    """The `.lean` files under the folder `lean`, sorted, and the failures of the walk as (path, reason) pairs.
    The walk does not enter a folder named `.lake`, and it reports nothing for it. It does not follow a symlink
    to a folder. The failures: one for each folder that it cannot list, and one for each symlink to a folder
    whose name is not `.lake`. When `lean` itself is a symlink, it gives no file and the one failure
    (`lean`, `lakefile_names.SYMLINKED`), and lists no folder. A path that cannot be examined
    (`lakefile_names.link_there`) is one failure with the reason `cannot be read (<class>)`: `lean` itself,
    and then it gives no file and lists no folder; a folder below it whose name is not `.lake`, which the
    walk does not enter; and each other name that the walk lists and that is not `.lake`, which is then no
    file of the result. Such a name that is a symlink whose target cannot be examined
    (`lakefile_names.folder_there`), a symlink in a loop included, is one failure with that reason too, and
    is no file of the result. A symlink whose target does not exist has no failure of the walk."""
    linked, error = lakefile_names.link_there(lean)
    if error is not None:
        return [], [(lean, f"cannot be read ({error})")]
    if linked:
        return [], [(lean, lakefile_names.SYMLINKED)]
    found: list[Path] = []
    failures: list[tuple[Path, str]] = []

    def unlisted(error: OSError) -> None:
        failures.append((Path(error.filename), f"cannot be read ({type(error).__name__})"))

    for folder, dirs, files in os.walk(lean, onerror=unlisted):
        here = Path(folder)
        entered: list[str] = []
        for d in sorted(dirs):
            if d == ".lake":
                continue
            linked, error = lakefile_names.link_there(here / d)
            if error is not None:
                failures.append((here / d, f"cannot be read ({error})"))
            elif linked:
                failures.append((here / d, lakefile_names.SYMLINKED))
            else:
                entered.append(d)
        dirs[:] = entered
        for f in sorted(files):
            if f != ".lake":
                linked, error = lakefile_names.link_there(here / f)
                if linked:
                    error = lakefile_names.folder_there(here / f)[1]
                if error is not None:
                    failures.append((here / f, f"cannot be read ({error})"))
                    continue
            if f.endswith(".lean"):
                found.append(here / f)
    return sorted(found), failures


def read_source(path: Path) -> tuple[str | None, str | None]:
    """The bytes of the file `path`, decoded as strict UTF-8 with each `"\\r"` kept, and no reason; or no text
    and the reason: `is not UTF-8` when the bytes are not UTF-8, `cannot be read (<class>)` when the read
    raises an `OSError` of that class."""
    try:
        return path.read_bytes().decode("utf-8"), None
    except UnicodeDecodeError:
        return None, "is not UTF-8"
    except OSError as error:
        return None, f"cannot be read ({type(error).__name__})"


def in_plant_folder(parts: tuple[str, ...], test: str) -> bool:
    """Whether the first three of `parts`, the segments of a path from the repo root, are `lean`, `test` and
    `Plant`."""
    return parts[:3] == ("lean", test, PLANT)


def is_lint_file(parts: tuple[str, ...], lint: str) -> bool:
    """Whether `parts`, the segments of a path from the repo root, are `lean` and `<lint>.lean`."""
    return parts == ("lean", f"{lint}.lean")


def check(root: Path) -> list[str]:
    return report(root)[0]


def report(root: Path) -> tuple[list[str], int]:
    """The failures of the repo at `root` and the number of `.lean` files that `lean_sources(root / "lean")`
    finds. The failures: `lean/` cannot be examined (`lakefile_names.folder_there`), the line
    `<root>/lean: cannot be read (<class>)`, with the number 0; else `lean/` is not a directory, with the
    number 0; else each failure of the walk; then,
    when the walk finds no file and has no failure, that `lean/` holds no `.lean` file outside `.lake`; else,
    when it finds a file, the failure line of `lakefile_names.library_names(root)`, with no source file read,
    and that line is left out when a failure of the walk has the path `root / "lean" / "lakefile.lean"`;
    else, per file, one line when `read_source` does not read it, or, in line order, each hit of its blanked
    source and, when the file ends inside a block comment, a string literal, a `{…}` hole or a raw string
    literal, that construct at the line where it opens, or, when it ends inside none of those and a bracket
    of its blanked source stays open, the line `ends inside …` of `open_bracket` at the line of that bracket.
    A hit of the kind `sorryAx` is left out for a file
    that `in_plant_folder` accepts with the test library name of `library_names`. A hit of the kind `partial`
    is left out for the file that `is_lint_file` accepts with the linter library name of `library_names`.
    Each path under `lean/` is printed from `root`."""
    lean = root / "lean"
    is_folder, error = lakefile_names.folder_there(lean)
    if error is not None:
        return [f"{lean}: cannot be read ({error})"], 0
    if not is_folder:
        return [f"{lean}: not a directory"], 0
    sources, unwalked = lean_sources(lean)
    failures = [f"{path.relative_to(root)}: {reason}" for path, reason in unwalked]
    if not sources:
        return failures or [f"{lean}: no `.lean` file outside `.lake`"], 0
    names, failure = lakefile_names.library_names(root)
    if names is None:
        if not any(path == lean / "lakefile.lean" for path, _ in unwalked):
            failures.append(failure)
        return failures, len(sources)
    for path in sources:
        text, unread = read_source(path)
        if text is None:
            failures.append(f"{path.relative_to(root)}: {unread}")
            continue
        code, still_open = blank_code(text)
        hits = code_hits(code)
        parts = path.relative_to(root).parts
        if in_plant_folder(parts, names.test):
            hits = [hit for hit in hits if hit[1] != PLANT_EXEMPT]
        if is_lint_file(parts, names.lint):
            hits = [hit for hit in hits if hit[1] != LINT_EXEMPT]
        if still_open is None:
            still_open = open_bracket(code)
        if still_open is not None:
            hits.append((still_open[0], f"ends inside {still_open[1]}"))
            hits.sort(key=lambda hit: hit[0])
        for lineno, kind in hits:
            failures.append(f"{path.relative_to(root)}:{lineno}: {kind}")
    return failures, len(sources)


def command(root: Path) -> int:
    failures, count = report(root)
    for f in failures:
        print(f)
    if failures:
        print(f"check_lean_source: {len(failures)} failure(s)")
        return 1
    print(f"check_lean_source: ok ({count} file(s))")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
