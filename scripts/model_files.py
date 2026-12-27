"""Give the files of a model root: the two generated files, the Rust files that their docstrings name, the
manifest `generated.sha256`, and the names of a template and of an external file.

A model root `<R>` is a folder that holds `lean/lakefile.lean`, and `<L>` is the name `lib` of
`lakefile_names.library_names(<R>)`. The crate folder is `<R>/..`. A path of this module is written from
`<R>`, with `/`. The lines of a text are the texts between its `"\\n"` characters.

The generated files are `lean/<L>Gen/Funs.lean` and `lean/<L>Gen/Types.lean`. The external files are
`lean/<L>Gen/FunsExternal.lean` and `lean/<L>Gen/TypesExternal.lean`, and the template of each has the name
`FunsExternal_Template.lean` or `TypesExternal_Template.lean`.

A source path of a text is the `<path>` of an occurrence of `'<path>', lines <n>:<n>-<n>:<n>`, where `<path>`
holds no `'` and each `<n>` is a run of the digits `0-9`, on a line that holds `Source: '`, when `<path>` does
not start with `/`. A source path fits when it is not empty and holds no backslash and no character below
U+0020. A line that holds `Source: '` and no such occurrence is a line of another form.

The expected paths of a root are its two generated files and `../<path>` per source path of their texts.

The manifest `generated.sha256` is a UTF-8 text. Each line is a file line: 64 characters of `0-9a-f`, two
spaces and a path that is not empty and holds no backslash and no character below U+0020. The path of a file
line is the path of no earlier file line and sorts after the path of the line before it, by code point. A text
that is not empty ends with `"\\n"`. A path is read from `<R>`.

A path is behind a symlink when a prefix of one or more of its segments, the path itself left out, is a
symlink; its line names the shortest such prefix, and its file is not opened.

`manifest_failures(root)` gives these lines, each that applies:

1. The failure line of `lakefile_names.library_names(root)`, and then no other line.
2. One of `generated.sha256: missing`, `: is a symlink`, `: is not a regular file`,
   `: not readable: <strerror>` and `: is not UTF-8`. Else, in line order,
   ``generated.sha256:<n>: expected `<64 hex digits>  <path>` `` per line of another form;
   ``generated.sha256:<n>: path `<p>` is also the path of line <m>`` per file line whose path is that of an
   earlier file line, with the first such line `<m>`; and
   ``generated.sha256:<n>: path `<p>` does not sort after the path of line <n-1>`` per other file line that
   follows a file line and whose path sorts before the path of that line. Then
   `generated.sha256: no newline at the end`.
3. Per generated file, `Funs.lean` first, the first that applies of
   ``<path>: is behind the symlink `<prefix>` ``, `<path>: missing`, `<path>: is a symlink`,
   `<path>: is not a regular file`, `<path>: not readable: <strerror>` and `<path>: is not UTF-8`; and else
   ``<path>:<n>: the line holds `Source: '` and no text of the form `'<path>', lines <n>:<n>-<n>:<n>` `` per
   line of another form of its text, in line order, with the number `<n>` of the line, from 1, and then
   ``<path>: source path `<p>` holds a backslash or a control character, or is empty`` per source path of its
   text that does not fit, sorted by code point.
4. When 2 gives no line: per path of the manifest, in line order, a generated file with a line of 3 left out,
   the first that applies of `<path>: not expected in generated.sha256` when 3 gives no line and the path is
   no expected path, ``<path>: is behind the symlink `<prefix>` ``, `<path>: missing`,
   `<path>: is a symlink`, `<path>: is not a regular file`, `<path>: not readable: <strerror>`, and
   `<path>: differs from generated.sha256` when the sha256 hash of the bytes of the file is not the hash of
   its line. The file of a path with the `not expected` line is not opened. When 3 gives a line, no path
   has the `not expected` line, and a path that is no expected path is read as each other path of the
   manifest.
5. When 2 and 3 give no line: `<path>: no line in generated.sha256` per expected path that the manifest does
   not hold, sorted by code point.

The entry names of a template text are the names of its `axiom` commands, and the declared names of an
external text are the names of its `def`, `structure`, `inductive`, `abbrev`, `instance`, `opaque` and `class`
commands. A command of this module is read from the text with each character but a newline replaced by a
space in each comment, each `"…"` string literal, each char literal and each attribute group. A comment is a
`--` line comment or a `/- … -/` block comment, which nests, and a string literal holds no comment. A char
literal is `'`, then one character other than `\\`, `'` and a newline, or `\\` and then `x` and two characters
of `0-9A-Fa-f`, `u` and four of them, or one character other than a newline, and then `'`. A `'` that follows
a letter, a digit or one of `_`, `'`, `!` and `?` starts no char literal. An attribute group runs from `@[`
to the `]` that closes it, and a `[` inside it opens a nested pair. A command starts at the start of a line
with optional spaces and tabs, then zero or more of the words `private`, `protected`, `public`,
`noncomputable`, `unsafe`, `partial`, `nonrec`, `meta`, `local` and `scoped`, each followed by white space,
then its keyword, white space and its name; `class inductive` and `class abbrev` are read as `inductive` and
`abbrev`, and `instance` may have `(priority …)` before its name. A name is one or more parts joined by `.`.
A part is `«…»`, or a run of characters with no white space and none of ``. « » ( ) { } [ ] ⦃ ⦄ ⟨ ⟩ : = , ; | @ "``.
A name is given as it is written, with no namespace of the text added.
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

MANIFEST = "generated.sha256"
GENERATED = ("Funs.lean", "Types.lean")
EXTERNAL = {"FunsExternal_Template.lean": "FunsExternal.lean", "TypesExternal_Template.lean": "TypesExternal.lean"}
CRATE = ".."
SOURCE_MARK = "Source: '"
SOURCE_RE = re.compile(r"'([^']*)', lines [0-9]+:[0-9]+-[0-9]+:[0-9]+")
SOURCE_FORM = "'<path>', lines <n>:<n>-<n>:<n>"
CHAR_RE = re.compile(r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.)|[^\\'\n])'")
NAME_CHARS = "_'!?"
FILE_RE = re.compile(r"([0-9a-f]{64})  (.+)")
PART = r"(?:«[^»\n]+»|[^\s.«»(){}\[\]⦃⦄⟨⟩:=,;|@\"]+)"
WORDS = "private|protected|public|noncomputable|unsafe|partial|nonrec|meta|local|scoped"
COMMAND = (
    r"^[ \t]*(?:(?:" + WORDS + r")\s+)*(?:class\s+(?=(?:inductive|abbrev)\s))?(?:%s)\s+"
    r"(?:\(priority[^)]*\)\s*)?(" + PART + r"(?:\." + PART + r")*)"
)
ENTRY_RE = re.compile(COMMAND % "axiom", re.MULTILINE)
DECLARED_RE = re.compile(COMMAND % "def|structure|inductive|abbrev|instance|opaque|class", re.MULTILINE)


def gen_folder(lib: str) -> str:
    """The folder of the generated library of the library name `lib`: `lean/<lib>Gen`."""
    return f"lean/{lib}Gen"


def generated_paths(lib: str) -> list[str]:
    """The paths of the two generated files of the library name `lib`, `Funs.lean` first."""
    return [f"{gen_folder(lib)}/{name}" for name in GENERATED]


def external_paths(lib: str) -> dict[str, str]:
    """The map from the name of each template, `FunsExternal_Template.lean` first, to the path of its external
    file for the library name `lib`."""
    return {template: f"{gen_folder(lib)}/{name}" for template, name in EXTERNAL.items()}


def source_paths(text: str) -> list[str]:
    """The source paths of `text`, each one time, sorted by code point."""
    found: set[str] = set()
    for line in text.split("\n"):
        if SOURCE_MARK in line:
            found.update(path for path in SOURCE_RE.findall(line) if not path.startswith("/"))
    return sorted(found)


def unmatched_lines(text: str) -> list[int]:
    """The numbers, from 1, of the lines of `text` that hold `Source: '` and no occurrence of
    `'<path>', lines <n>:<n>-<n>:<n>`, in line order."""
    return [
        lineno
        for lineno, line in enumerate(text.split("\n"), start=1)
        if SOURCE_MARK in line and SOURCE_RE.search(line) is None
    ]


def fits(path: str) -> bool:
    """Whether `path` is not empty and holds no backslash and no character below U+0020."""
    return bool(path) and "\\" not in path and min(path) >= " "


def sha256_hex(data: bytes) -> str:
    """The sha256 hash of the bytes `data`, as 64 characters of `0-9a-f`."""
    return hashlib.sha256(data).hexdigest()


def file_bytes(path: str) -> bytes:
    """The bytes of the file at `path`."""
    with open(path, "rb") as handle:
        return handle.read()


def read_plain(base: Path, path: str, label: str | None = None) -> tuple[bytes | None, str | None]:
    """The bytes of the file at `path`, a path from the folder `base` with `/`, and `None`; or `None` and the
    first failure line that applies: ``<label>: is behind the symlink `<prefix>` ``, `<label>: missing`,
    `<label>: is a symlink`, `<label>: is not a regular file`, `<label>: not readable: <strerror>`. `label` is
    `path` when it is `None`. The first line is that of the shortest prefix of one or more segments of
    `path`, `path` itself left out, that is a symlink; `<prefix>` is that prefix, after the text that stands
    before `path` in a `label` that ends with `path`. A `..` segment of `path` is resolved by the file
    system. A file behind a symlink and a symlink are not opened."""
    label = path if label is None else label
    lead = label[: len(label) - len(path)] if label.endswith(path) else ""
    parts = path.split("/")
    target = os.path.join(base, *parts)
    try:
        for end in range(1, len(parts)):
            if stat.S_ISLNK(os.lstat(os.path.join(base, *parts[:end])).st_mode):
                return None, f"{label}: is behind the symlink `{lead}{'/'.join(parts[:end])}`"
        mode = os.lstat(target).st_mode
        if stat.S_ISLNK(mode):
            return None, f"{label}: is a symlink"
        if not stat.S_ISREG(mode):
            return None, f"{label}: is not a regular file"
        return file_bytes(target), None
    except FileNotFoundError:
        return None, f"{label}: missing"
    except OSError as exc:
        return None, f"{label}: not readable: {exc.strerror or exc}"


def text_sources(path: str, data: bytes) -> tuple[list[str], list[str]]:
    """The source paths that fit of the generated file with the path `path` and the bytes `data`, sorted by
    code point, and its failure lines: `<path>: is not UTF-8`, with no source path; else the line of the
    module docstring per line of another form (`unmatched_lines`), in line order, and then its source path
    line per source path that does not fit, sorted by code point."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return [], [f"{path}: is not UTF-8"]
    sources = source_paths(text)
    unfit = [
        f"{path}:{lineno}: the line holds `{SOURCE_MARK}` and no text of the form `{SOURCE_FORM}`"
        for lineno in unmatched_lines(text)
    ]
    unfit.extend(
        f"{path}: source path `{source}` holds a backslash or a control character, or is empty"
        for source in sources
        if not fits(source)
    )
    return [source for source in sources if fits(source)], unfit


def survey(root: Path, lib: str) -> tuple[dict[str, bytes], list[str], dict[str, list[str]]]:
    """The generated files of the root `root` for the library name `lib`, read one time each: the bytes of
    each file that `read_plain` gives, under its path; the two paths and `../<p>` per source path `<p>` that
    fits of each file that is UTF-8, sorted by code point; and the failure lines of each generated file that
    has one, under its path, `Funs.lean` first: the line of `read_plain`, or else the lines of
    `text_sources`."""
    files: dict[str, bytes] = {}
    paths = set(generated_paths(lib))
    faults: dict[str, list[str]] = {}
    for path in generated_paths(lib):
        data, failure = read_plain(root, path)
        if data is None:
            faults[path] = [failure]
            continue
        files[path] = data
        sources, unfit = text_sources(path, data)
        paths.update(f"{CRATE}/{source}" for source in sources)
        if unfit:
            faults[path] = unfit
    return files, sorted(paths), faults


def expected_paths(root: Path, lib: str) -> tuple[list[str], list[str]]:
    """The expected paths of the root `root` for the library name `lib`, sorted by code point, and the failure
    lines of 3 of the module docstring. With a failure line, the list holds the two generated files and the
    paths that the files without a `read_plain` line and without `is not UTF-8` give."""
    _, paths, faults = survey(root, lib)
    return paths, [line for lines in faults.values() for line in lines]


def manifest_hashes(crate: Path, generated: Mapping[str, bytes]) -> tuple[dict[str, str], list[str]]:
    """The map from a path to its sha256 hash for the generated files `generated`, a map from the path of a
    generated file to its bytes, and the crate folder `crate`; and the failure lines. The map holds each path
    of `generated` with the hash of its bytes, and `../<p>` with the hash of the bytes of `crate/<p>` per
    source path `<p>` of `generated` that fits and that `read_plain` gives. The failure lines: the lines of
    `text_sources` per path of `generated`, in the order of the map; then the line of `read_plain`, which
    starts with `../<p>`, per source path that fits, each one time, sorted by code point."""
    hashes: dict[str, str] = {}
    failures: list[str] = []
    found: set[str] = set()
    for path, data in generated.items():
        hashes[path] = sha256_hex(data)
        sources, unfit = text_sources(path, data)
        found.update(sources)
        failures.extend(unfit)
    for source in sorted(found):
        label = f"{CRATE}/{source}"
        data, failure = read_plain(crate, source, label)
        if data is None:
            failures.append(failure)
        else:
            hashes[label] = sha256_hex(data)
    return hashes, failures


def manifest_text(hashes: Mapping[str, str]) -> str:
    """The manifest text for the map `hashes` from a path to its hash: per path, sorted by code point, the
    line of the hash, two spaces and the path. Each line ends with `"\\n"`."""
    return "".join(f"{hashes[path]}  {path}\n" for path in sorted(hashes))


def root_manifest_text(root: Path, lib: str) -> tuple[str | None, list[str]]:
    """The manifest text of the root `root` for the library name `lib`, and no line; or `None` and the failure
    lines. The text is `manifest_text` of `manifest_hashes` for the crate folder `root/..` and the generated
    files that `read_plain` gives. The failure lines are the line of `read_plain` per other generated file,
    `Funs.lean` first, and then those of `manifest_hashes`."""
    files: dict[str, bytes] = {}
    failures: list[str] = []
    for path in generated_paths(lib):
        data, failure = read_plain(root, path)
        if data is None:
            failures.append(failure)
        else:
            files[path] = data
    hashes, more = manifest_hashes(Path(os.path.join(root, CRATE)), files)
    failures.extend(more)
    return (None, failures) if failures else (manifest_text(hashes), [])


def parse_manifest(text: str) -> tuple[dict[str, str], list[str]]:
    """The entries and the failure lines of the manifest text `text`. The entries map the path of each file
    line to its hash, in line order; a path of two file lines has the hash of the first. The failure lines
    are the form lines of 2 of the module docstring. An empty `text` has no line and no failure line."""
    lines = text.split("\n") if text else []
    ended = text.endswith("\n")
    if ended:
        lines.pop()
    failures: list[str] = []
    entries: dict[str, str] = {}
    first: dict[str, int] = {}
    before: str | None = None
    for lineno, line in enumerate(lines, start=1):
        match = FILE_RE.fullmatch(line)
        if match is None or not fits(match.group(2)):
            failures.append(f"{MANIFEST}:{lineno}: expected `<64 hex digits>  <path>`")
            before = None
            continue
        digest, path = match.groups()
        if path in first:
            failures.append(f"{MANIFEST}:{lineno}: path `{path}` is also the path of line {first[path]}")
        elif before is not None and path < before:
            failures.append(f"{MANIFEST}:{lineno}: path `{path}` does not sort after the path of line {lineno - 1}")
        first.setdefault(path, lineno)
        entries.setdefault(path, digest)
        before = path
    if text and not ended:
        failures.append(f"{MANIFEST}: no newline at the end")
    return entries, failures


def read_manifest(root: Path) -> tuple[dict[str, str], list[str]]:
    """The entries and the failure lines of the manifest file `root/generated.sha256`: no entry and the one
    line of `read_plain`, or no entry and `generated.sha256: is not UTF-8`, or `parse_manifest` of the bytes
    of the file, decoded as UTF-8."""
    data, failure = read_plain(root, MANIFEST)
    if data is None:
        return {}, [failure]
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return {}, [f"{MANIFEST}: is not UTF-8"]
    return parse_manifest(text)


def manifest_failures(root: Path) -> list[str]:
    """The failure lines of the manifest of the root `root`, as the module docstring has them."""
    names, failure = lakefile_names.library_names(root)
    if names is None:
        return [failure]
    entries, failures = read_manifest(root)
    listed = not failures
    files, expected, faults = survey(root, names.lib)
    failures.extend(line for lines in faults.values() for line in lines)
    if not listed:
        return failures
    for path, digest in entries.items():
        if path in faults:
            continue
        if not faults and path not in expected:
            failures.append(f"{path}: not expected in {MANIFEST}")
            continue
        data, failure = (files[path], None) if path in files else read_plain(root, path)
        if data is None:
            failures.append(failure)
        elif sha256_hex(data) != digest:
            failures.append(f"{path}: differs from {MANIFEST}")
    if not faults:
        failures.extend(f"{path}: no line in {MANIFEST}" for path in expected if path not in entries)
    return failures


def code_text(text: str) -> str:
    """`text` with each character but a newline replaced by a space in each comment, each string literal,
    each char literal and each attribute group. A comment is a `--` line comment or a `/- … -/` block
    comment, which nests. A string literal runs from `"` to the next `"`, with `\\` as its escape character,
    and holds no comment. A char literal is a match of `CHAR_RE` at a `'` that follows no letter, no digit
    and no character of `NAME_CHARS`; each other `'` is kept. An attribute group runs from `@[` to the `]`
    that closes it; a `[` inside the group opens a nested pair, and a comment, a string literal and a char
    literal inside it are read as outside it. A block comment, a string literal and an attribute group with
    no end run to the end of `text`."""
    out: list[str] = []
    i, comment, depth, in_string = 0, 0, 0, False
    while i < len(text):
        char, two = text[i], text[i : i + 2]
        blank = "\n" if char == "\n" else " "
        if comment:
            if two in ("/-", "-/"):
                comment += 1 if two == "/-" else -1
                out.append("  ")
                i += 2
                continue
            out.append(blank)
        elif in_string:
            if char == "\\":
                out.append("".join("\n" if escaped == "\n" else " " for escaped in two))
                i += 2
                continue
            in_string = char != '"'
            out.append(blank)
        elif two == "/-":
            comment = 1
            out.append("  ")
            i += 2
            continue
        elif two == "--":
            end = text.find("\n", i)
            end = len(text) if end == -1 else end
            out.append(" " * (end - i))
            i = end
            continue
        elif char == '"':
            in_string = True
            out.append(blank)
        elif char == "'" and not (i and (text[i - 1].isalnum() or text[i - 1] in NAME_CHARS)) and (
            literal := CHAR_RE.match(text, i)
        ):
            out.append(" " * (literal.end() - i))
            i = literal.end()
            continue
        elif depth:
            depth += (char == "[") - (char == "]")
            out.append(blank)
        elif two == "@[":
            depth = 1
            out.append("  ")
            i += 2
            continue
        else:
            out.append(char)
        i += 1
    return "".join(out)


def entry_names(text: str) -> list[str]:
    """The names of the `axiom` commands of the template text `text`, in text order."""
    return ENTRY_RE.findall(code_text(text))


def declared_names(text: str) -> list[str]:
    """The names of the `def`, `structure`, `inductive`, `abbrev`, `instance`, `opaque` and `class` commands of
    the external text `text`, in text order."""
    return DECLARED_RE.findall(code_text(text))
