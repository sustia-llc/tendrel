#!/usr/bin/env python3
"""Check THEOREM_MAP.md coverage between the Tendrel library and the witness folders of the workspace members.

The library is lean/Tendrel.lean plus every file under lean/Tendrel/. The
members are the entries of the `members` list in the `[workspace]` table of
the root Cargo.toml: an entry `crates/<dir>` is that folder, and the entry
`crates/*` is each folder directly under crates/. A `<dir>` is a name of
word characters and `-`. The witness
folder of a member is its tests/formalization_lean/. Exit 0,
printing the number of its theorems and of the table rows, when lean/ is a
directory and the library has a file, no library file ends inside a block
comment, a string literal, a `{…}` hole or a raw string literal, and every
`theorem`/`lemma` in the library has a THEOREM_MAP row whose Rust test exists,
or an opt-out `-- WITNESS: none (<reason>)` separated from the declaration
only by blank lines, comments, docstrings and attributes; and when the test
column of every non-`mathlib:` row is
`crates/<dir>/tests/formalization_lean/<file>.rs::<fn>` with `crates/<dir>` a
member, and names a test file that holds exactly one
`/// THEOREM_MAP: <id>` tag on a fn of the named name, and when every tag
under a witness folder whose line does not start inside a `/* … */`
block comment or a string literal is placed as follows: the line after it is
`#[test]` or `#[<path>::test]` / `#[<path>::test(...)]` (a trailing `//`
comment allowed), the first line after that which is not blank, a `//`/`///`
comment other than a tag, or a single-line `#[...]` attribute is the `fn`, and
no `#[…]` attribute on a line in between, and none on a line of the run
directly above the tag of lines that hold only whitespace, `//` and `/* … */`
comments and attributes (an attribute may span lines and a line may hold
several), up to the nearest tag, is `#[ignore…]` or `#[should_panic…]`;
a tag line that starts inside a block comment or a string
literal is not a tag; and when no line of a `.rs` file under a witness
folder, comments included, contains the text `cfg` at the
start of a word (which covers `cfg_attr`); and when THEOREM_MAP.md has a
`| Lean id` header line and every line of its table (the lines after the
header up to the first line not starting with `|`) is a separator or a row of
three cells; and when the root Cargo.toml exists, can be read, is UTF-8 and
valid TOML, has no `[package]` table and has a
`[workspace]` table with no `exclude` key, no `default-members` key and a
`members` list that is not empty and whose entries
each have one of the two forms above; and when, under the entry `crates/*`,
crates/ is a folder that can be listed and the name of each folder directly
under it that holds a Cargo.toml is a `<dir>` (a folder there with no
Cargo.toml is a member under any name, and fails as a member with no
Cargo.toml); and when the list gives a member (`crates/*` over a crates/ that
holds no folder gives none); and when no `.rs` file outside the
witness folders holds a tag. That search reads each `.rs` file under the repo
root that is neither under the root target/ nor under a folder whose name
starts with `.`, a second copy of the repo in a folder of another name
included, and it does not read `.gitignore`. That search and the read of a
witness folder each fail on a folder that they cannot list and on a symlink
to a folder below their start folder (the repo root, the witness folder),
which they do not follow. A `.rs`
file of that search, of a witness folder or of the module tree of a test
target that cannot be read or is not
UTF-8 is a failure, printed once. And when, for each member, its Cargo.toml exists,
can be read, is UTF-8 and valid TOML and holds `workspace = true` in its
`[lints]` table, and every file
under its witness folder holding a tag is in the module tree of a test
target of the member, and no target whose module tree holds such a file comes
from a `[[test]]` table with a non-empty `required-features`, `test = false`
or `harness = false`, and, under `autotests = false`, some `[[test]]` table's
module tree holds such a file. The test targets of a member are the
`[[test]]` tables of its Cargo.toml, whose root file is, under the member
folder, the table's `path`, else `tests/<name>.rs` when it exists,
else `tests/<name>/main.rs`, and, unless `autotests = false`, each
`tests/<name>.rs` and `tests/<name>/main.rs` whose name no table has and
which is no table's root file. A module tree follows, with comments
stripped, the `mod x;` declarations from the root whose enclosing braces are
all inline `mod` blocks (brace depth counted on every line, at any
indentation) and which neither carry a `#[cfg(…)]` attribute, nor sit in an
inline block that carries one, nor sit in a file or an inline block that
holds an inner `#![cfg(…)]` attribute: under inline blocks `a`, …, `b`, to
`x.rs`, else `x/mod.rs`, under `D/a/…/b`, where `D` is the directory of the
declaring file when it is the root, a `mod.rs` or a file loaded through
`#[path]`, and `foo/` for any other `foo.rs`; with a `#[path = "p"]`
attribute directly before the declaration (same line or lines above), to `p`
under the directory of the declaring file outside any inline block and under
`D/a/…/b` inside one. Exit 1 otherwise, printing each failure (each misplaced
tag, each line holding that text once, with its file and line and the text
matched, each malformed table line with its line, each such `[[test]]` table
with its name, each unreached tagged file, each `members` entry of another
form, each folder under crates/ of another name, each member Cargo.toml
without `workspace = true` in `[lints]`, each tagged file outside the witness
folders, each unread file, folder and symlink) on its own line.

Usage: check_theorem_map.py [REPO_ROOT]
"""

from __future__ import annotations

import bisect
import itertools
import os
import re
import sys
import tomllib
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_lean_source import MODIFIERS, PREFIX, Unterminated, strip_code  # noqa: E402

COMPONENT = r"(?:[A-Za-z_][\w'!?]*|«[^»\n]*»)"
NAME = rf"{COMPONENT}(?:\.{COMPONENT})*"
DECL_RE = re.compile(rf"^\s*{PREFIX}{MODIFIERS}(?:theorem|lemma)\s+({NAME})")
DECL_KEYWORD_ONLY_RE = re.compile(rf"^\s*{PREFIX}{MODIFIERS}(?:theorem|lemma)\s*$")
NAME_RE = re.compile(rf"^\s*({NAME})")
ATTR_START_RE = re.compile(r"^\s*@\[")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([\w.]+)")
SECTION_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|noncomputable|meta)\s+)*section(?:\s+([\w.]+))?\s*$"
)
MUTUAL_RE = re.compile(r"^\s*mutual\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([\w.]+))?\s*$")
OPT_OUT_RE = re.compile(r"^\s*--\s*WITNESS:\s*none\s*\(.+\)\s*$")
ROW_RE = re.compile(r"^\|\s*(?P<id>[^|]+?)\s*\|\s*(?P<test>[^|]+?)\s*\|\s*(?P<anchor>[^|]*?)\s*\|\s*$")
SEPARATOR_RE = re.compile(r"^\|(?:\s*:?-+:?\s*\|)+\s*$")
MOD_ITEM_RE = re.compile(r"(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+(?:r#)?(\w+)\s*([;{])")
PATH_ATTR_RE = re.compile(r'^#\[\s*path\s*=\s*"([^"]*)"\s*\]$')
CFG_ATTR_RE = re.compile(r"^#\[\s*cfg\s*\(")
INNER_CFG_ATTR_RE = re.compile(r"^#!\[\s*cfg\s*\(")
RAW_STR_START_RE = re.compile(r'[bc]?r(#*)"')
STR_START_RE = re.compile(r'[bc]?"')
CHAR_RE = re.compile(r"b?'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]{1,6}\}|.)|[^\\'\n])'")
TEST_REF_FORM = "crates/<dir>/tests/formalization_lean/<file>.rs::<fn>"
TEST_REF_RE = re.compile(r"^crates/(?P<dir>[\w-]+)/tests/formalization_lean/(?P<file>[\w/]+\.rs)::(?P<fn>\w+)$")
MEMBER_RE = re.compile(r"^crates/(?P<dir>[\w-]+|\*)$")
DIR_RE = re.compile(r"[\w-]+")
WITNESS_DIR = ("tests", "formalization_lean")
TAG_RE = re.compile(r"^\s*///\s*THEOREM_MAP:\s*(\S+)\s*$")
TEST_FN_RE = re.compile(
    r"^\s*(?:pub(?:\s*\([^)]*\)\s*|\s+))?(?:const\s+)?(?:async\s+)?(?:extern(?:\s+\"[^\"]*\")?\s+)?"
    r"fn\s+(\w+)\s*[<(]"
)
TEST_ATTR_RE = re.compile(r"^\s*#\[(?:test|(?:\w+::)+test(?:\(.*\))?)\]\s*(?://.*)?$")
BETWEEN_RE = re.compile(r"^\s*(?:#\[.*\]\s*(?://.*)?|//.*)?$")
NOT_RUN_RE = re.compile(r"#\[\s*(?:ignore|should_panic)\b")
FORBIDDEN_RE = re.compile(r"\bcfg")


@dataclass(frozen=True)
class Decl:
    qualified: str
    path: Path
    line: int
    opted_out: bool


def library_files(lean_dir: Path, name: str = "Tendrel") -> list[Path]:
    root = lean_dir / f"{name}.lean"
    lib = lean_dir / name
    return ([root] if root.is_file() else []) + (sorted(lib.rglob("*.lean")) if lib.is_dir() else [])


def library_decls(lean_dir: Path) -> list[Decl]:
    return lean_decls(library_files(lean_dir))


def attribute_lines(lines: list[str]) -> set[int]:
    """Indices of lines forming an `@[…]` block alone on its lines (comments already stripped)."""
    marked: set[int] = set()
    i = 0
    while i < len(lines):
        if not ATTR_START_RE.match(lines[i]):
            i += 1
            continue
        depth, j, rest = 0, i, None
        while j < len(lines) and rest is None:
            for k, ch in enumerate(lines[j]):
                depth += (ch == "[") - (ch == "]")
                if depth == 0 and ch == "]":
                    rest = lines[j][k + 1 :]
                    break
            if rest is None:
                j += 1
        if rest is not None and not rest.strip():
            marked.update(range(i, j + 1))
        i = j + 1
    return marked


def pop_scopes(stack: list[tuple[str, str]], name: str | None) -> bool:
    """Pops the scopes that `end` (`name` is `None`) or `end <name>` closes from `stack`, which holds one scope
    per component of a dotted `namespace` or `section` name, and returns whether it popped one. `end` pops the
    top scope. `end <name>` pops, from the top, one named scope per component of `name`, last component first,
    while the name of the top scope is that component, and stops at the first that is not."""
    if not stack:
        return False
    if name is None:
        stack.pop()
        return True
    parts = name.split(".")
    popped = False
    while parts and stack and stack[-1][1] and stack[-1][1] == parts[-1]:
        parts.pop()
        stack.pop()
        popped = True
    return popped


def lean_decls(paths: list[Path]) -> list[Decl]:
    """The `theorem`/`lemma` declarations of the Lean files `paths`. Raises `Unterminated`, with the file, when
    a file ends inside a block comment, a string literal, a `{…}` hole or a raw string literal."""
    decls: list[Decl] = []
    for path in paths:
        # (kind, name); kind is "namespace", "section" or "mutual"; one entry per component of a dotted name
        stack: list[tuple[str, str]] = []
        source = path.read_text(encoding="utf-8")
        raw = source.splitlines()
        try:
            lines = strip_code(source).splitlines()
        except Unterminated as e:
            raise Unterminated(e.line, e.what, path) from None
        attrs = attribute_lines(lines)
        for i, line in enumerate(lines):
            m = NAMESPACE_RE.match(line)
            if m:
                stack.extend(("namespace", part) for part in m.group(1).split("."))
                continue
            m = SECTION_RE.match(line)
            if m:
                stack.extend(("section", part) for part in (m.group(1) or "").split("."))
                continue
            if MUTUAL_RE.match(line):
                stack.append(("mutual", ""))
                continue
            m = END_RE.match(line)
            if m and pop_scopes(stack, m.group(1)):
                continue
            name = None
            m = DECL_RE.match(line)
            if m:
                name = m.group(1)
            elif DECL_KEYWORD_ONLY_RE.match(line):
                for follow in lines[i + 1 : i + 3]:
                    fm = NAME_RE.match(follow)
                    if fm:
                        name = fm.group(1)
                        break
            if name is None:
                continue
            namespaces = [name for (kind, name) in stack if kind == "namespace"]
            if name.startswith("_root_."):
                qualified = name.removeprefix("_root_.")
            else:
                qualified = ".".join([*namespaces, name]) if namespaces else name
            qualified = qualified.replace("«", "").replace("»", "")
            opted = False
            j = i - 1
            while j >= 0 and (not lines[j].strip() or j in attrs):
                if OPT_OUT_RE.match(raw[j]):
                    opted = True
                    break
                j -= 1
            decls.append(Decl(qualified, path, i + 1, opted))
    return decls


def map_rows(map_path: Path) -> tuple[dict[str, tuple[str, int]], list[str]]:
    """The rows of the table that starts at the first `| Lean id` line and ends before the first later line not
    starting with `|`, as Lean id → (test column, line), and the failures: each duplicate id, each line of the
    table after the header that is neither a separator nor a row of three cells, and a missing `| Lean id`
    header. Lines after the table are not read."""
    rows: dict[str, tuple[str, int]] = {}
    failures: list[str] = []
    in_table = False
    for i, line in enumerate(map_path.read_text(encoding="utf-8").splitlines()):
        if not in_table:
            in_table = line.startswith("| Lean id")
            continue
        if not line.startswith("|"):
            break
        if SEPARATOR_RE.match(line):
            continue
        m = ROW_RE.match(line)
        if not m:
            failures.append(f"THEOREM_MAP.md:{i + 1}: table line is not a row `| <id> | <test> | <anchor> |`")
            continue
        lean_id = m.group("id")
        if lean_id in rows:
            failures.append(f"THEOREM_MAP.md:{i + 1}: duplicate row for `{lean_id}` (first at line {rows[lean_id][1]})")
            continue
        rows[lean_id] = (m.group("test"), i + 1)
    if not in_table:
        failures.append("THEOREM_MAP.md: no `| Lean id` table header")
    return rows, failures


def inert_lines(text: str) -> set[int]:
    """The 0-based indices, in `text.splitlines()`, of the lines of the Rust source `text` that start inside a
    (nested) `/* … */` block comment or a string literal."""
    starts = list(itertools.accumulate(len(line) for line in text.splitlines(keepends=True)))
    inert: set[int] = set()
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif text.startswith("/*", i):
            j = block_comment_end(text, i)
        else:
            end = literal_end(text, i)
            j = end if end is not None else i + 1
        inert.update(k + 1 for k in range(bisect.bisect_right(starts, i), bisect.bisect_left(starts, j)))
        i = j
    return inert


def line_attributes(text: str) -> tuple[list[str], list[list[int]], list[bool]]:
    """Over the Rust source `text` with its comments blanked (`strip_rust_comments`): the outer `#[…]`
    attributes that open outside a string or char literal, each with its whitespace runs joined; per line of
    `text.splitlines()`, the indices of the attributes that hold a character of the line; and, per line,
    whether every character of it is inside such an attribute or is whitespace outside a string literal."""
    code = strip_rust_comments(text)
    n = len(code)
    in_attr, in_literal = bytearray(n), bytearray(n)
    spans: list[tuple[int, int]] = []
    i = 0
    while i < n:
        if code.startswith("#[", i):
            j = attribute_end(code, i + 1)
            spans.append((i, j))
            in_attr[i:j] = b"\x01" * (j - i)
        else:
            end = literal_end(code, i)
            j = i + 1 if end is None else end
            if end is not None:
                in_literal[i:j] = b"\x01" * (j - i)
        i = j
    bounds = [0, *itertools.accumulate(len(line) for line in text.splitlines(keepends=True))]
    held: list[list[int]] = [[] for _ in bounds[1:]]
    for index, (a, b) in enumerate(spans):
        for k in range(bisect.bisect_right(bounds, a) - 1, bisect.bisect_right(bounds, b - 1)):
            held[k].append(index)
    skippable = [
        all(in_attr[p] or (code[p].isspace() and not in_literal[p]) for p in range(bounds[k], bounds[k + 1]))
        for k in range(len(held))
    ]
    return [" ".join(code[a:b].split()) for a, b in spans], held, skippable


def read_rust(path: Path, reported: set[Path] | None = None) -> tuple[str | None, str | None]:
    """The text of the file `path`, decoded as strict UTF-8, and no failure; or no text and one failure that
    names `path`, when the read raises `OSError` (a dangling symlink included) or the bytes are not UTF-8.
    With `reported`, the resolved path of an unread file is added to it, and a file already in it gives no
    text and no failure."""
    try:
        return path.read_text(encoding="utf-8"), None
    except UnicodeDecodeError:
        failure = f"{path}: is not UTF-8"
    except OSError as error:
        failure = f"{path}: cannot be read ({type(error).__name__})"
    if reported is not None:
        if path.resolve() in reported:
            return None, None
        reported.add(path.resolve())
    return None, failure


def read_manifest(cargo: Path) -> tuple[dict[str, object] | None, str | None]:
    """The parsed TOML of the file `cargo` and no failure; or `None` and one failure that names `cargo`, when it
    is not a file (`missing`), cannot be read, is not UTF-8 or is not valid TOML."""
    if not cargo.is_file():
        return None, f"{cargo}: missing"
    try:
        return tomllib.loads(cargo.read_text(encoding="utf-8")), None
    except tomllib.TOMLDecodeError as error:
        return None, f"{cargo}: not valid TOML: {error}"
    except UnicodeDecodeError:
        return None, f"{cargo}: is not UTF-8"
    except OSError as error:
        return None, f"{cargo}: cannot be read ({type(error).__name__})"


def rust_files(top: Path, skipped: Callable[[Path], bool]) -> tuple[list[Path], list[str]]:
    """The `.rs` files under the folder `top`, and the failures, over the folders that the walk enters. The walk
    does not enter a folder for which `skipped` holds, and it reports nothing for it. It does not follow a
    symlink to a folder. The failures: one for each folder that it cannot list, and one for each symlink to a
    folder that is not skipped."""
    found: list[Path] = []
    failures: list[str] = []

    def unlisted(error: OSError) -> None:
        failures.append(f"{error.filename}: cannot be read ({type(error).__name__})")

    for folder, dirs, files in os.walk(top, onerror=unlisted):
        here = Path(folder)
        entered: list[str] = []
        for d in sorted(dirs):
            if skipped(here / d):
                continue
            if (here / d).is_symlink():
                failures.append(f"{here / d}: is a symlink to a folder, which the tag search does not follow")
            else:
                entered.append(d)
        dirs[:] = entered
        found.extend(here / name for name in sorted(files) if name.endswith(".rs"))
    return found, failures


def tagged_tests(
    tests_root: Path, reported: set[Path] | None = None
) -> tuple[dict[str, list[tuple[Path, str]]], set[Path], list[str]]:
    """The placed tags (id → (file, fn)), the resolved files holding a tag, and the tag-placement,
    forbidden-text, unread-file (`read_rust` with `reported`), unlisted-folder and symlinked-folder
    (`rust_files`) failures, over the `.rs` files under `tests_root`. A tag is
    a tag line that does not start
    inside a block comment or a string literal (`inert_lines`); the lines of a placement do not start inside
    one either. A tag whose test carries `#[ignore…]` or `#[should_panic…]` is a failure: among the attributes
    (`line_attributes`) that hold a character of a line between `#[test]` and the `fn`, or of a line in the run
    directly above the tag of lines that hold only whitespace, comments and attributes, up to the nearest tag."""
    tags: dict[str, list[tuple[Path, str]]] = {}
    tagged: set[Path] = set()
    failures: list[str] = []
    if not tests_root.is_dir():
        return tags, tagged, failures
    found, walk_failures = rust_files(tests_root, lambda _: False)
    failures.extend(walk_failures)
    for path in sorted(found):
        text, unread = read_rust(path, reported)
        if text is None:
            failures.extend([unread] if unread else [])
            continue
        lines = text.splitlines()
        inert = inert_lines(text)
        attrs, held, skippable = line_attributes(text)
        for i, line in enumerate(lines):
            forbidden = list(dict.fromkeys(FORBIDDEN_RE.findall(line)))
            if forbidden:
                failures.append(f"{path}:{i + 1}: contains the text {', '.join(f'`{t}`' for t in forbidden)}")
            m = TAG_RE.match(line)
            if not m or i in inert:
                continue
            tagged.add(path.resolve())
            fm = None
            near: list[int] = []
            if i + 1 < len(lines) and i + 1 not in inert and TEST_ATTR_RE.match(lines[i + 1]):
                j = i + 2
                while j < len(lines) and j not in inert and BETWEEN_RE.match(lines[j]) and not TAG_RE.match(lines[j]):
                    near.extend(held[j])
                    j += 1
                fm = TEST_FN_RE.match(lines[j]) if j < len(lines) and j not in inert else None
                j = i - 1
                while j >= 0 and skippable[j] and not (j not in inert and TAG_RE.match(lines[j])):
                    near.extend(held[j])
                    j -= 1
            blocking = [attrs[k] for k in dict.fromkeys(near) if NOT_RUN_RE.match(attrs[k])]
            if fm and blocking:
                failures.append(
                    f"{path}:{i + 1}: `/// THEOREM_MAP: {m.group(1)}` sits on a test that does not run "
                    f"or does not assert: {', '.join(f'`{b}`' for b in blocking)}"
                )
            elif fm:
                tags.setdefault(m.group(1), []).append((path, fm.group(1)))
            else:
                failures.append(
                    f"{path}:{i + 1}: `/// THEOREM_MAP: {m.group(1)}` is not on the line directly above "
                    "`#[test]` on a fn"
                )
    return tags, tagged, failures


def workspace_members(root: Path) -> tuple[list[Path], list[str]]:
    """The member folders that the `members` list of the `[workspace]` table of `root / "Cargo.toml"` names, and
    the failures. An entry `crates/<dir>` gives `root / "crates" / <dir>`, where `<dir>` is a name of word
    characters and `-`. The entry `crates/*` gives each folder directly under `root / "crates"` whose name is
    such a name or which holds no Cargo.toml. The failures: the failure of `read_manifest` on the root
    Cargo.toml, no `[workspace]` table, a `[package]` table
    beside it, an `exclude` key in it, a `default-members` key in it, no `members` list in it, an empty
    `members` list, each entry of another form, the entry `crates/*` when `root / "crates"` is not a folder
    or cannot be listed,
    each folder directly under `root / "crates"` that holds a Cargo.toml and has another name, under that
    entry, and a `members` list
    that gives no folder when no entry has a failure of its own (`crates/*` over a `root / "crates"` that
    holds no folder)."""
    cargo = root / "Cargo.toml"
    manifest, unread = read_manifest(cargo)
    if manifest is None:
        return [], [unread]
    workspace = manifest.get("workspace")
    if not isinstance(workspace, dict):
        return [], [f"{cargo}: no `[workspace]` table"]
    failures: list[str] = []
    if "package" in manifest:
        failures.append(f"{cargo}: has a `[package]` table beside `[workspace]`")
    for article, key in (("an", "exclude"), ("a", "default-members")):
        if key in workspace:
            failures.append(f"{cargo}: `[workspace]` has {article} `{key}` key, which this script does not handle")
    entries = workspace.get("members")
    if not isinstance(entries, list):
        return [], [*failures, f"{cargo}: `[workspace]` has no `members` list"]
    if not entries:
        return [], [*failures, f"{cargo}: `members` is empty"]
    members: list[Path] = []
    before = len(failures)
    for entry in entries:
        m = MEMBER_RE.fullmatch(entry) if isinstance(entry, str) else None
        if m is None:
            failures.append(f"{cargo}: `members` entry {entry!r} is not `crates/<dir>` or `crates/*`")
        elif m.group("dir") != "*":
            members.append(root / "crates" / m.group("dir"))
        elif not (root / "crates").is_dir():
            failures.append(f"{cargo}: `members` entry 'crates/*': `{root / 'crates'}` is not a folder")
        else:
            try:
                listed = sorted(d for d in (root / "crates").iterdir() if d.is_dir())
            except OSError as error:
                failures.append(f"{root / 'crates'}: cannot be read ({type(error).__name__})")
                continue
            for d in listed:
                if DIR_RE.fullmatch(d.name) or not (d / "Cargo.toml").is_file():
                    members.append(d)
                else:
                    failures.append(
                        f"{d}: the folder name is not word characters and `-`, under the `members` entry 'crates/*'"
                    )
    if not members and len(failures) == before:
        failures.append(f"{cargo}: `members` gives no member folder")
    return list(dict.fromkeys(members)), failures


def lints_failures(root: Path) -> list[str]:
    """One failure that names `root / "Cargo.toml"` when `read_manifest` reads that file and it does not hold
    `workspace = true` in a `[lints]` table; no failure for a file that `read_manifest` does not read."""
    cargo = root / "Cargo.toml"
    manifest, _ = read_manifest(cargo)
    if manifest is None:
        return []
    lints = manifest.get("lints")
    if isinstance(lints, dict) and lints.get("workspace") is True:
        return []
    return [f"{cargo}: `[lints]` does not hold `workspace = true`"]


def holds_tag(text: str) -> bool:
    """Whether the Rust source `text` holds a `/// THEOREM_MAP: <id>` line that does not start inside a block
    comment or a string literal (`inert_lines`)."""
    inert = inert_lines(text)
    return any(TAG_RE.match(line) and i not in inert for i, line in enumerate(text.splitlines()))


def stray_tag_failures(root: Path, members: list[Path], reported: set[Path] | None = None) -> list[str]:
    """One failure for each `.rs` file that holds a tag (`holds_tag`) and is under `root` and outside the
    `tests/formalization_lean/` folder of each folder of `members`. The search reads each `.rs` file under
    `root` that is neither under `root / "target"` nor under a folder whose name starts with `.`, a second
    copy of the repo in a folder of another name included, and it does not read `.gitignore`. Also one
    failure for each such `.rs` file that `read_rust` with `reported` does not read, for each folder that the
    search cannot list, and for each symlink to a folder that it meets outside the folders it does not enter
    (`rust_files`); it does not follow that symlink."""
    witness = {member.joinpath(*WITNESS_DIR) for member in members}
    found, failures = rust_files(
        root, lambda d: d in witness or d.name.startswith(".") or (d.parent == root and d.name == "target")
    )
    for path in found:
        text, unread = read_rust(path, reported)
        if text is None:
            failures.extend([unread] if unread else [])
        elif holds_tag(text):
            failures.append(
                f"{path}: holds a THEOREM_MAP tag outside the tests/formalization_lean/ folder of a workspace member"
            )
    return failures


def target_root(root: Path, table: dict[str, object]) -> Path | None:
    """The root file of a `[[test]]` table of the package folder `root`: `path`, else `tests/<name>.rs` when it
    exists, else `tests/<name>/main.rs`."""
    path = table.get("path")
    if isinstance(path, str):
        return (root / path).resolve()
    name = table.get("name")
    if not isinstance(name, str):
        return None
    flat = root / "tests" / f"{name}.rs"
    return (flat if flat.is_file() else root / "tests" / name / "main.rs").resolve()


@dataclass(frozen=True)
class Target:
    name: str
    root: Path
    table: dict[str, object] | None  # None for a target Cargo discovers without a `[[test]]` table


def test_targets(root: Path, manifest: dict[str, object]) -> tuple[list[Target], bool]:
    """The test targets of the package folder `root` with the parsed Cargo.toml `manifest`, and whether
    `autotests` is on: each `[[test]]` table with its root file, and,
    when `package.autotests` is not `false`, each `tests/<name>.rs` and `tests/<name>/main.rs` whose name no table
    has and which is no table's root file: a table whose root is such a file suppresses its auto target under any
    table name."""
    targets: list[Target] = []
    tables = manifest.get("test", [])
    for table in tables if isinstance(tables, list) else []:
        if not isinstance(table, dict):
            continue
        target = target_root(root, table)
        if target is not None:
            targets.append(Target(str(table.get("name", target)), target, table))
    package = manifest.get("package")
    autotests = not (isinstance(package, dict) and package.get("autotests") is False)
    tests_dir = root / "tests"
    if autotests and tests_dir.is_dir():
        names = {t.name for t in targets}
        roots = {t.root for t in targets}
        for path in sorted(tests_dir.glob("*.rs")) + sorted(tests_dir.glob("*/main.rs")):
            name = path.stem if path.parent == tests_dir else path.parent.name
            if name not in names and path.resolve() not in roots:
                targets.append(Target(name, path.resolve(), None))
    return targets, autotests


def literal_end(text: str, i: int) -> int | None:
    """The end index of the Rust string, raw string, byte string (`b"…"`, `br"…"`), C string (`c"…"`, `cr"…"`)
    or char literal starting at `i`, else `None`."""
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
        return None
    m = RAW_STR_START_RE.match(text, i)
    if m:
        close = text.find('"' + m.group(1), m.end())
        return len(text) if close < 0 else close + 1 + len(m.group(1))
    m = STR_START_RE.match(text, i)
    if m:
        j = m.end()
        while j < len(text) and text[j] != '"':
            j += 2 if text[j] == "\\" else 1
        return min(j + 1, len(text))
    m = CHAR_RE.match(text, i)
    return m.end() if m else None


def block_comment_end(text: str, i: int) -> int:
    """The index after the `*/` closing the (nested) block comment whose `/*` is at `i`, else `len(text)`."""
    depth, j, n = 1, i + 2, len(text)
    while j < n and depth:
        if text.startswith("/*", j):
            depth, j = depth + 1, j + 2
        elif text.startswith("*/", j):
            depth, j = depth - 1, j + 2
        else:
            j += 1
    return j


def strip_rust_comments(text: str) -> str:
    """`text` with each `//` line comment and each (nested) `/* … */` block comment replaced by spaces, its
    newlines kept, and string and char literals left as written."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/*", i):
            j = block_comment_end(text, i)
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        else:
            end = literal_end(text, i)
            j = end if end is not None else i + 1
            out.append(text[i:j])
            i = j
    return "".join(out)


def attribute_end(text: str, i: int) -> int:
    """The index after the `]` closing the attribute whose `[` is at `i` (string and char literals skipped)."""
    depth, j = 0, i
    while j < len(text):
        end = literal_end(text, j)
        if end is not None:
            j = end
            continue
        depth += (text[j] == "[") - (text[j] == "]")
        j += 1
        if depth == 0:
            return j
    return len(text)


@dataclass(frozen=True)
class ModDecl:
    name: str
    scopes: tuple[str, ...]  # names of the enclosing inline `mod` blocks, outermost first
    path: str | None  # the value of a `#[path = "…"]` attribute on it


def mod_decls(text: str) -> list[ModDecl]:
    """The `mod x;` declarations of the Rust source `text` whose enclosing braces are all inline `mod` blocks, and
    which neither carry a `#[cfg(…)]` attribute, nor sit in an inline `mod` block that carries one, nor follow
    an inner `#![cfg(…)]` attribute of `text` outside every brace block or of an inline `mod` block that
    encloses them. Comments are stripped first. Every `{` and `}` outside string and char literals opens and
    closes a brace block, on any line and at any indentation; a block opened by `mod foo {` is an inline `mod`
    block. The attributes of an item are the outer `#[…]` attributes directly before it, separated by whitespace
    only."""
    code = strip_rust_comments(text)
    decls: list[ModDecl] = []
    stack: list[tuple[str, bool] | None] = []  # (name, gated) for an inline `mod` block, None for any other block
    path: str | None = None
    gated = False
    file_gated = False
    at_item = True
    i, n = 0, len(code)
    while i < n:
        ch = code[i]
        if ch.isspace():
            i += 1
            continue
        if at_item and code.startswith("#[", i):
            j = attribute_end(code, i + 1)
            attr = code[i:j]
            pm = PATH_ATTR_RE.match(attr)
            if pm:
                path = pm.group(1)
            elif CFG_ATTR_RE.match(attr):
                gated = True
            i = j
            continue
        m = MOD_ITEM_RE.match(code, i) if at_item else None
        if m:
            inside = all(s is not None for s in stack)
            scope_gated = file_gated or any(s is not None and s[1] for s in stack)
            if m.group(2) == "{":
                stack.append((m.group(1), gated or scope_gated))
            elif inside and not gated and not scope_gated:
                decls.append(ModDecl(m.group(1), tuple(s[0] for s in stack if s is not None), path))
            path, gated, at_item = None, False, True
            i = m.end()
            continue
        if code.startswith("#![", i):
            j = attribute_end(code, i + 2)
            if INNER_CFG_ATTR_RE.match(code[i:j]):
                if not stack:
                    file_gated = True
                elif stack[-1] is not None:
                    stack[-1] = (stack[-1][0], True)
            i = j
            continue
        path, gated = None, False
        end = literal_end(code, i)
        if end is not None:
            at_item, i = False, end
            continue
        if ch == "{":
            stack.append(None)
        elif ch == "}" and stack:
            stack.pop()
        at_item = ch in "{};"
        i += 1
    return decls


def mod_children(path: Path, base: Path, text: str) -> list[tuple[Path, Path]]:
    """The (file, base) pairs of the `mod x;` declarations (`mod_decls`) of the file `path` with the source
    `text`, whose `mod x;` children resolve under `base`. Under the inline `mod` blocks `a`, …, `b`, a declaration resolves to `x.rs`,
    else `x/mod.rs`, under `base/a/…/b`; with `#[path = "p"]` it resolves to `p` under the directory of `path`
    outside any inline block and under `base/a/…/b` inside one. The base of a resolved `mod.rs` or `#[path]` file
    is its directory and that of any other file `foo.rs` is `foo/`."""
    children: list[tuple[Path, Path]] = []
    for d in mod_decls(text):
        scope = base.joinpath(*d.scopes)
        if d.path is not None:
            child = ((scope if d.scopes else path.parent) / d.path).resolve()
            children.append((child, child.parent))
        else:
            flat = scope / f"{d.name}.rs"
            child = (flat if flat.is_file() else scope / d.name / "mod.rs").resolve()
            children.append((child, child.parent if child.name == "mod.rs" else child.with_suffix("")))
    return children


def module_tree(
    target: Path,
    cache: dict[tuple[Path, Path], list[tuple[Path, Path]]] | None = None,
    unread: list[str] | None = None,
    reported: set[Path] | None = None,
) -> set[Path]:
    """The resolved files of the module tree rooted at the crate root `target`, whose `mod x;` children resolve
    under the directory of `target` and each file's under the base `mod_children` gives it. `cache` maps each
    (file, base) pair already parsed to its `mod_children`, shared across calls that pass the same dict. A file
    of the tree that `read_rust` with `reported` does not read has no children, and its failure, when it has
    one, is added to `unread`."""
    cache = {} if cache is None else cache
    reached: set[Path] = set()
    stack: list[tuple[Path, Path]] = [(target, target.parent)]
    while stack:
        path, base = stack.pop()
        if path in reached or not path.is_file():
            continue
        reached.add(path)
        if (path, base) not in cache:
            text, failure = read_rust(path, reported)
            if failure is not None and unread is not None:
                unread.append(failure)
            cache[(path, base)] = [] if text is None else mod_children(path, base, text)
        stack.extend(cache[(path, base)])
    return reached


def witness_target_failures(root: Path, tagged: set[Path], reported: set[Path] | None = None) -> list[str]:
    """Failures of the test targets of the package folder `root` over the resolved files `tagged` holding a
    THEOREM_MAP tag: the failure of `read_manifest` on its
    Cargo.toml; a target whose module tree holds a tagged file and that has a non-empty `required-features`,
    `test = false` or `harness = false`; `autotests = false` with no `[[test]]` table whose tree holds a tagged
    file; each tagged file that no target's module tree holds; each file of a target's module tree that
    `read_rust` with `reported` does not read."""
    cargo = root / "Cargo.toml"
    manifest, unread_manifest = read_manifest(cargo)
    if manifest is None:
        return [unread_manifest]
    failures: list[str] = []
    targets, autotests = test_targets(root, manifest)
    reached: set[Path] = set()
    table_holds = False
    cache: dict[tuple[Path, Path], list[tuple[Path, Path]]] = {}
    for t in targets:
        held = module_tree(t.root, cache, failures, reported) & tagged
        if not held:
            continue
        reached |= held
        if t.table is None:
            continue
        table_holds = True
        features = t.table.get("required-features")
        if features:
            failures.append(
                f"{cargo}: [[test]] `{t.name}` holds THEOREM_MAP witnesses and has required-features {features}"
            )
        for key in ("test", "harness"):
            if t.table.get(key) is False:
                failures.append(f"{cargo}: [[test]] `{t.name}` holds THEOREM_MAP witnesses and has {key} = false")
    if tagged and not autotests and not table_holds:
        failures.append(f"{cargo}: autotests = false and no [[test]] table holds the THEOREM_MAP witnesses")
    for path in sorted(tagged - reached):
        failures.append(f"{path}: holds a THEOREM_MAP tag and no mod declaration from a test target root reaches it")
    return failures


def check(root: Path) -> list[str]:
    return report(root)[0]


def report(root: Path) -> tuple[list[str], int, int]:
    """The failures of the repo at `root`, the number of `theorem`/`lemma` declarations scanned in its library
    and the number of rows of its THEOREM_MAP.md table."""
    failures: list[str] = []
    map_path = root / "THEOREM_MAP.md"
    if not map_path.is_file():
        return [f"{map_path}: missing"], 0, 0
    rows, row_failures = map_rows(map_path)
    failures.extend(row_failures)
    members, member_failures = workspace_members(root)
    failures.extend(member_failures)
    tags: dict[str, list[tuple[Path, str]]] = {}
    reported: set[Path] = set()
    for member in members:
        member_tags, tagged, test_failures = tagged_tests(member.joinpath(*WITNESS_DIR), reported)
        for lean_id, found in member_tags.items():
            tags.setdefault(lean_id, []).extend(found)
        failures.extend(test_failures)
        failures.extend(witness_target_failures(member, tagged, reported))
        failures.extend(lints_failures(member))
    failures.extend(stray_tag_failures(root, members, reported))

    lean_dir = root / "lean"
    decls: list[Decl] = []
    if not lean_dir.is_dir():
        failures.append(f"{lean_dir}: not a directory")
    elif not library_files(lean_dir):
        failures.append(f"{lean_dir}: no library file (`Tendrel.lean` or a `.lean` file under `Tendrel/`)")
    else:
        try:
            decls = library_decls(lean_dir)
        except Unterminated as e:
            failures.append(str(e))
    for d in decls:
        if d.opted_out:
            continue
        if d.qualified not in rows:
            failures.append(
                f"{d.path}:{d.line}: `{d.qualified}` has no THEOREM_MAP row and no `-- WITNESS: none (...)` opt-out"
            )

    for lean_id, (test_ref, row_line) in rows.items():
        if lean_id.startswith("mathlib:"):
            continue
        m = TEST_REF_RE.match(test_ref)
        if not m:
            failures.append(f"THEOREM_MAP.md:{row_line}: test column `{test_ref}` is not `{TEST_REF_FORM}`")
            continue
        member = root / "crates" / m.group("dir")
        if member not in members:
            failures.append(f"THEOREM_MAP.md:{row_line}: `crates/{m.group('dir')}` is not a workspace member")
            continue
        test_path = member.joinpath(*WITNESS_DIR) / m.group("file")
        if not test_path.is_file():
            failures.append(f"THEOREM_MAP.md:{row_line}: `{test_path}` does not exist")
            continue
        found = [(p, fn) for (p, fn) in tags.get(lean_id, []) if p == test_path]
        if len(found) != 1:
            failures.append(
                f"THEOREM_MAP.md:{row_line}: `{test_path}` carries {len(found)} `/// THEOREM_MAP: {lean_id}` tags; expected exactly 1"
            )
            continue
        if found[0][1] != m.group("fn"):
            failures.append(
                f"THEOREM_MAP.md:{row_line}: tag `{lean_id}` sits above fn `{found[0][1]}`, row names `{m.group('fn')}`"
            )
    return failures, len(decls), len(rows)


def main(argv: list[str]) -> int:
    root = Path(argv[1]).resolve() if len(argv) > 1 else Path(__file__).resolve().parent.parent
    failures, theorems, rows = report(root)
    for f in failures:
        print(f)
    if failures:
        print(f"check_theorem_map: {len(failures)} failure(s)")
        return 1
    print(f"check_theorem_map: ok ({theorems} theorem(s), {rows} row(s))")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
