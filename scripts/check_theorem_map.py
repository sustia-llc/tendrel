#!/usr/bin/env python3
"""Check THEOREM_MAP.md coverage between the `<L>` library and the witness folders of the workspace members.

`<L>` is the library name that `lakefile_names.library_names` reads from
lean/lakefile.lean; its failure line is a failure, and then no library file
is read. That line is left out when an earlier failure line starts with the
path of its subject and `: `; its subject is lean/ when the line starts with
the path of lean/ and `: `, and lean/lakefile.lean otherwise. The root
Cargo.toml gives the mode. With a `[workspace]` table the
mode is workspace mode. With a `[package]` table and no `[workspace]` table
the mode is root mode: the one member is the repo root, the witness folder is
tests/formalization_lean/, the test column of every non-`mathlib:` row is
`tests/formalization_lean/<file>.rs::<fn>`, the `[lints]` rule does not run,
and the other rules run with the repo root as the member. With neither table
the run fails with one line and has no member. The file lean-bridge.toml of
the repo root is optional. Its keys are `witness_forbidden_text` and
`stack_libraries`, each a list of strings that are not empty, and
`model_root`, a string of one or more segments joined by `/`. A segment is a
letter of `A-Za-z`, a digit or `_`, followed by zero or more of those, `-` and
`.`, and the first segment is not `lean` and not `scripts`. This script reads
the form of `stack_libraries` and of `model_root`, and it does not use the
strings of the list or the string of `model_root`. A file that
cannot be read, is not UTF-8 or valid TOML, holds another key, or holds
another value under one of the three keys is one failure, and then each list
is empty. The rest of this text gives workspace mode.

The library is lean/<L>.lean plus every file under lean/<L>/, among the
`.lean` files that the walk of `check_lean_source.lean_sources` finds under
lean/. That walk does not enter a folder named `.lake` and does not follow a
symlink to a folder; each folder that it cannot list, each symlink to a
folder outside `.lake` and each path that it lists, whose name is not `.lake`
and which cannot be examined, a symlink whose target cannot be examined
included, is a failure. A lean/ that is a symlink to a folder is
one failure, and no file under it is read. The lines of THEOREM_MAP.md and of
a `.rs` file are the texts between its `"\\n"` characters. A `theorem` or
`lemma` word that starts a command with no Lean name after it, or with a
keyword of `KEYWORDS` as that name, is one failure. The keyword scan reads a
library file to the bracket that stays open: no declaration after that bracket
is read, and the file is one failure with the line of that bracket.
A library file that cannot be read or is
not UTF-8 is one failure, and so is a THEOREM_MAP.md that cannot be read or is
not UTF-8; with such a THEOREM_MAP.md the table has no row, and no failure is
printed for a theorem with no row or for a tag with no row. The `theorem` and
`lemma` declarations of a file are those of `lean_decls`. The
members are the entries of the `members` list in the `[workspace]` table of
the root Cargo.toml: an entry `crates/<dir>` is that folder, and the entry
`crates/*` is each folder directly under crates/. A `<dir>` is a name of
word characters and `-`. The witness
folder of a member is its tests/formalization_lean/. Exit 0,
printing `check_theorem_map: ok (<n> theorem(s), <n> row(s), <n> forbidden text(s))`
with the number of its theorems, of the table rows and of the strings of
`witness_forbidden_text`, which is 0 with no lean-bridge.toml, with no such
key and with an empty list, when lean/ is a
directory and the library has a file, no library file ends inside a block
comment, a string literal, a `{…}` hole, a raw string literal or a bracket of
its blanked code that stays open, and every
`theorem`/`lemma` in the library has a THEOREM_MAP row whose Rust test exists,
or an opt-out `-- WITNESS: none (<reason>)` separated from the declaration
only by blank lines, comments, docstrings and attributes; and when the test
column of every non-`mathlib:` row is
`crates/<dir>/tests/formalization_lean/<file>.rs::<fn>` with `crates/<dir>` a
member, and names a test file that holds exactly one
`/// THEOREM_MAP: <id>` tag on a fn of the named name, and when the id of
every placed tag under a witness folder has a row, and no placed tag of an id
whose row has a test column of that form is in a file that the row does not
name, and when every tag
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
start of a word (which covers `cfg_attr`) or a string of
`witness_forbidden_text`; and when THEOREM_MAP.md has a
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
which they do not follow. A witness folder that is itself a symlink is one
failure: with the text of such a symlink when its target is a folder, and with
a text of its own when its target is a file and when its target does not exist
or cannot be examined (`symlink_reason`). Neither the read of
that witness folder nor the module tree of a test target of its member reads a
file behind it, and it holds no tag, so a row that names a file behind it is a
failure: with the number 0 of tags when the file exists, and as a file that
does not exist or cannot be read otherwise. The tests/ folder of a member that
is a symlink whose target does not exist or cannot be examined is one failure,
with the text of such a witness folder and the path of tests/, and its witness
folder is not examined. A path that cannot be examined is one failure
`<path>: cannot be read (<class>)`, with the class of the error: THEOREM_MAP.md,
and then no other file is read; lean/, and then no library file is read;
lean-bridge.toml, and then each list is empty; a
Cargo.toml; crates/ and a path directly under it, under the entry `crates/*`;
a witness folder; the tests/ folder of a member; and a path that one of the
two searches lists: a folder, which the search does not enter, a file, which
it does not read, and a symlink, also when it is the target of the symlink
that cannot be examined. The search from the repo root does not examine in
this way a path whose name starts with `.`, the root target/ or a witness
folder; it reads a file or symlink whose name starts with `.` and ends in
`.rs` as each other `.rs` file, and one that cannot be read is the failure of
a `.rs` file below. In the two searches, such a file or symlink is no failure
when it resolves to the path of an earlier failure of such a file or symlink,
of a `.rs` file that is not read, of a path of a module tree or of a tests/
folder. The walk of lean/ has no such rule: when the library names are read,
each path that it lists and cannot examine, as above, is a failure, a path
that the search from the repo root left out by that rule included, and a path
that an earlier failure names is printed one time. No file under a
witness folder or a tests/ folder that cannot be examined is in a module
tree, and none is read. A row whose test file cannot be examined is the failure
``THEOREM_MAP.md:<line>: `<path>` cannot be read (<class>)``. A path is not
there, and is no such failure, when it does not exist, goes through a file
as through a folder, or holds a NUL character; a symlink that a search lists
and whose target does not exist is no such failure; a symlink in a loop
cannot be examined. A `.rs`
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
folders, each unread file, folder and symlink) on its own line. Exit 2,
printing the usage line on stderr, when the argument count is not 0 or 1.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: check_theorem_map.py [REPO_ROOT]
"""

from __future__ import annotations

import bisect
import itertools
import os
import re
import stat
import sys
import tomllib
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names  # noqa: E402
from check_lean_source import (  # noqa: E402
    COMPONENT,
    NAME,
    Unterminated,
    command_scan,
    command_word_re,
    lean_sources,
    open_bracket,
    read_source,
    strip_code,
)

USAGE = "Usage: check_theorem_map.py [REPO_ROOT]"
MODIFIERS = r"(?:(?:private|protected|public|scoped|meta|noncomputable|unsafe|partial|nonrec)\s+)*"
PREFIX = (
    r"(?:(?:open|set_option|omit|include|variable|attribute|universe)\b[^\n]*?\bin\s+)*"
    r"(?:@\[[^\]]*\]\s*)*"
)
DECL_WORDS = ("theorem", "lemma")
COMMAND_RE = command_word_re("theorem|lemma|namespace|section|end|mutual")
COMPONENT_RE = re.compile(COMPONENT)
NAME_AFTER_RE = re.compile(rf"\s+({NAME})")
SCOPE_NAME_RE = re.compile(rf"[ \t\r]+({NAME})")
KEYWORDS = frozenset(
    "theorem lemma def abbrev instance example axiom opaque structure class inductive namespace section end "
    "mutual open export variable universe private protected public noncomputable unsafe partial nonrec meta "
    "scoped local attribute set_option omit include in deriving macro macro_rules syntax notation infix infixl "
    "infixr prefix postfix elab elab_rules declare_syntax_cat initialize builtin_initialize import module".split()
)
HEAD_RE = re.compile(rf"\s*{PREFIX}{MODIFIERS}")
ATTR_START_RE = re.compile(r"^\s*@\[")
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
ROOT_TEST_REF_FORM = "tests/formalization_lean/<file>.rs::<fn>"
ROOT_TEST_REF_RE = re.compile(r"^tests/formalization_lean/(?P<file>[\w/]+\.rs)::(?P<fn>\w+)$")
MEMBER_RE = re.compile(r"^crates/(?P<dir>[\w-]+|\*)$")
DIR_RE = re.compile(r"[\w-]+")
WITNESS_DIR = ("tests", "formalization_lean")
SYMLINKED = "is a symlink to a folder, which the tag search does not follow"
LINK_TO_FILE = "is a symlink to a file, and a witness folder is a folder"
LINK_UNREAD = "is a symlink whose target cannot be read ({})"
TAG_RE = re.compile(r"^\s*///\s*THEOREM_MAP:\s*(\S+)\s*$")
TEST_FN_RE = re.compile(
    r"^\s*(?:pub(?:\s*\([^)]*\)\s*|\s+))?(?:const\s+)?(?:async\s+)?(?:extern(?:\s+\"[^\"]*\")?\s+)?"
    r"fn\s+(\w+)\s*[<(]"
)
TEST_ATTR_RE = re.compile(r"^\s*#\[(?:test|(?:\w+::)+test(?:\(.*\))?)\]\s*(?://.*)?$")
BETWEEN_RE = re.compile(r"^\s*(?:#\[.*\]\s*(?://.*)?|//.*)?$")
NOT_RUN_RE = re.compile(r"#\[\s*(?:ignore|should_panic)\b")
FORBIDDEN = r"\bcfg"
FACTS_FILE = "lean-bridge.toml"
FACTS_KEY = "witness_forbidden_text"
STACK_KEY = "stack_libraries"
FACTS_KEYS = (FACTS_KEY, STACK_KEY)
MODEL_KEY = "model_root"
MODEL_SEGMENT_RE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*")
MODEL_BARRED = ("lean", "scripts")
MODEL_FORM = (
    "one or more segments joined by `/`, each a letter of `A-Za-z`, a digit or `_` and then zero or more of "
    "those, `-` and `.`, the first other than `lean` and `scripts`"
)


@dataclass(frozen=True)
class Decl:
    qualified: str
    path: Path
    line: int
    opted_out: bool


def library_files(lean_dir: Path, name: str) -> tuple[list[Path], list[tuple[Path, str]]]:
    """Among the files of `lean_sources(lean_dir)`: `lean_dir/<name>.lean`, then each file under
    `lean_dir/<name>/`, sorted. And the failures of that walk, as (path, reason) pairs."""
    found, unwalked = lean_sources(lean_dir)
    root = lean_dir / f"{name}.lean"
    lib = lean_dir / name
    return [p for p in found if p == root] + [p for p in found if lib in p.parents], unwalked


def library_decls(
    lean_dir: Path, name: str, opt_out: re.Pattern[str] = OPT_OUT_RE
) -> tuple[list[Decl], list[str]]:
    """The declarations and the failures of `lean_decls` over the files of `library_files(lean_dir, name)`
    with the opt-out pattern `opt_out`, after one failure line `<path>: <reason>` for each failure of that
    walk."""
    files, unwalked = library_files(lean_dir, name)
    decls, failures = lean_decls(files, opt_out)
    return decls, [*(f"{path}: {reason}" for path, reason in unwalked), *failures]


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


def components(name: str) -> list[str]:
    """The components of the Lean name `name`, in order, each without its `«` and `»`."""
    return [part.removeprefix("«").removesuffix("»") for part in COMPONENT_RE.findall(name)]


def pop_scopes(stack: list[tuple[str, str]], name: list[str] | None) -> bool:
    """Pops the scopes that `end` (`name` is `None`) or `end <name>` (`name` holds the components of the name)
    closes from `stack`, which holds one scope
    per component of a dotted `namespace` or `section` name, and returns whether it popped one. `end` pops the
    top scope. `end <name>` pops, from the top, one named scope per component of `name`, last component first,
    while the name of the top scope is that component, and stops at the first that is not."""
    if not stack:
        return False
    if name is None:
        stack.pop()
        return True
    parts = list(name)
    popped = False
    while parts and stack and stack[-1][1] and stack[-1][1] == parts[-1]:
        parts.pop()
        stack.pop()
        popped = True
    return popped


def lean_decls(paths: list[Path], opt_out: re.Pattern[str] = OPT_OUT_RE) -> tuple[list[Decl], list[str]]:
    """The `theorem`/`lemma` declarations of the Lean files `paths`, and one failure line per file that
    `read_source` does not read or that ends inside a block comment, a string literal, a `{…}` hole or a raw
    string literal; such a file gives no declaration, and no line for a bracket. The lines of a file are the
    texts between its `"\\n"`
    characters, read with comments and string literals blanked (`strip_code`).

    The scan reads, in order, the words `theorem`, `lemma`, `namespace`, `section`, `end` and `mutual` that
    start a command (`check_lean_source.command_words`): a word that stands with no word character, `.`, `'`,
    backtick or `«` directly before it and no word character, `'` or `»` directly after it, outside each
    `«…»`, with no bracket `(`, `[`, `{` or `⟨` open before it in the file, and not directly after a word of
    `check_lean_source.NAME_BEFORE`. A word inside a name that an earlier word of the scan takes is not read.
    The scan reads a file to the bracket that stays open (`check_lean_source.command_scan`): no word after
    that bracket is read, the declarations before it are given, and the file is one failure line
    `<path>:<line>: ends inside …` of `check_lean_source.open_bracket`, with the line of that bracket.

    A word of `KEYWORDS`, which holds `theorem` and `lemma`, is not the name of a declaration, of a
    `namespace`, of a `section` or of an `end`.

    `theorem` or `lemma` is a declaration when white space, on one line or more, and then a Lean name
    (`check_lean_source.NAME`) that is not a word of `KEYWORDS` follow it; its line is the line of the word,
    and its name is qualified by the open `namespace` scopes. With no such name it is one failure line
    `<path>:<line>: …`, and the text after the word is scanned. `namespace` takes
    the Lean name that follows it on its line when it is not a word of `KEYWORDS`, and opens one `namespace`
    scope per component. `section` and
    `end` take the Lean name that follows on the line when it is not a word of `KEYWORDS`; `section`
    opens one `section` scope per component, or one scope with no name; `end` closes scopes as `pop_scopes`
    does. `mutual` opens one scope. The text after such a word and its name, on the same line, is scanned.

    A declaration is opted out when it is the first on its line, the text before the word on that line is
    only white space, `open`/`set_option`/`omit`/`include`/`variable`/`attribute`/`universe` … `in`
    prefixes, `@[…]` attributes and modifiers, and a line that `opt_out` matches stands above it with
    only blank lines, comments and lines of `attribute_lines` between. With no `opt_out` argument that line
    is `-- WITNESS: none (<reason>)`."""
    decls: list[Decl] = []
    failures: list[str] = []
    for path in paths:
        # (kind, name); kind is "namespace", "section" or "mutual"; one entry per component of a dotted name
        stack: list[tuple[str, str]] = []
        source, unread = read_source(path)
        if source is None:
            failures.append(f"{path}: {unread}")
            continue
        try:
            code = strip_code(source)
        except Unterminated as e:
            failures.append(str(Unterminated(e.line, e.what, path)))
            continue
        raw = source.split("\n")
        lines = code.split("\n")
        starts = [0, *itertools.accumulate(len(line) + 1 for line in lines)]
        attrs = attribute_lines(lines)
        declared: set[int] = set()  # the indices of the lines that hold a declaration
        taken = 0  # the end of the last name that a word of the scan took
        for start, end in command_scan(code, COMMAND_RE)[0]:
            if start < taken:
                continue
            word = code[start:end]
            i = bisect.bisect_right(starts, start) - 1
            if word not in DECL_WORDS:
                scope = None if word == "mutual" else SCOPE_NAME_RE.match(code, end)
                if scope is not None and scope.group(1) in KEYWORDS:
                    scope = None
                parts = None if scope is None else components(scope.group(1))
                taken = end if scope is None else scope.end()
                if word == "namespace":
                    stack.extend(("namespace", part) for part in parts or [])
                elif word == "section":
                    stack.extend(("section", part) for part in parts or [""])
                elif word == "mutual":
                    stack.append(("mutual", ""))
                else:
                    pop_scopes(stack, parts)
                continue
            named = NAME_AFTER_RE.match(code, end)
            if named is None or named.group(1) in KEYWORDS:
                failures.append(f"{path}:{i + 1}: `{word}` starts a command and no Lean name follows it")
                continue
            taken = named.end()
            at_head = i not in declared
            declared.add(i)
            name = named.group(1)
            namespaces = [scope for (kind, scope) in stack if kind == "namespace"]
            if name.startswith("_root_."):
                qualified = name.removeprefix("_root_.")
            else:
                qualified = ".".join([*namespaces, name]) if namespaces else name
            qualified = qualified.replace("«", "").replace("»", "")
            opted = False
            j = i - 1 if at_head and HEAD_RE.fullmatch(lines[i], 0, start - starts[i]) else -1
            while j >= 0 and (not lines[j].strip() or j in attrs):
                if opt_out.match(raw[j]):
                    opted = True
                    break
                j -= 1
            decls.append(Decl(qualified, path, i + 1, opted))
        unclosed = open_bracket(code)
        if unclosed is not None:
            failures.append(str(Unterminated(*unclosed, path)))
    return decls, failures


def map_rows(map_path: Path) -> tuple[dict[str, tuple[str, int]] | None, list[str]]:
    """The rows of the table that starts at the first `| Lean id` line and ends before the first later line not
    starting with `|`, as Lean id → (test column, line), and the failures: each duplicate id, each line of the
    table after the header that is neither a separator nor a row of three cells, and a missing `| Lean id`
    header. Lines after the table are not read. The lines are the texts between the `"\\n"` characters of the
    file, numbered from 1. For a file that `read_source` does not read: `None` and one failure that names
    `map_path`."""
    text, unread = read_source(map_path)
    if text is None:
        return None, [f"{map_path}: {unread}"]
    rows: dict[str, tuple[str, int]] = {}
    failures: list[str] = []
    in_table = False
    for i, line in enumerate(text.split("\n")):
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


def line_starts(text: str) -> list[int]:
    """The index in `text` of the first character of each line of `text.split("\\n")` after the first."""
    return list(itertools.accumulate(len(line) + 1 for line in text.split("\n")[:-1]))


def inert_lines(text: str) -> set[int]:
    """The 0-based indices, in `text.split("\\n")`, of the lines of the Rust source `text` that start inside a
    (nested) `/* … */` block comment or a string literal."""
    starts = line_starts(text)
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
    `text.split("\\n")`, the indices of the attributes that hold a character of the line or of the `"\\n"`
    after it; and, per line, whether every such character is inside such an attribute or is whitespace
    outside a string literal."""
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
    bounds = [0, *line_starts(text), n]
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
        if resolved(path) in reported:
            return None, None
        reported.add(resolved(path))
    return None, failure


def read_manifest(cargo: Path) -> tuple[dict[str, object] | None, str | None]:
    """The parsed TOML of the file `cargo` and no failure; or `None` and one failure that names `cargo`, when it
    cannot be examined (`examine`, `cannot be read (<class>)`), is not a file (`missing`), cannot be read, is
    not UTF-8 or is not valid TOML."""
    is_file, error = examine(cargo)
    if error is not None:
        return None, f"{cargo}: cannot be read ({error})"
    if not is_file:
        return None, f"{cargo}: missing"
    return read_toml(cargo)


def read_toml(path: Path) -> tuple[dict[str, object] | None, str | None]:
    """The parsed TOML of the file `path` and no failure; or `None` and one failure that names `path`, when it
    cannot be read, is not UTF-8 or is not valid TOML."""
    try:
        return tomllib.loads(path.read_text(encoding="utf-8")), None
    except tomllib.TOMLDecodeError as error:
        return None, f"{path}: not valid TOML: {error}"
    except UnicodeDecodeError:
        return None, f"{path}: is not UTF-8"
    except OSError as error:
        return None, f"{path}: cannot be read ({type(error).__name__})"


def is_model_root(value: object) -> bool:
    """Whether `value` is a string of the form `MODEL_FORM`: one or more segments joined by `/`, where a segment
    is a letter of `A-Z` or `a-z`, a digit of `0-9` or `_`, followed by zero or more of those, `-` and `.`,
    and the first segment is not `lean` and not `scripts`."""
    if not isinstance(value, str):
        return False
    parts = value.split("/")
    return all(MODEL_SEGMENT_RE.fullmatch(part) for part in parts) and parts[0] not in MODEL_BARRED


def read_facts(root: Path, lists: bool = True) -> tuple[dict[str, list[str]], str | None, str | None]:
    """The list of each key of `FACTS_KEYS` in `root / "lean-bridge.toml"`, as key → strings, the string of its
    key `MODEL_KEY`, and no failure; or an empty list for each key, `None` and one failure that names the file.
    A key of `FACTS_KEYS` that the file does not hold has an empty list, and the string is `None` for a file
    that does not hold `MODEL_KEY`. Each key has an empty list and the string is `None`, with no failure, when
    no file, folder or symlink has that path. The failures: a path that cannot be examined
    (`lakefile_names.examined` without `follow`), as `<path>: cannot be read (<class>)`; the failure of
    `read_toml`; a key outside `FACTS_KEYS` and `MODEL_KEY`; in one line that names each such key, a value
    of a key of `FACTS_KEYS` that is not a list of strings that are not empty, and a value of `MODEL_KEY`
    for which `is_model_root` does not hold. Without `lists`, the value of a key of `FACTS_KEYS` is not
    read: each key has an empty list, and a value of another form is no failure."""
    empty: dict[str, list[str]] = {key: [] for key in FACTS_KEYS}
    path = root / FACTS_FILE
    mode, error = lakefile_names.examined(path, follow=False)
    if error is not None:
        return empty, None, f"{path}: cannot be read ({type(error).__name__})"
    if mode is None:
        return empty, None, None
    facts, unread = read_toml(path)
    if facts is None:
        return empty, None, unread
    keys = [f"`{key}`" for key in (*FACTS_KEYS, MODEL_KEY)]
    unknown = sorted(key for key in facts if key not in (*FACTS_KEYS, MODEL_KEY))
    if unknown:
        named = ", ".join(f"`{key}`" for key in unknown)
        return empty, None, f"{path}: unknown key {named}; the keys are {', '.join(keys[:-1])} and {keys[-1]}"
    found = {key: facts.get(key, []) for key in FACTS_KEYS} if lists else empty
    unfit = [
        f"`{key}` is not a list of strings that are not empty"
        for key, texts in found.items()
        if not isinstance(texts, list) or not all(isinstance(text, str) and text for text in texts)
    ]
    model = facts.get(MODEL_KEY)
    if MODEL_KEY in facts and not is_model_root(model):
        unfit.append(f"`{MODEL_KEY}` is not {MODEL_FORM}")
    if unfit:
        return empty, None, f"{path}: " + "; ".join(unfit)
    return found, model if isinstance(model, str) else None, None


def repo_facts(root: Path) -> tuple[dict[str, list[str]], str | None]:
    """The list of each key of `FACTS_KEYS` in `root / "lean-bridge.toml"`, as key → strings, and the failure
    of that file, as `read_facts` gives them."""
    lists, _, failure = read_facts(root)
    return lists, failure


def model_root(root: Path) -> tuple[str | None, str | None]:
    """The string of the key `model_root` in `root / "lean-bridge.toml"`, or `None`, and the failure of that
    file, as `read_facts` gives them."""
    _, model, failure = read_facts(root)
    return model, failure


def model_root_alone(root: Path) -> tuple[str | None, str | None]:
    """The string of the key `model_root` in `root / "lean-bridge.toml"`, or `None`, and the failure of that
    file, as `read_facts` gives them without `lists`: a value of another form under a key of `FACTS_KEYS` is
    no failure."""
    _, model, failure = read_facts(root, lists=False)
    return model, failure


def forbidden_texts(root: Path) -> tuple[list[str], str | None]:
    """The strings of the `witness_forbidden_text` list of `repo_facts(root)`, and its failure."""
    facts, failure = repo_facts(root)
    return facts[FACTS_KEY], failure


def rust_files(
    top: Path, skipped: Callable[[Path], bool], reported: set[Path] | None = None
) -> tuple[list[Path], list[str]]:
    """The `.rs` files under the folder `top`, and the failures, over the folders that the walk enters. The walk
    does not enter a folder for which `skipped` holds, and it reports nothing for it. It does not follow a
    symlink to a folder. The failures: one for each folder that it cannot list, one for each symlink to a
    folder that is not skipped, and one, `<path>: cannot be read (<class>)`, for each folder that is not
    skipped and cannot be examined (`lakefile_names.link_there`), which the walk does not enter. Each other
    name that the walk lists, for which `skipped` does not hold, is one failure of that form, and no file of
    the result, when it cannot be examined (`lakefile_names.link_there`) and when it is a symlink whose
    target cannot be examined (`lakefile_names.folder_there`), a symlink in a loop included. With
    `reported`, the resolved path of such a name is added to it, and a name whose resolved path is already
    in it gives no failure. A symlink whose target does not exist has no failure of the walk."""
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
            linked, error = lakefile_names.link_there(here / d)
            if error is not None:
                failures.append(f"{here / d}: cannot be read ({error})")
            elif linked:
                failures.append(f"{here / d}: {SYMLINKED}")
            else:
                entered.append(d)
        dirs[:] = entered
        for name in sorted(files):
            path = here / name
            if not skipped(path):
                linked, error = lakefile_names.link_there(path)
                if linked:
                    error = lakefile_names.folder_there(path)[1]
                if error is not None:
                    if reported is None or resolved(path) not in reported:
                        failures.append(f"{path}: cannot be read ({error})")
                    if reported is not None:
                        reported.add(resolved(path))
                    continue
            if name.endswith(".rs"):
                found.append(path)
    return found, failures


def symlink_reason(path: Path) -> str | None:
    """The failure text of the witness folder path `path` when it is a symlink or cannot be examined, else
    `None`: `cannot be read (<class>)` for a path that cannot be examined (`lakefile_names.link_there`);
    `SYMLINKED` for a
    symlink to a folder; `LINK_UNREAD` with the class of the `OSError` for a symlink whose target cannot be
    examined, a target that does not exist included; `LINK_TO_FILE` for a symlink to anything else."""
    linked, error = lakefile_names.link_there(path)
    if error is not None:
        return f"cannot be read ({error})"
    if not linked:
        return None
    try:
        mode = path.stat().st_mode
    except OSError as error:
        return LINK_UNREAD.format(type(error).__name__)
    return SYMLINKED if stat.S_ISDIR(mode) else LINK_TO_FILE


def resolved(path: Path) -> Path:
    """The absolute path of `path` with its symbolic links resolved, as far as they can be examined. It raises
    no error for a link that is dangling, that is part of a loop or whose target cannot be examined. A `path`
    for which `os.path.realpath` raises `ValueError`, as it does for a NUL character, is given as it is."""
    try:
        return Path(os.path.realpath(path))
    except ValueError:
        return Path(path)


def examine(path: Path) -> tuple[bool, str | None]:
    """Whether `path`, its symbolic links followed, is a file, and the class of the `OSError` when it cannot be
    examined, else `None` (`lakefile_names.file_there`). A path that does not exist or that goes through a
    file as through a folder is no file and has no class."""
    return lakefile_names.file_there(path)


def tagged_tests(
    tests_root: Path, reported: set[Path] | None = None, forbidden: Sequence[str] = ()
) -> tuple[dict[str, list[tuple[Path, str, int]]], set[Path], list[str]]:
    """The placed tags (id → (file, fn, line of the tag)), the resolved files holding a tag, and the tag-placement,
    forbidden-text, unread-file (`read_rust` with `reported`) and walk (`rust_files` with `reported`)
    failures, over the `.rs` files under `tests_root`. A forbidden-text failure names a line
    and each text matched in it, one time each, in the order of the first match: a search from left to right
    for matches that do not overlap, of each string of `forbidden` in order and then of `cfg` at the start of
    a word. The lines of a file are the texts between its `"\\n"` characters. A tag is
    a tag line that does not start
    inside a block comment or a string literal (`inert_lines`); the lines of a placement do not start inside
    one either. A tag whose test carries `#[ignore…]` or `#[should_panic…]` is a failure: among the attributes
    (`line_attributes`) that hold a character of a line between `#[test]` and the `fn`, or of a line in the run
    directly above the tag of lines that hold only whitespace, comments and attributes, up to the nearest tag.
    A `tests_root` that is itself a symlink, or that cannot be examined, gives no tag, no file and the one
    failure `<tests_root>: <reason>` with the reason of `symlink_reason`, or `cannot be read (<class>)` of
    `lakefile_names.folder_there`, and no file is read. When the folder that holds `tests_root` is a symlink
    whose target does not exist or cannot be examined, or cannot itself be examined (`symlink_reason` gives
    it a reason other than `SYMLINKED` and `LINK_TO_FILE`), the one failure is `<that folder>: <reason>`,
    `tests_root` is not examined, and with `reported` the resolved path of that folder is added to it. A
    `tests_root` that is neither a symlink nor a folder gives nothing."""
    tags: dict[str, list[tuple[Path, str, int]]] = {}
    tagged: set[Path] = set()
    failures: list[str] = []
    above = symlink_reason(tests_root.parent)
    if above not in (None, SYMLINKED, LINK_TO_FILE):
        if reported is not None:
            reported.add(resolved(tests_root.parent))
        return tags, tagged, [f"{tests_root.parent}: {above}"]
    linked = symlink_reason(tests_root)
    if linked is not None:
        return tags, tagged, [f"{tests_root}: {linked}"]
    is_folder, error = lakefile_names.folder_there(tests_root)
    if error is not None:
        return tags, tagged, [f"{tests_root}: cannot be read ({error})"]
    if not is_folder:
        return tags, tagged, failures
    found, walk_failures = rust_files(tests_root, lambda _: False, reported)
    failures.extend(walk_failures)
    forbidden_re = re.compile("|".join([*(re.escape(text) for text in forbidden), FORBIDDEN]))
    for path in sorted(found):
        text, unread = read_rust(path, reported)
        if text is None:
            failures.extend([unread] if unread else [])
            continue
        lines = text.split("\n")
        inert = inert_lines(text)
        attrs, held, skippable = line_attributes(text)
        for i, line in enumerate(lines):
            matched = list(dict.fromkeys(forbidden_re.findall(line)))
            if matched:
                failures.append(f"{path}:{i + 1}: contains the text {', '.join(f'`{t}`' for t in matched)}")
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
                tags.setdefault(m.group(1), []).append((path, fm.group(1), i + 1))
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
    entry, a path that cannot be examined under that entry (`<path>: cannot be read (<class>)` for
    `root / "crates"`, for a path directly under it, and for the Cargo.toml of a folder of another name; such
    a path gives no member), and a `members` list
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
        else:
            crates = root / "crates"
            is_folder, error = lakefile_names.folder_there(crates)
            if error is not None:
                failures.append(f"{crates}: cannot be read ({error})")
                continue
            if not is_folder:
                failures.append(f"{cargo}: `members` entry 'crates/*': `{crates}` is not a folder")
                continue
            try:
                listed = sorted(crates.iterdir())
            except OSError as error:
                failures.append(f"{crates}: cannot be read ({type(error).__name__})")
                continue
            for d in listed:
                is_folder, error = lakefile_names.folder_there(d)
                if error is not None:
                    failures.append(f"{d}: cannot be read ({error})")
                    continue
                if not is_folder:
                    continue
                if DIR_RE.fullmatch(d.name):
                    members.append(d)
                    continue
                has_manifest, error = examine(d / "Cargo.toml")
                if error is not None:
                    failures.append(f"{d / 'Cargo.toml'}: cannot be read ({error})")
                elif has_manifest:
                    failures.append(
                        f"{d}: the folder name is not word characters and `-`, under the `members` entry 'crates/*'"
                    )
                else:
                    members.append(d)
    if not members and len(failures) == before:
        failures.append(f"{cargo}: `members` gives no member folder")
    return list(dict.fromkeys(members)), failures


def cargo_layout(root: Path) -> tuple[bool, list[Path], list[str]]:
    """Whether the repo at `root` is in root mode, its member folders and the failures, from
    `root / "Cargo.toml"`. With a `[workspace]` table: not root mode, and the members and the failures of
    `workspace_members`. With a `[package]` table and no `[workspace]` table: root mode, the one member `root`
    and no failure. With neither table: not root mode, no member and one failure. For a file that
    `read_manifest` does not read: not root mode, no member and its failure. A table is a key whose value is
    a TOML table."""
    cargo = root / "Cargo.toml"
    manifest, unread = read_manifest(cargo)
    if manifest is None:
        return False, [], [unread]
    if isinstance(manifest.get("workspace"), dict):
        return False, *workspace_members(root)
    if isinstance(manifest.get("package"), dict):
        return True, [root], []
    return False, [], [f"{cargo}: no `[package]` table (root mode) and no `[workspace]` table (workspace mode)"]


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
    return any(TAG_RE.match(line) and i not in inert for i, line in enumerate(text.split("\n")))


def stray_tag_failures(
    root: Path, members: list[Path], reported: set[Path] | None = None, owner: str = "a workspace member"
) -> list[str]:
    """One failure for each `.rs` file that holds a tag (`holds_tag`) and is under `root` and outside the
    `tests/formalization_lean/` folder of each folder of `members`; the failure ends with `owner`. The search reads each `.rs` file under
    `root` that is neither under `root / "target"` nor under a folder whose name starts with `.`, a second
    copy of the repo in a folder of another name included, and it does not read `.gitignore`. Also one
    failure for each such `.rs` file that `read_rust` with `reported` does not read, and each failure of the
    walk (`rust_files` with `reported`): for each folder that the search cannot list, for each symlink to a
    folder that it meets outside the folders it does not enter, which it does not follow, and for each path
    that it lists and cannot examine. The walk reports nothing for a path that is such a
    `tests/formalization_lean/` folder, that has a name that starts with `.`, or that is `root / "target"`."""
    witness = {member.joinpath(*WITNESS_DIR) for member in members}
    found, failures = rust_files(
        root,
        lambda d: d in witness or d.name.startswith(".") or (d.parent == root and d.name == "target"),
        reported,
    )
    for path in found:
        text, unread = read_rust(path, reported)
        if text is None:
            failures.extend([unread] if unread else [])
        elif holds_tag(text):
            failures.append(f"{path}: holds a THEOREM_MAP tag outside the tests/formalization_lean/ folder of {owner}")
    return failures


def target_root(root: Path, table: dict[str, object]) -> Path | None:
    """The root file of a `[[test]]` table of the package folder `root`: `path`, else `tests/<name>.rs` when it
    is a file or cannot be examined (`examine`), else `tests/<name>/main.rs`."""
    path = table.get("path")
    if isinstance(path, str):
        return resolved(root / path)
    name = table.get("name")
    if not isinstance(name, str):
        return None
    flat = root / "tests" / f"{name}.rs"
    return resolved(flat if any(examine(flat)) else root / "tests" / name / "main.rs")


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
    table name. A `tests` that is no folder or cannot be examined (`lakefile_names.folder_there`) gives no
    such file."""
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
    if autotests and lakefile_names.folder_there(tests_dir)[0]:
        names = {t.name for t in targets}
        roots = {t.root for t in targets}
        for path in sorted(tests_dir.glob("*.rs")) + sorted(tests_dir.glob("*/main.rs")):
            name = path.stem if path.parent == tests_dir else path.parent.name
            if name not in names and resolved(path) not in roots:
                targets.append(Target(name, resolved(path), None))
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
    `text`, whose `mod x;` children resolve under `base`. Under the inline `mod` blocks `a`, …, `b`, a
    declaration resolves to `x.rs` when that path is a file or cannot be examined (`examine`),
    else to `x/mod.rs`, under `base/a/…/b`; with `#[path = "p"]` it resolves to `p` under the directory of `path`
    outside any inline block and under `base/a/…/b` inside one. The base of a resolved `mod.rs` or `#[path]` file
    is its directory and that of any other file `foo.rs` is `foo/`."""
    children: list[tuple[Path, Path]] = []
    for d in mod_decls(text):
        scope = base.joinpath(*d.scopes)
        if d.path is not None:
            child = resolved((scope if d.scopes else path.parent) / d.path)
            children.append((child, child.parent))
        else:
            flat = scope / f"{d.name}.rs"
            child = resolved(flat if any(examine(flat)) else scope / d.name / "mod.rs")
            children.append((child, child.parent if child.name == "mod.rs" else child.with_suffix("")))
    return children


def module_tree(
    target: Path,
    cache: dict[tuple[Path, Path], list[tuple[Path, Path]]] | None = None,
    unread: list[str] | None = None,
    reported: set[Path] | None = None,
    skipped: Path | None = None,
) -> set[Path]:
    """The resolved files of the module tree rooted at the crate root `target`, whose `mod x;` children resolve
    under the directory of `target` and each file's under the base `mod_children` gives it. `cache` maps each
    (file, base) pair already parsed to its `mod_children`, shared across calls that pass the same dict. A file
    of the tree that `read_rust` with `reported` does not read has no children, and its failure, when it has
    one, is added to `unread`. The resolved path `skipped` and each path under it are not in the tree, and they
    are neither examined nor read. Another path that is no file is not in the tree. A path that cannot be
    examined (`examine`) is not in the tree either, and it is one failure `<path>: cannot be read (<class>)`,
    which is added to `unread` when `reported` does not hold the path, and the path is added to `reported`."""
    cache = {} if cache is None else cache
    reported = set() if reported is None else reported
    reached: set[Path] = set()
    stack: list[tuple[Path, Path]] = [(target, target.parent)]
    while stack:
        path, base = stack.pop()
        if path in reached or path == skipped or skipped in path.parents:
            continue
        is_file, error = examine(path)
        if error is not None and path not in reported:
            reported.add(path)
            if unread is not None:
                unread.append(f"{path}: cannot be read ({error})")
        if not is_file:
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
    `read_rust` with `reported` does not read; and the `tests` folder of `root` when it cannot be examined
    (`lakefile_names.folder_there`), as `<path>: cannot be read (<class>)`, which is added when `reported`
    does not hold its resolved path, and that path is added to `reported`. When the
    `tests/formalization_lean/` folder of `root` is itself a symlink or cannot be examined
    (`lakefile_names.link_there`, `lakefile_names.folder_there`), the module trees hold no file under the
    path that it resolves to (`resolved`), and no such file is read. When the `tests` folder cannot be
    examined, the same holds for the path that `tests` resolves to."""
    witness = root.joinpath(*WITNESS_DIR)
    linked, unexamined = lakefile_names.link_there(witness)
    if not linked and unexamined is None:
        unexamined = lakefile_names.folder_there(witness)[1]
    skipped = resolved(witness) if linked or unexamined is not None else None
    cargo = root / "Cargo.toml"
    manifest, unread_manifest = read_manifest(cargo)
    if manifest is None:
        return [unread_manifest]
    failures: list[str] = []
    tests_dir = root / "tests"
    unexamined = lakefile_names.folder_there(tests_dir)[1]
    if unexamined is not None:
        skipped = resolved(tests_dir)
        if reported is None or skipped not in reported:
            failures.append(f"{tests_dir}: cannot be read ({unexamined})")
        if reported is not None:
            reported.add(skipped)
    targets, autotests = test_targets(root, manifest)
    reached: set[Path] = set()
    table_holds = False
    cache: dict[tuple[Path, Path], list[tuple[Path, Path]]] = {}
    for t in targets:
        held = module_tree(t.root, cache, failures, reported, skipped) & tagged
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


def report(root: Path) -> tuple[list[str], int, int, int]:
    """The failures of the repo at `root`, the number of `theorem`/`lemma` declarations scanned in its library,
    the number of rows of its THEOREM_MAP.md table and the number of strings that `forbidden_texts` gives; the
    three numbers are 0 when THEOREM_MAP.md is missing or cannot be examined (`examine`), and the one failure
    is then `<path>: missing` or `<path>: cannot be read (<class>)`. The mode and the members are those of
    `cargo_layout`,
    the library name is that of `lakefile_names.library_names`, and the forbidden texts are those of
    `forbidden_texts`. In root mode the test column has the form `ROOT_TEST_REF_FORM` and `lints_failures`
    does not run. A failure of `stray_tag_failures` that is a failure of a member is not added a second time.
    The library files are those of `library_files`; a failure of its walk whose path a failure
    of `stray_tag_failures` names is not added a second time, and the line of a library with no file is added
    when the walk has no failure. A failure of `library_names` is not added when an earlier failure starts
    with the path of its subject and `: `. Its subject is `root / "lean"` when it starts with that path and
    `: `, as it does for a `root / "lean"` that is a symlink to a folder, and `root / "lean" / "lakefile.lean"`
    otherwise. With a failure of `library_names` no file under `root / "lean"` is read. A `root / "lean"` that
    cannot be examined (`lakefile_names.folder_there`) is the line `<path>: cannot be read (<class>)`, which
    is not added when an earlier failure starts with that path and `: `, and no file under it is read. A row
    whose test file cannot be examined (`examine`) is the line
    ``THEOREM_MAP.md:<line>: `<path>` cannot be read (<class>)``.
    A placed tag (`tagged_tests`) fails when its id has no row, and when its id
    has a row whose test column has the form of the mode and names another file. When `map_rows` does not
    read THEOREM_MAP.md, the failures hold its one line, the table has no row, and no failure for a
    declaration with no row or for a tag with no row is added."""
    failures: list[str] = []
    map_path = root / "THEOREM_MAP.md"
    is_file, error = examine(map_path)
    if error is not None:
        return [f"{map_path}: cannot be read ({error})"], 0, 0, 0
    if not is_file:
        return [f"{map_path}: missing"], 0, 0, 0
    read_rows, row_failures = map_rows(map_path)
    rows = read_rows or {}
    failures.extend(row_failures)
    forbidden, facts_failure = forbidden_texts(root)
    failures.extend([facts_failure] if facts_failure else [])
    single, members, member_failures = cargo_layout(root)
    failures.extend(member_failures)
    tags: dict[str, list[tuple[Path, str, int]]] = {}
    reported: set[Path] = set()
    for member in members:
        member_tags, tagged, test_failures = tagged_tests(member.joinpath(*WITNESS_DIR), reported, forbidden)
        for lean_id, found in member_tags.items():
            tags.setdefault(lean_id, []).extend(found)
        failures.extend(test_failures)
        failures.extend(witness_target_failures(member, tagged, reported))
        if not single:
            failures.extend(lints_failures(member))
    owner = "the repo root" if single else "a workspace member"
    stray = stray_tag_failures(root, members, reported, owner)
    failures.extend(failure for failure in stray if failure not in failures)

    lean_dir = root / "lean"
    decls: list[Decl] = []
    lean_is_folder, lean_error = lakefile_names.folder_there(lean_dir)
    names, names_failure = lakefile_names.library_names(root) if lean_is_folder else (None, None)
    if lean_error is not None:
        if not any(f.startswith(f"{lean_dir}: ") for f in failures):
            failures.append(f"{lean_dir}: cannot be read ({lean_error})")
    elif not lean_is_folder:
        failures.append(f"{lean_dir}: not a directory")
    elif names is None:
        subject = lean_dir if names_failure.startswith(f"{lean_dir}: ") else lean_dir / "lakefile.lean"
        if not any(f.startswith(f"{subject}: ") for f in failures):
            failures.append(names_failure)
    else:
        files, unwalked = library_files(lean_dir, names.lib)
        for path, reason in unwalked:
            if not any(f.startswith(f"{path}: ") for f in failures):
                failures.append(f"{path}: {reason}")
        if not files and not unwalked:
            failures.append(f"{lean_dir}: no library file (`{names.lib}.lean` or a `.lean` file under `{names.lib}/`)")
        decls, decl_failures = lean_decls(files)
        failures.extend(decl_failures)
    for d in decls:
        if d.opted_out or read_rows is None:
            continue
        if d.qualified not in rows:
            failures.append(
                f"{d.path}:{d.line}: `{d.qualified}` has no THEOREM_MAP row and no `-- WITNESS: none (...)` opt-out"
            )

    named: dict[str, Path] = {}  # Lean id → the test file that its row names
    for lean_id, (test_ref, row_line) in rows.items():
        m = (ROOT_TEST_REF_RE if single else TEST_REF_RE).match(test_ref)
        member = root if single or not m else root / "crates" / m.group("dir")
        test_path = member.joinpath(*WITNESS_DIR) / m.group("file") if m else None
        if test_path is not None:
            named[lean_id] = test_path
        if lean_id.startswith("mathlib:"):
            continue
        if not m:
            form = ROOT_TEST_REF_FORM if single else TEST_REF_FORM
            failures.append(f"THEOREM_MAP.md:{row_line}: test column `{test_ref}` is not `{form}`")
            continue
        if member not in members:
            failures.append(f"THEOREM_MAP.md:{row_line}: `crates/{m.group('dir')}` is not a workspace member")
            continue
        exists, error = examine(test_path)
        if error is not None:
            failures.append(f"THEOREM_MAP.md:{row_line}: `{test_path}` cannot be read ({error})")
            continue
        if not exists:
            failures.append(f"THEOREM_MAP.md:{row_line}: `{test_path}` does not exist")
            continue
        found = [fn for (p, fn, _) in tags.get(lean_id, []) if p == test_path]
        if len(found) != 1:
            failures.append(
                f"THEOREM_MAP.md:{row_line}: `{test_path}` carries {len(found)} `/// THEOREM_MAP: {lean_id}` tags; expected exactly 1"
            )
            continue
        if found[0] != m.group("fn"):
            failures.append(
                f"THEOREM_MAP.md:{row_line}: tag `{lean_id}` sits above fn `{found[0]}`, row names `{m.group('fn')}`"
            )

    for lean_id, placed in tags.items() if read_rows is not None else ():
        for path, _, line in placed:
            if lean_id not in rows:
                failures.append(f"{path}:{line}: `/// THEOREM_MAP: {lean_id}` has no row in THEOREM_MAP.md")
            elif lean_id in named and path != named[lean_id]:
                failures.append(
                    f"{path}:{line}: `/// THEOREM_MAP: {lean_id}` is in a file that its row, "
                    f"THEOREM_MAP.md:{rows[lean_id][1]}, does not name"
                )
    return failures, len(decls), len(rows), len(forbidden)


def command(root: Path) -> int:
    failures, theorems, rows, forbidden = report(root)
    for f in failures:
        print(f)
    if failures:
        print(f"check_theorem_map: {len(failures)} failure(s)")
        return 1
    print(f"check_theorem_map: ok ({theorems} theorem(s), {rows} row(s), {forbidden} forbidden text(s))")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
