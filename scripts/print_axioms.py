#!/usr/bin/env python3
"""Audit the axioms and the kinds of every constant defined in the `<L>` library.

`<L>` and `<L>Lint` are the library name and the linter library name that
`lakefile_names.library_names` reads from lean/lakefile.lean. When it gives a
failure line, the script prints that line and the THEOREM_MAP.md failures,
runs no `lake` and exits 1. It does the same with the failures of
`check_theorem_map.library_decls`: one line per library file that cannot be
read, is not UTF-8 or ends inside a block comment, a string literal, a `{…}`
hole, a raw string literal or a bracket of its blanked code that stays open
(the keyword scan reads a file to that bracket), per `theorem` or `lemma`
word that starts a command with no name, per folder under lean/ that cannot be
listed, per symlink to a folder under lean/ outside `.lake`, and per path that
the walk of lean/ lists, whose name is not `.lake` and which cannot be
examined, a symlink whose target cannot be examined included
(`<root>/lean/<path>: cannot be read (<class>)`, with the class of the
error). A THEOREM_MAP.md that
cannot be read or is not UTF-8 is one failure, and then the table has no row.
A THEOREM_MAP.md that is no file is the failure `<path>: missing`, and one
that cannot be examined is `<path>: cannot be read (<class>)`, with the class
of the error.
The file of a module of the probe that cannot be read or is not UTF-8 is one
failure, and then the module has no source theorem; a file that cannot be
examined is the failure `<path>: cannot be read (<class>)`. The lines of a module file
are the texts between its `"\\n"` characters.

A root is a model root when its MODEL_MAP.md, symbolic links followed, is a
regular file, and each other root is a library root. A MODEL_MAP.md that
cannot be examined is the failure `<path>: cannot be read (<class>)`, which
stands before the THEOREM_MAP.md failures, and the root is then read as a
library root. In a model root the script reads no THEOREM_MAP.md: the table
has no row, and a missing THEOREM_MAP.md is no failure. A model root that
holds a path THEOREM_MAP.md, a symlink with no target included, is the one
THEOREM_MAP.md failure
`<path>: a root that holds MODEL_MAP.md is a model root, which holds no THEOREM_MAP.md`,
and one whose THEOREM_MAP.md cannot be examined is
`<path>: cannot be read (<class>)`. `<L>Gen` is the generated library name of
a model root. When the number of library lines of lean/lakefile.lean with
that name is not 1, the script prints the line
`<lakefile>: <n> lean_lib line(s) with the name `<L>Gen`, expected exactly 1`
and the THEOREM_MAP.md failures, runs no `lake` and exits 1. In a model root,
each rule of this text for a library root holds with these changes: the build
check is `lake build --no-build <L>Gen <L> <L>Lint`; the probe imports
`<L>Gen` before `<L>`, and prints the rows of each `<L>Gen` / `<L>Gen.*`
module too; a constant of such a module is failed for a kind as a constant
of a `<L>` / `<L>.*` module is, and its kind line names
`` a `<L>Gen` / `<L>Gen.*` module ``; and each file lean/<L>Gen.lean and under
lean/<L>Gen/ is among the loaded modules, with the line
`` `<module>`: library file is not imported (transitively) by lean/<L>Gen.lean ``
for one that is not.

Requires up-to-date builds of the `<L>` and `<L>Lint` targets (checked
with `lake build --no-build <L> <L>Lint`).
Elaborates a probe that imports `<L>` and `<L>Lint`, prints in a `CONTRACT`
row whether its environment holds the constant `<L>.Linter.allowedAxioms`,
then, in a second command, prints the axiom
allowlist `<L>.Linter.allowedAxioms` and, for every constant of a
`<L>` / `<L>.*` module and of `<L>Lint` (theorems, definitions,
instances, private and auxiliary declarations alike), prints the axioms
`Lean.collectAxioms` reports, its declaration ranges and its kinds, or a
`SKIP` row when the environment does not hold the constant. The kinds of a
constant are, in this order: `opaque` when its `ConstantInfo` is an
`opaqueInfo`, `unsafe` when `ConstantInfo.isUnsafe` holds, `partial` when
`ConstantInfo.isPartial` holds, `implemented_by` when
`Lean.Compiler.getImplementedBy?` gives a name, and `extern` when
`Lean.isExtern` holds. They are the seventh field of the `CONST` row, joined
by `,`, and the field is empty for a constant with none. The probe also
prints, for the Lean id of every THEOREM_MAP.md row prefixed `mathlib:`,
whether its environment holds the constant `String.toName` reads from the
text after the prefix, guillemets included. Every `lake` call
runs with lean/ as the working directory, so elan selects the toolchain in
lean/lean-toolchain. Exit 0 when the builds are current, no library file ends
inside a block comment, a string literal, a `{…}` hole, a raw string
literal or a bracket that stays open, the probe prints a `CONTRACT` row with `true`, elaborates and prints
the allowlist, every output line that starts with a row keyword and a tab
(`CONTRACT`, `ALLOWED`, `MODULE`, `CONST`, `SKIP`,
`MATHLIB`) has the field count of that row, the probe prints no `SKIP` row,
every constant depends only on axioms in the allowlist, no constant of a
`<L>` / `<L>.*` module whose `CONST` row holds a declaration range (its fifth
field is not `-`) has a kind (a constant of
`<L>Lint`, and a constant whose row holds no declaration range, is printed
with its kinds and is not failed for them), every library file is
among the loaded modules, the theorems check_theorem_map scans equal the
library's source theorems, THEOREM_MAP.md exists and
`check_theorem_map.map_rows` reports no failure on it, the Lean id of every
THEOREM_MAP.md row not prefixed `mathlib:` is the display name (a private
constant's `_private.<module>.0.` prefix removed) of a constant of a `<L>`
/ `<L>.*` module, and the Lean id of every row prefixed `mathlib:` is,
with the prefix removed, a Lean name with no tab (a guillemet component such
as `«a.b»` is one component) that the probe reports as held; exit 1
otherwise, printing each failure on its own line (a row failure names the id
and its THEOREM_MAP.md line). The lines of the constants are in the order of
the constant names, a `_private.<module>.0.` prefix included. The line of a
disallowed axiom is
`` `<display name>`: depends on <axioms> (allowed: <allowlist>) ``, and the line
of a kind, which stands after the axiom line of the same constant, is
`` `<display name>`: has the kind <k>[, <k>…] (a constant of a `<L>` / `<L>.*` module has none of: opaque, unsafe, partial, implemented_by, extern) ``.
Its kinds are the kinds of the row of the constant, and `partial` when that
row has `opaque` and the rows hold a constant whose name is the name of this
one followed by `._unsafe_rec` and whose kinds hold `partial`. The line lists
them in the order opaque, unsafe, partial, implemented_by, extern, and then
each other word in the order of the row. On a `CONTRACT` row with `false`, with any exit
code of the probe, the failures are one line that names lean/<L>Lint.lean and
the constant, then the THEOREM_MAP.md failures, and the output of Lean is not
printed. On a stale build, a `lake` that cannot run and a
probe that exits non-zero with no `CONTRACT` row with `false`, it prints the
THEOREM_MAP.md failures beside that failure. A source theorem is a non-internal theorem constant
of a `<L>` / `<L>.*` module whose
declaration range holds a `theorem` / `lemma` keyword and whose selection
range is the constant's own name, which excludes lemmas generated by
attributes, Prop-valued instances and aliases, and each theorem of `<L>Lint`
and of a `<L>Gen` / `<L>Gen.*` module. Exit 2, printing the usage
line on stderr, when the argument count is not 0 or 1.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: print_axioms.py [REPO_ROOT]
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_theorem_map as ctm  # noqa: E402
import lakefile_names  # noqa: E402
from check_lean_source import blank_code, read_source  # noqa: E402

USAGE = "Usage: print_axioms.py [REPO_ROOT]"
TIMEOUT_S = 900
PRIVATE_PREFIX = "_private."
KEYWORD_RE = re.compile(r"(?<![\w.'])(?:theorem|lemma)(?![\w'])")
MATHLIB_PREFIX = "mathlib:"
MATHLIB_NAME_RE = re.compile(ctm.NAME)
ROW_FIELDS = {"CONTRACT": 3, "ALLOWED": 2, "MODULE": 2, "CONST": 7, "SKIP": 3, "MATHLIB": 3}
KINDS = ("opaque", "unsafe", "partial", "implemented_by", "extern")
OPAQUE, PARTIAL = "opaque", "partial"
UNSAFE_REC = "._unsafe_rec"

PROBE = """import Lean.Util.CollectAxioms
import Lean.DeclarationRange
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import @L@
import @L@Lint

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  IO.println s!"CONTRACT\\t@L@.Linter.allowedAxioms\\t{env.contains `@L@.Linter.allowedAxioms}"

open Lean Elab Command in
run_cmd do
  IO.println s!"ALLOWED\\t{String.intercalate "," (@L@.Linter.allowedAxioms.toList.map toString)}"
  let env ← getEnv
  let mods := env.header.moduleNames
  for i in [:mods.size] do
    let m := mods[i]!
    if (`@L@).isPrefixOf m || m == `@L@Lint then
      IO.println s!"MODULE\\t{m}"
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n
          | do
            IO.println s!"SKIP\\t{n}\\t{m}"
            continue
        let axs ← liftCoreM (Lean.collectAxioms n)
        let r ← liftCoreM (findDeclarationRanges? n)
        let thm := (ci matches .thmInfo _) && !(privateToUserName n).isInternalDetail
        let pos := match r with
          | some r => s!"{r.range.pos.line}:{r.range.pos.column}:{r.selectionRange.pos.line}:{r.selectionRange.pos.column}:{r.selectionRange.endPos.line}:{r.selectionRange.endPos.column}"
          | none => "-"
        let kinds : List String :=
          (if ci matches .opaqueInfo _ then ["opaque"] else [])
            ++ (if ci.isUnsafe then ["unsafe"] else [])
            ++ (if ci.isPartial then ["partial"] else [])
            ++ (if (Compiler.getImplementedBy? env n).isSome then ["implemented_by"] else [])
            ++ (if isExtern env n then ["extern"] else [])
        IO.println s!"CONST\\t{n}\\t{m}\\t{thm}\\t{pos}\\t{String.intercalate "," (axs.toList.map toString)}\\t{String.intercalate "," kinds}"
"""
MATHLIB_PROBE = """  for s in ([{names}] : List String) do
    IO.println s!"MATHLIB\\t{{s}}\\t{{env.contains s.toName}}"
"""
MODEL_MAP = "MODEL_MAP.md"
GEN = "Gen"
GEN_PROBE = (
    ("import @L@\n", "import @L@Gen\nimport @L@\n"),
    ("m == `@L@Lint then\n", "m == `@L@Lint || (`@L@Gen).isPrefixOf m then\n"),
)


@dataclass(frozen=True)
class Const:
    name: str
    module: str
    theorem: bool
    ranges: tuple[int, int, int, int, int, int] | None
    axioms: tuple[str, ...]
    kinds: tuple[str, ...]  # the texts of the seventh field of the `CONST` row between its `,`, in its order
    ranged: bool  # the fifth field of the `CONST` row is not `-`


@dataclass
class ProbeResult:
    modules: set[str] = field(default_factory=set)
    consts: list[Const] = field(default_factory=list)
    allowed: frozenset[str] | None = None
    contract: bool | None = None  # the third field of the `CONTRACT` row is `true`; None with no such row
    skipped: list[tuple[str, str]] = field(default_factory=list)  # (constant, module) of each `SKIP` row
    mathlib: dict[str, bool] = field(default_factory=dict)  # name → held, of each `MATHLIB` row
    malformed: list[str] = field(default_factory=list)  # each line with a row keyword and the wrong field count


def display_name(name: str) -> str:
    if name.startswith(PRIVATE_PREFIX) and ".0." in name:
        name = name.split(".0.", 1)[1]
    return name.replace("«", "").replace("»", "")


def mathlib_names(rows: dict[str, int]) -> tuple[dict[str, str], dict[str, str]]:
    """Over the ids of `rows` (Lean id → line) that have the prefix `mathlib:`: Lean id → name, the text after
    the prefix with its guillemets, for each id whose text holds no tab and is a Lean name (`ctm.NAME`, where
    a guillemet component `«…»` holds any characters but `»` and a newline), which is the name the probe
    resolves for that row; and Lean id → failure, naming the id and its line, for each id whose text holds a
    tab."""
    names: dict[str, str] = {}
    rejected: dict[str, str] = {}
    for lean_id, line in rows.items():
        if not lean_id.startswith(MATHLIB_PREFIX):
            continue
        name = lean_id.removeprefix(MATHLIB_PREFIX)
        if "\t" in name:
            rejected[lean_id] = f"THEOREM_MAP.md:{line}: `{lean_id}`: print_axioms does not accept a tab in an id"
        elif MATHLIB_NAME_RE.fullmatch(name):
            names[lean_id] = name
    return names, rejected


def probe_source(names: list[str], lib: str, gen: bool = False) -> str:
    """The probe: `PROBE` with each `@L@` replaced by `lib`, then a loop that prints a `MATHLIB` row for each
    name of `names`. Each name is a
    Lean string literal, with a backslash before each backslash and each double quote of the name; the row
    holds the name as given and whether the environment holds the constant `String.toName` reads from it.
    With `gen`, each first text of `GEN_PROBE`, which `PROBE` holds one time, is replaced by its second text
    before the `@L@` are replaced: the probe then imports `<lib>Gen` before `lib`, and prints the rows of each
    module `<lib>Gen` / `<lib>Gen.*` too."""
    literals = ", ".join('"' + n.replace("\\", "\\\\").replace('"', '\\"') + '"' for n in names)
    text = PROBE
    for old, new in GEN_PROBE if gen else ():
        text = text.replace(old, new)
    return text.replace("@L@", lib) + MATHLIB_PROBE.format(names=literals)


def parse_output(output: str) -> ProbeResult:
    """The rows of the probe output, whose lines are the texts between its `"\\n"` characters. A line whose
    first tab-separated field is a key of `ROW_FIELDS`, and that
    holds a tab, is a row when it has that number of fields and is recorded in `malformed` otherwise; every
    other line is ignored."""
    result = ProbeResult()
    for line in output.split("\n"):
        parts = line.split("\t")
        if parts[0] not in ROW_FIELDS or len(parts) == 1:
            continue
        if len(parts) != ROW_FIELDS[parts[0]]:
            result.malformed.append(line)
        elif parts[0] == "CONTRACT":
            result.contract = parts[2] == "true"
        elif parts[0] == "ALLOWED":
            result.allowed = frozenset(a for a in parts[1].split(",") if a)
        elif parts[0] == "MODULE":
            result.modules.add(parts[1])
        elif parts[0] == "SKIP":
            result.skipped.append((parts[1], parts[2]))
        elif parts[0] == "MATHLIB":
            result.mathlib[parts[1]] = parts[2] == "true"
        else:
            nums = parts[4].split(":")
            ranges = tuple(int(x) for x in nums) if len(nums) == 6 and all(x.isdigit() for x in nums) else None
            result.consts.append(
                Const(
                    parts[1],
                    parts[2],
                    parts[3] == "true",
                    ranges,
                    tuple(a for a in parts[5].split(",") if a),
                    tuple(k for k in parts[6].split(",") if k),
                    parts[4] != "-",
                )
            )
    return result


def module_file(lean_dir: Path, module: str) -> Path:
    return lean_dir.joinpath(*module.split(".")).with_suffix(".lean")


def module_names(lean_dir: Path, name: str) -> list[str]:
    return [".".join(p.relative_to(lean_dir).with_suffix("").parts) for p in ctm.library_files(lean_dir, name)[0]]


def text_between(lines: list[str], l1: int, c1: int, l2: int, c2: int) -> str:
    if not (1 <= l1 <= l2 <= len(lines)):
        return ""
    if l1 == l2:
        return lines[l1 - 1][c1:c2]
    return "\n".join([lines[l1 - 1][c1:], *lines[l1 : l2 - 1], lines[l2 - 1][:c2]])


def is_source_theorem(c: Const, lines: list[str]) -> bool:
    if not c.theorem or c.ranges is None:
        return False
    rl, rc, sl, sc, el, ec = c.ranges
    header = blank_code(text_between(lines, rl, rc, sl, sc))[0]
    written = text_between(lines, sl, sc, el, ec).replace("«", "").replace("»", "").removeprefix("_root_.")
    name = display_name(c.name)
    return bool(KEYWORD_RE.search(header)) and bool(written) and (name == written or name.endswith("." + written))


def source_theorems(result: ProbeResult, read_lines, lib: str) -> set[str]:
    """The display names of the constants of `result` of a module that `in_library` accepts with `lib` for
    which `is_source_theorem` holds on the lines of the file of that module. `read_lines` gives the lines of
    the file of a module, and it is called one time per module of a constant of `result`, a module that
    `in_library` does not accept included."""
    cache: dict[str, list[str]] = {}
    out: set[str] = set()
    for c in result.consts:
        if c.module not in cache:
            cache[c.module] = read_lines(c.module)
        if in_library(c.module, lib) and is_source_theorem(c, cache[c.module]):
            out.add(display_name(c.name))
    return out


def in_library(module: str, lib: str) -> bool:
    """Whether the module name `module` is `lib` or starts with `lib` and a `.`."""
    return module == lib or module.startswith(lib + ".")


def line_kinds(c: Const, partial: set[str]) -> list[str]:
    """The kinds of the kind line of the constant `c`, where `partial` holds the name, as the rows give it, of
    each constant whose kinds hold `partial`: the kinds of `c`, and `partial` when they hold `opaque` and
    `partial` holds the name of `c` followed by `._unsafe_rec`. Each kind of `KINDS` among them is listed one
    time, in the order of `KINDS`; then each other word, in the order of the row of `c`."""
    kinds = list(c.kinds)
    if OPAQUE in kinds and c.name + UNSAFE_REC in partial:
        kinds.append(PARTIAL)
    return [k for k in KINDS if k in kinds] + [k for k in kinds if k not in KINDS]


def owner(module: str, lib: str, gen: str | None) -> str | None:
    """The library of the module name `module`: `lib` when `in_library` accepts it with `lib`, else `gen` when
    `gen` is not `None` and `in_library` accepts it with `gen`, else `None`."""
    if in_library(module, lib):
        return lib
    return gen if gen is not None and in_library(module, gen) else None


def evaluate(
    result: ProbeResult, on_disk: list[str], scanned: list[str], sources: set[str], lib: str, gen: str | None = None
) -> list[str]:
    """The failures of the probe rows `result` for the library `lib` and, when `gen` is not `None`, the
    generated library `gen`, in this order: a missing `CONTRACT` row;
    a missing `ALLOWED` row or an empty allowlist; each row with the wrong field count; each `SKIP` row; each
    module of `on_disk` that is not a `MODULE` row, with the root file `lean/<gen>.lean` in the line of a
    module whose library (`owner`) is `gen` and `lean/<lib>.lean` in each other line; then per constant, in
    the order of the names as the rows give them, the line of
    its axioms that are not in the allowlist, and then, for a constant of a module with a library `<o>`
    (`owner`), `lib` or `gen`, whose `ranged` holds and whose row has one kind or more, the line
    `` `<display name>`: has the kind <k>[, <k>…] (a constant of a `<o>` / `<o>.*` module has none of: <KINDS>) ``
    with the kinds of `line_kinds`; then each name of `scanned` that is not in `sources`, and each
    name of `sources` that is not in `scanned`. A constant of another module, and a constant whose `ranged`
    does not hold, is not failed for a kind."""
    failures: list[str] = []
    if result.contract is None:
        failures.append(f"probe printed no CONTRACT row ({lib}.Linter.allowedAxioms)")
    if result.allowed is None:
        failures.append(f"probe printed no ALLOWED row ({lib}.Linter.allowedAxioms)")
    elif not result.allowed:
        failures.append(f"{lib}.Linter.allowedAxioms is empty")
    allowed = result.allowed or frozenset()
    for line in result.malformed:
        keyword = line.split("\t", 1)[0]
        failures.append(f"probe printed a `{keyword}` row with the wrong field count: {line!r}")
    for name, module in result.skipped:
        failures.append(f"`{name}`: constant of module `{module}` that the environment of the probe does not hold")
    for m in on_disk:
        if m not in result.modules:
            failures.append(f"`{m}`: library file is not imported (transitively) by lean/{owner(m, lib, gen) or lib}.lean")
    partial = {c.name for c in result.consts if PARTIAL in c.kinds}
    for c in sorted(result.consts, key=lambda c: c.name):
        bad = sorted(a for a in c.axioms if a not in allowed)
        if bad:
            failures.append(
                f"`{display_name(c.name)}`: depends on {', '.join(bad)} (allowed: {', '.join(sorted(allowed))})"
            )
        owned = owner(c.module, lib, gen)
        if c.kinds and c.ranged and owned is not None:
            failures.append(
                f"`{display_name(c.name)}`: has the kind {', '.join(line_kinds(c, partial))} "
                f"(a constant of a `{owned}` / `{owned}.*` module has none of: {', '.join(KINDS)})"
            )
    scanned_set = {display_name(n) for n in scanned}
    for n in sorted(scanned_set - sources):
        failures.append(f"`{n}`: scanned as a theorem by check_theorem_map but is not a source theorem of the library")
    for n in sorted(sources - scanned_set):
        failures.append(f"`{n}`: source theorem of the library that check_theorem_map does not scan")
    return failures


def library_const_names(result: ProbeResult, lib: str) -> set[str]:
    """The display names (`display_name`) of the constants of a `lib` / `lib.*` module."""
    return {display_name(c.name) for c in result.consts if in_library(c.module, lib)}


def unresolved_rows(result: ProbeResult, rows: dict[str, int], lib: str) -> list[str]:
    known = library_const_names(result, lib)
    failures: list[str] = []
    for lean_id, line in sorted(rows.items(), key=lambda r: r[1]):
        if lean_id.startswith(MATHLIB_PREFIX):
            continue
        if lean_id.replace("«", "").replace("»", "") not in known:
            failures.append(f"THEOREM_MAP.md:{line}: `{lean_id}` is not a constant of a `{lib}` / `{lib}.*` module")
    return failures


def unresolved_mathlib_rows(result: ProbeResult, rows: dict[str, int]) -> list[str]:
    """A failure for each id of `rows` (Lean id → line) with the prefix `mathlib:`, in line order: the failure
    `mathlib_names` gives it, else that it has no name in `mathlib_names`, else that its name has no `MATHLIB`
    row in `result` that reports it as held."""
    names, rejected = mathlib_names(rows)
    failures: list[str] = []
    for lean_id, line in sorted(rows.items(), key=lambda r: r[1]):
        if not lean_id.startswith(MATHLIB_PREFIX):
            continue
        if lean_id in rejected:
            failures.append(rejected[lean_id])
        elif lean_id not in names:
            failures.append(f"THEOREM_MAP.md:{line}: `{lean_id}`: the text after `mathlib:` is not a Lean name")
        elif not result.mathlib.get(names[lean_id], False):
            failures.append(f"THEOREM_MAP.md:{line}: `{lean_id}` is not a constant of the environment of the probe")
    return failures


def run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["lake", *args],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
        timeout=TIMEOUT_S,
        env=None if env is None else {**os.environ, **env},
    )


def model_map_there(root: Path) -> tuple[bool, str | None]:
    """Whether `root` is a model root, and `None`; or `False` and the failure line
    `<root>/MODEL_MAP.md: cannot be read (<class>)`. A model root is a root whose `MODEL_MAP.md`, its symbolic
    links followed, is a regular file (`lakefile_names.file_there`)."""
    path = root / MODEL_MAP
    is_file, unexamined = lakefile_names.file_there(path)
    if unexamined is not None:
        return False, f"{path}: cannot be read ({unexamined})"
    return is_file, None


def gen_library(root: Path, lib: str) -> tuple[str | None, str | None]:
    """The name `<lib>Gen` of the generated library of the root `root`, and `None`; or `None` and one failure
    line that starts with the path of `root/lean/lakefile.lean`: the line of `lakefile_names.read`, or the
    line `<n> lean_lib line(s) with the name `<lib>Gen`, expected exactly 1` when the number of library lines
    (`lakefile_names.library_lines`) with that name is not 1."""
    lakefile = str(root / "lean" / "lakefile.lean")
    text, failure = lakefile_names.read(lakefile)
    if text is None:
        return None, failure
    gen = lib + GEN
    count = [name for _, name in lakefile_names.library_lines(text)].count(gen)
    if count != 1:
        return None, f"{lakefile}: {count} lean_lib line(s) with the name `{gen}`, expected exactly 1"
    return gen, None


def check(root: Path) -> tuple[int, list[str]]:
    lean_dir = root / "lean"
    map_path = root / "THEOREM_MAP.md"
    map_failures: list[str] = []
    rows: dict[str, int] = {}
    model, unexamined_model = model_map_there(root)
    if model:
        mode, error = lakefile_names.examined(map_path, follow=False)
        if error is not None:
            map_failures = [f"{map_path}: cannot be read ({type(error).__name__})"]
        elif mode is not None:
            map_failures = [f"{map_path}: a root that holds {MODEL_MAP} is a model root, which holds no THEOREM_MAP.md"]
    else:
        is_file, unexamined = lakefile_names.file_there(map_path)
        if unexamined is not None:
            map_failures = [f"{map_path}: cannot be read ({unexamined})"]
        elif is_file:
            parsed, map_failures = ctm.map_rows(map_path)
            rows = {lean_id: line for lean_id, (_, line) in (parsed or {}).items()}
        else:
            map_failures = [f"{map_path}: missing"]
        if unexamined_model is not None:
            map_failures = [unexamined_model, *map_failures]
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return 0, [names_failure, *map_failures]
    lib, lint = names.lib, names.lint
    gen: str | None = None
    if model:
        gen, gen_failure = gen_library(root, lib)
        if gen is None:
            return 0, [gen_failure, *map_failures]
    decls, scan_failures = ctm.library_decls(lean_dir, lib)
    if scan_failures:
        return 0, [*scan_failures, *map_failures]
    scanned = [d.qualified for d in decls]
    targets = [lib, lint] if gen is None else [gen, lib, lint]
    try:
        fresh = run_lake(["build", "--no-build", *targets], lean_dir)
        if fresh.returncode != 0:
            return 0, [
                f"lean build is stale or missing; run `env -C lean lake build {' '.join(targets)}`:\n{(fresh.stdout + fresh.stderr).rstrip()}",
                *map_failures,
            ]
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "Probe.lean"
            mathlib = sorted(set(mathlib_names(rows)[0].values()))
            probe.write_text(probe_source(mathlib, lib, gen is not None), encoding="utf-8")
            proc = run_lake(["env", "lean", str(probe)], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return 0, [f"could not run `lake` in {lean_dir}: {e}", *map_failures]
    output = proc.stdout + proc.stderr
    result = parse_output(output)
    if result.contract is False:
        return 0, [
            f"lean/{lint}.lean: no constant `{lib}.Linter.allowedAxioms`, which the lakefile contract of lean-bridge requires",
            *map_failures,
        ]
    if proc.returncode != 0:
        return 0, [f"lean exited {proc.returncode}:\n{output.rstrip()}", *map_failures]

    unread: list[str] = []

    def read_lines(module: str) -> list[str]:
        path = module_file(lean_dir, module)
        is_file, unexamined = lakefile_names.file_there(path)
        if unexamined is not None:
            unread.append(f"{path}: cannot be read ({unexamined})")
        if not is_file:
            return []
        text, reason = read_source(path)
        if text is None:
            unread.append(f"{path}: {reason}")
            return []
        return text.split("\n")

    sources = source_theorems(result, read_lines, lib)
    on_disk = module_names(lean_dir, lib) + ([] if gen is None else module_names(lean_dir, gen))
    return len(result.consts), [
        *unread,
        *evaluate(result, on_disk, scanned, sources, lib, gen),
        *map_failures,
        *unresolved_rows(result, rows, lib),
        *unresolved_mathlib_rows(result, rows),
    ]


def command(root: Path) -> int:
    count, failures = check(root)
    for f in failures:
        print(f)
    if failures:
        print(f"print_axioms: {len(failures)} failure(s) over {count} constant(s)")
        return 1
    print(f"print_axioms: ok ({count} constant(s))")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
