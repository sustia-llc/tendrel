#!/usr/bin/env python3
"""Check the manifest, the table MODEL_MAP.md and the form (c) entries of a model root.

REPO_ROOT is a model root `<R>`: a root whose MODEL_MAP.md, symbolic links
followed, is a regular file (`print_axioms.model_map_there`). A root with no such
file is the one failure `<R>/MODEL_MAP.md: missing`, and one whose
MODEL_MAP.md cannot be examined is `<R>/MODEL_MAP.md: cannot be read (<class>)`;
then no other file is read and no `lake` runs. `<L>`, `<L>Lint` and `<L>Gen`
are the library name and the linter library name that
`lakefile_names.library_names` reads from lean/lakefile.lean, and the
generated library name of `print_axioms.gen_library`. The failure line of
`library_names` is the one failure, and then no other file is read. The
failure line of `gen_library` is a failure, and then no `lake` runs.

The script prints each failure line of its three checks, in this order.

The manifest: the lines of `model_files.manifest_failures(<R>)`.

The table. MODEL_MAP.md is read as UTF-8, and its lines are the texts between
its `"\\n"` characters. A MODEL_MAP.md that cannot be read or is not UTF-8 is
the failure `<path>: <reason>`, and then the table has no row, no line is
printed for a theorem with no row, and no line for an entry that no row marks
`(c)`. The table starts at the first line that starts with `| Lean id` and
ends before the first later line that does not start with `|`. A line of the
table starts with `|` and ends, after its trailing white space, with `|`; its
cells are the texts between its `|` characters, each without the white space
around it. The header is the line
`| Lean id | Rust item | generated definition | external entries | hypotheses | meets |`;
a first line with other cells is the failure
`MODEL_MAP.md:<n>: the header is not <that line in backticks>`. A text with
no such first line is the failure
``MODEL_MAP.md: no `| Lean id` table header``. A later line of the table is a
separator (`check_theorem_map.SEPARATOR_RE`) or a row of six cells; another
line is `MODEL_MAP.md:<n>: table line is not a row of 6 cells`.
MODEL_MAP.md holds one table. A line above the header that starts with `|`
after its leading white space is the failure
``MODEL_MAP.md:<n>: line starts with `|` above the `| Lean id` header line``.
A line after the header that starts with
`| Lean id`, in the table or below it, is the failure
``MODEL_MAP.md:<n>: second `| Lean id` header line; the header is line <m>``
and is no row. Each other line below the table that starts with `|` after its
leading white space is the failure
``MODEL_MAP.md:<n>: line starts with `|` below the table, which ends before line <k>``,
with the number `<k>` of the first line below the table. The cells of
a row, in order, each written with no backtick around it:

- `Lean id`: a Lean name (`check_lean_source.NAME`).
- `Rust item`: `<path>.rs::<item>`. `<path>.rs` is one or more segments of the
  characters `A-Za-z0-9_.-` joined by `/`, read from `<R>/..`. `<item>` is one
  or more Rust identifiers (a letter of `A-Za-z` or `_`, then letters, digits
  and `_`) joined by `::`.
- `generated definition`: a Lean name.
- `external entries`: `none`, or one or more entries joined by `, `. An entry
  is a Lean name, one space, and `(a)` or `(c)`.
- `hypotheses`: `none`, or one or more hypotheses joined by `, `. A hypothesis
  is `<name>` or `<name>: <model theorem>`: `<name>` is one component of a
  Lean name (`check_lean_source.COMPONENT`), and `<model theorem>` is a Lean
  name.
- `meets`: `none`, a Lean name, or `mathlib:` and then a Lean name: the Lean
  id of a row of a THEOREM_MAP.md. The script reads the form of this cell and
  no THEOREM_MAP.md.

A cell of another form is the failure
``MODEL_MAP.md:<n>: the cell `<column>` is `<text>`, expected <form>``, and a
row with such a `Lean id` cell is no row. A name is compared without its `«`
and `»`. A row whose id is the id of an earlier row is
``MODEL_MAP.md:<n>: duplicate row for `<id>` (first at line <m>)`` and is no
row.

The theorems of `<L>` are the `theorem` and `lemma` declarations that
`check_theorem_map.library_decls` gives for lean/<L>.lean and the files under
lean/<L>/, read with the opt-out line `-- MODEL_MAP: none (<reason>)` in the
place of `-- WITNESS: none (<reason>)`: a declaration is opted out when that
line stands above it with only blank lines, comments, docstrings and
attributes between. Each failure line of that scan is a failure. Then:

- ``MODEL_MAP.md:<n>: `<id>` is no `theorem` or `lemma` of the library `<L>` ``
  per row whose id is not the name of such a declaration, when the scan has
  no failure line;
- ``<file>:<line>: `<name>` has no MODEL_MAP row, is no model theorem of a row and has no `-- MODEL_MAP: none (...)` opt-out``
  per declaration that is not opted out, whose name is no row id and no model
  theorem of a hypothesis cell. A declaration that is opted out and has a row
  is no failure;
- ``MODEL_MAP.md:<n>: no `Source:` line of a generated file names the Rust file `<path>.rs` ``
  per row whose `../<path>.rs` is no path of
  `model_files.expected_paths(<R>, <L>)`, when that function gives no failure
  line.

The probe. Requires up-to-date builds of `<L>Gen`, `<L>` and `<L>Lint`
(checked with `lake build --no-build <L>Gen <L> <L>Lint`); a stale build is
the failure
``lean build is stale or missing; run `env -C lean lake build <L>Gen <L> <L>Lint`:``
with the output of `lake`, and then no probe runs. The script elaborates one
probe with `lake env lean`, which imports `<L>Gen` and `<L>`. A `lake` that
cannot run is ``could not run `lake` in <R>/lean: <error>``, and a probe that
does not exit 0 is `lean exited <code>:` with its output; then the lines
below are not printed. Every `lake` call runs with lean/ as the working
directory. The lines of the probe output are the texts between its `"\\n"`
characters, and a line whose first tab-separated field is a row keyword, and
that holds a tab, is a row. The probe prints:

- `DECL`, the name, the module and `true` or `false`, per constant of the
  modules `<L>Gen.Funs`, `<L>Gen.FunsExternal` and `<L>Gen.TypesExternal` and
  of each `<L>` / `<L>.*` module: the fourth field is `true` for a theorem
  constant. A constant that the environment does not hold is a `SKIP` row
  with its name and module.
- `FORMC` and the name, per constant of `<L>Gen.FunsExternal` of form (c): a
  constant with a value which, under its leading lambdas and metadata, is the
  constant `Classical.arbitrary` or an application of it. `run_probe` takes a
  list of other module names, which is empty in the run of this script; the
  probe prints the `DECL` rows and the `FORMC` rows of the constants of each
  module of that list too.
- `SAME` and two names, per pair of constants of form (c) with one type:
  `Lean.Meta.isDefEq` holds for their two types at the transparency `all`,
  each with its universe parameters replaced by new universe metavariables.
  Two types that differ in a binder name or in a binder kind alone are one
  type, and so are two types that are equal at one choice of their universes.
- `DONE` with the number of `DECL` rows and of `FORMC` rows, as its last
  line.

The failures of the probe output, in order: ``probe printed a `<keyword>` row
with the wrong field count: <line>`` per row with another field count;
`` `<name>`: constant of module `<module>` that the environment of the probe does not hold``
per `SKIP` row; `probe printed no DONE row`, or
`probe printed <n> DECL row(s) and <n> FORMC row(s), and its DONE row counts <n> and <n>`.
Then, per row of the table in line order, with each constant under its name
without a `_private.<module>.0.` prefix and without `«` and `»`:

- ``MODEL_MAP.md:<n>: generated definition `<name>` is no constant of the module `<L>Gen.Funs` ``;
- per entry, the first that applies of
  ``MODEL_MAP.md:<n>: external entry `<name>` is no constant of the module `<L>Gen.FunsExternal` or `<L>Gen.TypesExternal` ``,
  ``MODEL_MAP.md:<n>: external entry `<name>` is marked (c), and its value is no application of `Classical.arbitrary` under its leading lambdas``
  for an entry marked `(c)` that is no constant of form (c), and
  ``MODEL_MAP.md:<n>: external entry `<name>` is marked (a), and its value is an application of `Classical.arbitrary` under its leading lambdas``
  for an entry marked `(a)` that is one;
- ``MODEL_MAP.md:<n>: model theorem `<name>` of the hypothesis `<h>` is no theorem of a `<L>` / `<L>.*` module``
  per hypothesis with a model theorem that is no theorem constant of such a
  module.

Then the form (c) entries:
`` `<a>` and `<b>`: two entries of form (c) with one type`` per pair of names
of a `SAME` row, sorted, and
`` `<name>`: entry of form (c) of the module `<L>Gen.FunsExternal` that no row of MODEL_MAP.md marks (c)``
per constant of form (c) that no row marks `(c)`, sorted.

Then the theorems of the scan:
`` `<name>`: scanned as a theorem of the library `<L>` by check_model but is no theorem constant of a `<L>` / `<L>.*` module``
per declaration of the scan whose name is the name of no `DECL` row with
`true` of such a module, each name one time, sorted. A name is compared
without `«` and `»`, and that of a constant without a `_private.<module>.0.`
prefix.

Exit 0, printing
`check_model: ok (<n> theorem(s), <n> row(s), <n> form (c) constant(s))` with
the number of the theorems of `<L>`, of the rows and of the `FORMC` rows, when
no check gives a line. Exit 1 otherwise, printing each failure on its own line
and then `check_model: <n> failure(s)`. Exit 2, printing the usage line on
stderr, when the argument count is not 0 or 1.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: check_model.py [REPO_ROOT]
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_theorem_map as ctm  # noqa: E402
import lakefile_names  # noqa: E402
import model_files  # noqa: E402
import print_axioms as pa  # noqa: E402
from check_lean_source import COMPONENT, NAME, read_source  # noqa: E402

USAGE = "Usage: check_model.py [REPO_ROOT]"
MODEL_MAP = pa.MODEL_MAP
COLUMNS = ("Lean id", "Rust item", "generated definition", "external entries", "hypotheses", "meets")
HEADER = "| " + " | ".join(COLUMNS) + " |"
NONE = "none"
SEGMENT = r"[A-Za-z0-9_.-]+"
IDENT = r"[A-Za-z_][A-Za-z0-9_]*"
NAME_RE = re.compile(NAME)
RUST_RE = re.compile(rf"(?P<file>{SEGMENT}(?:/{SEGMENT})*\.rs)::{IDENT}(?:::{IDENT})*")
ENTRY_RE = re.compile(rf"(?P<name>{NAME}) \((?P<form>[ac])\)")
HYPOTHESIS_RE = re.compile(rf"(?P<name>{COMPONENT})(?:: (?P<model>{NAME}))?")
MEETS_RE = re.compile(rf"(?:mathlib:)?{NAME}")
JOIN = ", "
OPT_OUT_RE = re.compile(r"^\s*--\s*MODEL_MAP:\s*none\s*\(.+\)\s*$")
FORMS = {
    "Lean id": "a Lean name",
    "Rust item": "`<path>.rs::<item>`, a path of segments of `A-Za-z0-9_.-` joined by `/` and Rust identifiers joined by `::`",
    "generated definition": "a Lean name",
    "external entries": "`none`, or one or more of `<Lean name> (a)` and `<Lean name> (c)` joined by `, `",
    "hypotheses": "`none`, or one or more of `<name>` and `<name>: <Lean name>` joined by `, `",
    "meets": "`none`, a Lean name, or `mathlib:` and a Lean name",
}  # the form of a cell, by its column, in the failure line of a cell
ROW_FIELDS = {"DECL": 4, "FORMC": 2, "SAME": 3, "SKIP": 3, "DONE": 3}
ARBITRARY = "application of `Classical.arbitrary` under its leading lambdas"

PROBE = """import Lean.Elab.Command
import Lean.Meta.Basic
import @L@Gen
import @L@

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut decls : Nat := 0
  let mut formc : Array ConstantInfo := #[]
  for i in [:mods.size] do
    let m := mods[i]!
    let external := m == `@L@Gen.FunsExternal || m == `@L@Gen.TypesExternal
    if external || m == `@L@Gen.Funs || (`@L@).isPrefixOf m then
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n
          | do
            IO.println s!"SKIP\\t{n}\\t{m}"
            continue
        decls := decls + 1
        IO.println s!"DECL\\t{n}\\t{m}\\t{ci matches .thmInfo _}"
        if m == `@L@Gen.FunsExternal then
          if let some v := ci.value? then
            let mut e := v
            while e.isLambda || e.isMData do
              e := if e.isMData then e.mdataExpr! else e.bindingBody!
            if e.getAppFn.isConstOf `Classical.arbitrary then
              formc := formc.push ci
              IO.println s!"FORMC\\t{n}"
  for i in [:formc.size] do
    for j in [i + 1:formc.size] do
      let a := formc[i]!
      let b := formc[j]!
      let same ← liftTermElabM <| withTransparency .all do
        let ta := a.type.instantiateLevelParams a.levelParams (← mkFreshLevelMVars a.levelParams.length)
        let tb := b.type.instantiateLevelParams b.levelParams (← mkFreshLevelMVars b.levelParams.length)
        isDefEq ta tb
      if same then
        IO.println s!"SAME\\t{a.name}\\t{b.name}"
  IO.println s!"DONE\\t{decls}\\t{formc.size}"
"""
FORMC_PROBE = (("m == `@L@Gen.TypesExternal", "\n"), ("if m == `@L@Gen.FunsExternal", " then\n"))


@dataclass(frozen=True)
class Row:
    """A row of the table: its line, its id, the path of its Rust file, its generated definition, its entries
    as (name, `a` or `c`) pairs and its hypotheses as (name, model theorem or `None`) pairs. Each Lean name
    is without `«` and `»`. `rust_file` and `generated` are `None`, and `entries` and `hypotheses` are empty,
    for a cell that does not fit."""

    line: int
    lean_id: str
    rust_file: str | None
    generated: str | None
    entries: tuple[tuple[str, str], ...]
    hypotheses: tuple[tuple[str, str | None], ...]


@dataclass
class ProbeResult:
    decls: list[tuple[str, str, bool]] = field(default_factory=list)  # (name, module, theorem) of each `DECL` row
    formc: list[str] = field(default_factory=list)  # the name of each `FORMC` row
    same: list[tuple[str, str]] = field(default_factory=list)  # the two names of each `SAME` row
    skipped: list[tuple[str, str]] = field(default_factory=list)  # (constant, module) of each `SKIP` row
    done: tuple[str, str] | None = None  # the second and third field of the last `DONE` row
    malformed: list[str] = field(default_factory=list)  # each line with a row keyword and the wrong field count


def plain(name: str) -> str:
    """`name` without each `«` and `»`."""
    return name.replace("«", "").replace("»", "")


def cells(line: str) -> list[str] | None:
    """The cells of the table line `line`: the texts between its `|` characters, each without the white space
    around it. `None` for a line that does not start with `|` or does not end, after its trailing white
    space, with a second `|`."""
    text = line.rstrip()
    if len(text) < 2 or not text.startswith("|") or not text.endswith("|"):
        return None
    return [cell.strip() for cell in text[1:-1].split("|")]


def items(cell: str, item_re: re.Pattern[str]) -> list[re.Match[str]] | None:
    """The matches of `item_re` that the cell text `cell` holds, joined by `, `, in order; no match for the
    cell `none`; `None` for a cell of another form. Each item is the match of `item_re` at the end of the
    `, ` before it, and the last one ends the cell."""
    if cell == NONE:
        return []
    found: list[re.Match[str]] = []
    pos = 0
    while True:
        match = item_re.match(cell, pos)
        if match is None:
            return None
        found.append(match)
        pos = match.end()
        if pos == len(cell):
            return found
        if not cell.startswith(JOIN, pos):
            return None
        pos += len(JOIN)


def table_rows(text: str) -> tuple[list[Row], list[str]]:
    """The rows of the table of the MODEL_MAP.md text `text`, in line order, and its failure lines, as the
    module docstring has them, in line order: each line above the header line that starts with `|` after its
    leading white space, the header line, each second header line, each line that is no
    row of six cells, each cell that does not fit, in the order of the columns, each duplicate row, and
    each line below the table that starts with `|` after its leading white space; then a missing
    `| Lean id` header. Lines are numbered from 1."""
    rows: list[Row] = []
    failures: list[str] = []
    first: dict[str, int] = {}
    header: int | None = None
    below: int | None = None
    for lineno, line in enumerate(text.split("\n"), start=1):
        if header is None:
            if line.startswith("| Lean id"):
                header = lineno
                if cells(line) != list(COLUMNS):
                    failures.append(f"{MODEL_MAP}:{lineno}: the header is not `{HEADER}`")
            elif line.lstrip().startswith("|"):
                failures.append(f"{MODEL_MAP}:{lineno}: line starts with `|` above the `| Lean id` header line")
            continue
        if line.startswith("| Lean id"):
            failures.append(f"{MODEL_MAP}:{lineno}: second `| Lean id` header line; the header is line {header}")
            continue
        if below is None and not line.startswith("|"):
            below = lineno
        if below is not None:
            if line.lstrip().startswith("|"):
                failures.append(
                    f"{MODEL_MAP}:{lineno}: line starts with `|` below the table, which ends before line {below}"
                )
            continue
        if ctm.SEPARATOR_RE.match(line):
            continue
        found = cells(line)
        if found is None or len(found) != len(COLUMNS):
            failures.append(f"{MODEL_MAP}:{lineno}: table line is not a row of {len(COLUMNS)} cells")
            continue
        value = dict(zip(COLUMNS, found))
        fits = {
            "Lean id": NAME_RE.fullmatch(value["Lean id"]) is not None,
            "Rust item": RUST_RE.fullmatch(value["Rust item"]) is not None,
            "generated definition": NAME_RE.fullmatch(value["generated definition"]) is not None,
            "external entries": items(value["external entries"], ENTRY_RE) is not None,
            "hypotheses": items(value["hypotheses"], HYPOTHESIS_RE) is not None,
            "meets": MEETS_RE.fullmatch(value["meets"]) is not None,
        }
        failures.extend(
            f"{MODEL_MAP}:{lineno}: the cell `{column}` is `{value[column]}`, expected {FORMS[column]}"
            for column in COLUMNS
            if not fits[column]
        )
        if not fits["Lean id"]:
            continue
        lean_id = plain(value["Lean id"])
        if lean_id in first:
            failures.append(f"{MODEL_MAP}:{lineno}: duplicate row for `{lean_id}` (first at line {first[lean_id]})")
            continue
        first[lean_id] = lineno
        entries = items(value["external entries"], ENTRY_RE) or []
        hypotheses = items(value["hypotheses"], HYPOTHESIS_RE) or []
        rows.append(
            Row(
                lineno,
                lean_id,
                RUST_RE.fullmatch(value["Rust item"]).group("file") if fits["Rust item"] else None,
                plain(value["generated definition"]) if fits["generated definition"] else None,
                tuple((plain(m.group("name")), m.group("form")) for m in entries),
                tuple((plain(m.group("name")), None if m.group("model") is None else plain(m.group("model"))) for m in hypotheses),
            )
        )
    if header is None:
        failures.append(f"{MODEL_MAP}: no `| Lean id` table header")
    return rows, failures


def model_decls(lean_dir: Path, lib: str) -> tuple[list[ctm.Decl], list[str]]:
    """The declarations and the failure lines of `check_theorem_map.library_decls(lean_dir, lib, OPT_OUT_RE)`:
    `opted_out` of a declaration holds for the opt-out line `-- MODEL_MAP: none (<reason>)`."""
    return ctm.library_decls(lean_dir, lib, OPT_OUT_RE)


def coverage_failures(rows: list[Row], decls: list[ctm.Decl], lib: str, scanned: bool = True) -> list[str]:
    """The failure lines of the rows `rows` against the declarations `decls` of the library `lib`: with
    `scanned`, per row in line order whose id is the name of no declaration, the line of a row id that is no
    theorem; then per declaration, in order, that is not opted out and whose name is no row id and no model
    theorem of a hypothesis of a row, the line of a theorem with no row."""
    failures: list[str] = []
    names = {d.qualified for d in decls}
    if scanned:
        failures.extend(
            f"{MODEL_MAP}:{row.line}: `{row.lean_id}` is no `theorem` or `lemma` of the library `{lib}`"
            for row in rows
            if row.lean_id not in names
        )
    covered = {row.lean_id for row in rows} | {model for row in rows for _, model in row.hypotheses if model is not None}
    failures.extend(
        f"{d.path}:{d.line}: `{d.qualified}` has no MODEL_MAP row, is no model theorem of a row "
        "and has no `-- MODEL_MAP: none (...)` opt-out"
        for d in decls
        if not d.opted_out and d.qualified not in covered
    )
    return failures


def rust_failures(rows: list[Row], expected: list[str]) -> list[str]:
    """Per row of `rows`, in line order, whose Rust file `<p>` fits and whose `../<p>` is no path of
    `expected`: the line of a Rust file that no `Source:` line names."""
    return [
        f"{MODEL_MAP}:{row.line}: no `Source:` line of a generated file names the Rust file `{row.rust_file}`"
        for row in rows
        if row.rust_file is not None and f"{model_files.CRATE}/{row.rust_file}" not in expected
    ]


def parse_output(output: str) -> ProbeResult:
    """The rows of the probe output, whose lines are the texts between its `"\\n"` characters. A line whose
    first tab-separated field is a key of `ROW_FIELDS`, and that holds a tab, is a row when it has that
    number of fields and is recorded in `malformed` otherwise; every other line is ignored."""
    result = ProbeResult()
    for line in output.split("\n"):
        parts = line.split("\t")
        if parts[0] not in ROW_FIELDS or len(parts) == 1:
            continue
        if len(parts) != ROW_FIELDS[parts[0]]:
            result.malformed.append(line)
        elif parts[0] == "DECL":
            result.decls.append((parts[1], parts[2], parts[3] == "true"))
        elif parts[0] == "FORMC":
            result.formc.append(parts[1])
        elif parts[0] == "SAME":
            result.same.append((parts[1], parts[2]))
        elif parts[0] == "SKIP":
            result.skipped.append((parts[1], parts[2]))
        else:
            result.done = (parts[1], parts[2])
    return result


def output_failures(result: ProbeResult) -> list[str]:
    """The failure lines of the probe output of the rows `result`, as the module docstring has them and in
    its order: the line of each row with another field count, the line of each `SKIP` row, and the line of a
    missing `DONE` row or of a `DONE` row with other counts."""
    failures: list[str] = []
    for line in result.malformed:
        keyword = line.split("\t", 1)[0]
        failures.append(f"probe printed a `{keyword}` row with the wrong field count: {line!r}")
    failures.extend(
        f"`{name}`: constant of module `{module}` that the environment of the probe does not hold"
        for name, module in result.skipped
    )
    counted = (str(len(result.decls)), str(len(result.formc)))
    if result.done is None:
        failures.append("probe printed no DONE row")
    elif result.done != counted:
        failures.append(
            f"probe printed {counted[0]} DECL row(s) and {counted[1]} FORMC row(s), "
            f"and its DONE row counts {result.done[0]} and {result.done[1]}"
        )
    return failures


def probe_failures(rows: list[Row] | None, result: ProbeResult, lib: str, gen: str) -> list[str]:
    """The failure lines of the probe rows `result` for the library `lib`, the generated library `gen` and the
    rows `rows` of the table, as the module docstring has them and in its order: the lines of the probe
    output (`output_failures`); per row, the lines of its generated definition, of its entries and of its
    model theorems; the line of each `SAME` row; and the line of each constant of form (c) that no row marks
    `(c)`. With `rows` `None`, the table has no row and that last kind of line is left out."""
    failures = output_failures(result)
    funs = f"{gen}.Funs"
    external = (f"{gen}.FunsExternal", f"{gen}.TypesExternal")
    generated = {pa.display_name(name) for name, module, _ in result.decls if module == funs}
    entries = {pa.display_name(name) for name, module, _ in result.decls if module in external}
    theorems = {pa.display_name(name) for name, module, thm in result.decls if thm and pa.in_library(module, lib)}
    formc = {pa.display_name(name) for name in result.formc}
    for row in rows or []:
        at = f"{MODEL_MAP}:{row.line}"
        if row.generated is not None and row.generated not in generated:
            failures.append(f"{at}: generated definition `{row.generated}` is no constant of the module `{funs}`")
        for name, form in row.entries:
            if name not in entries:
                failures.append(
                    f"{at}: external entry `{name}` is no constant of the module `{external[0]}` or `{external[1]}`"
                )
            elif form == "c" and name not in formc:
                failures.append(f"{at}: external entry `{name}` is marked (c), and its value is no {ARBITRARY}")
            elif form == "a" and name in formc:
                failures.append(f"{at}: external entry `{name}` is marked (a), and its value is an {ARBITRARY}")
        failures.extend(
            f"{at}: model theorem `{model}` of the hypothesis `{name}` is no theorem of a `{lib}` / `{lib}.*` module"
            for name, model in row.hypotheses
            if model is not None and model not in theorems
        )
    pairs = sorted({tuple(sorted((pa.display_name(a), pa.display_name(b)))) for a, b in result.same})
    failures.extend(f"`{a}` and `{b}`: two entries of form (c) with one type" for a, b in pairs)
    if rows is not None:
        marked = {name for row in rows for name, form in row.entries if form == "c"}
        failures.extend(
            f"`{name}`: entry of form (c) of the module `{external[0]}` that no row of {MODEL_MAP} marks (c)"
            for name in sorted(formc - marked)
        )
    return failures


def scanned_failures(decls: list[ctm.Decl], result: ProbeResult, lib: str) -> list[str]:
    """Per declaration of `decls`, the scan of the library `lib`, whose name without `«` and `»` is the name
    (`pa.display_name`) of no `DECL` row of `result` with `true` of a `lib` / `lib.*` module: the line of a
    scanned theorem that is no theorem constant, each name one time, sorted."""
    theorems = {pa.display_name(name) for name, module, thm in result.decls if thm and pa.in_library(module, lib)}
    return [
        f"`{name}`: scanned as a theorem of the library `{lib}` by check_model "
        f"but is no theorem constant of a `{lib}` / `{lib}.*` module"
        for name in sorted({plain(d.qualified) for d in decls} - theorems)
    ]


def probe_source(lib: str, modules: Sequence[str] = ()) -> str:
    """The probe: `PROBE` with each `@L@` replaced by `lib`. With one module name or more in `modules`, each
    test of `FORMC_PROBE`, which `PROBE` holds one time, is first followed by `` || m == `<module>`` per
    name, in order: the probe then prints the `DECL` rows of the constants of each such module, and its
    `FORMC` rows as it does for `<lib>Gen.FunsExternal`."""
    more = "".join(f" || m == `{module}" for module in modules)
    text = PROBE
    for test, end in FORMC_PROBE:
        text = text.replace(test + end, test + more + end)
    return text.replace("@L@", lib)


def run_probe(
    lean_dir: Path, lib: str, gen: str, lint: str, modules: Sequence[str] = ()
) -> tuple[ProbeResult | None, list[str]]:
    """The rows of the probe for the Lake project `lean_dir` and no line; or `None` and one failure line: the
    line of a stale build, when `lake build --no-build <gen> <lib> <lint>` does not exit 0, and then no probe
    runs; the line of a `lake` that cannot run or runs `pa.TIMEOUT_S` seconds; the line of a probe that does
    not exit 0. The probe is `probe_source(lib, modules)`, in a file of a temporary folder."""
    targets = [gen, lib, lint]
    try:
        fresh = pa.run_lake(["build", "--no-build", *targets], lean_dir)
        if fresh.returncode != 0:
            output = (fresh.stdout + fresh.stderr).rstrip()
            return None, [f"lean build is stale or missing; run `env -C lean lake build {' '.join(targets)}`:\n{output}"]
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "Probe.lean"
            probe.write_text(probe_source(lib, modules), encoding="utf-8")
            proc = pa.run_lake(["env", "lean", str(probe)], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return None, [f"could not run `lake` in {lean_dir}: {e}"]
    output = proc.stdout + proc.stderr
    if proc.returncode != 0:
        return None, [f"lean exited {proc.returncode}:\n{output.rstrip()}"]
    return parse_output(output), []


def check(root: Path) -> tuple[list[str], tuple[int, int, int]]:
    """The failure lines of the root `root`, as the module docstring has them, and the number of the theorems
    of the library, of the rows of the table and of the `FORMC` rows of the probe; a number is 0 for what was
    not read."""
    model_path = root / MODEL_MAP
    model, unexamined = pa.model_map_there(root)
    if unexamined is not None:
        return [unexamined], (0, 0, 0)
    if not model:
        return [f"{model_path}: missing"], (0, 0, 0)
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return [names_failure], (0, 0, 0)
    lib = names.lib
    lean_dir = root / "lean"
    failures = list(model_files.manifest_failures(root))
    text, unread = read_source(model_path)
    rows: list[Row] | None = None
    if text is None:
        failures.append(f"{model_path}: {unread}")
    else:
        rows, table_failures = table_rows(text)
        failures.extend(table_failures)
    decls, scan_failures = model_decls(lean_dir, lib)
    failures.extend(scan_failures)
    if rows is not None:
        failures.extend(coverage_failures(rows, decls, lib, not scan_failures))
        expected, unfit = model_files.expected_paths(root, lib)
        if not unfit:
            failures.extend(rust_failures(rows, expected))
    counts = (len(decls), len(rows or []), 0)
    gen, gen_failure = pa.gen_library(root, lib)
    if gen is None:
        return [*failures, gen_failure], counts
    result, unrun = run_probe(lean_dir, lib, gen, names.lint)
    failures.extend(unrun)
    if result is None:
        return failures, counts
    failures.extend(probe_failures(rows, result, lib, gen))
    failures.extend(scanned_failures(decls, result, lib))
    return failures, (counts[0], counts[1], len(result.formc))


def command(root: Path) -> int:
    failures, (theorems, rows, formc) = check(root)
    for f in failures:
        print(f)
    if failures:
        print(f"check_model: {len(failures)} failure(s)")
        return 1
    print(f"check_model: ok ({theorems} theorem(s), {rows} row(s), {formc} form (c) constant(s))")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
