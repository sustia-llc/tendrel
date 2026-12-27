#!/usr/bin/env python3
# The Lean declarations userNameOf, hasInternalPrefix, ownerOf, readByName,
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
"""Compare the statement fingerprints of the `<L>` library with THEOREM_MAP.lock.

`<L>` is the library name that `lakefile_names.library_names` reads from
lean/lakefile.lean. The stack libraries are the strings of the key
`stack_libraries` of lean-bridge.toml (`check_theorem_map.repo_facts`), each
the name of a package of lean/lake-manifest.json whose `subDir` is `lean`.
The library `<L'>` of a stack library `<name>` is the library name that
`lakefile_names.library_names` reads from
lean/.lake/packages/<name>/lean/lakefile.lean. The libraries in scope are
`<L>` and each `<L'>`. A module is in scope when its name is a library in
scope or starts with one and a `.`, and a constant is in scope when its
module is.

The rows are the ids of the table of THEOREM_MAP.md
(`check_theorem_map.map_rows`). An id with no prefix `mathlib:` names the one
constant of a module in scope whose user name, with each `«` and `»`
removed, is the id with each `«` and `»` removed. The user name of a constant
is its name with a `_private.<module>.0.` prefix removed. An id with the
prefix names the constant that `String.toName` reads from the text after the
prefix, which is a Lean name (`check_lean_source.NAME`), and that constant is
outside the scope.

The members are the closure of the rows: the constant of each row, and the
`deps` of each member in scope. The probe hashes each member with its
`declHash`, from a new state. The `deps` of a member in scope are the
constants in scope, other than itself, that `declHash` reads by name for it:
from the type of a theorem or of an axiom, from the type and the value of a
definition or of an opaque constant, and from the type, the constructor types
and the default values of the fields of an inductive type. A member outside
the scope is hashed as its type alone and has no `deps`.

A line holds four fields of a member: its id, which is its user name as Lean
prints it; its kind, one of theorem, def, instance, structure, class,
inductive, axiom and opaque (`kindOf` of the probe); its hash as a decimal
number; and its print, the print of its type by `Meta.ppExpr` at the width
100000 with each line break replaced by a space, in a probe file with no
`module` line whose one `open` line is `open Lean`.

The output of the script is a text: the header lines, then one line per
member in the order of the ids by code point, its four fields joined by tabs.
`"\\n"` ends each line. The header lines are `# lean-bridge fingerprints 1`,
where 1 is the number of the hash format; `# lean <t>`, where `<t>` is the
text of lean/lean-toolchain with the white space at its ends removed;
`# mathlib <inputRev> <rev>`, the two values of the package `mathlib` in
lean/lake-manifest.json; and `# <name> <inputRev> <rev>` for each stack
library, in sorted order. The tracked file is THEOREM_MAP.lock at the repo
root.

The tree failures. Each of these is one failure line, and with one of them
the script compares no line and writes no file: a THEOREM_MAP.md that is
missing (`<path>: missing`), that cannot be examined
(`<path>: cannot be read (<class>)`, with the class of the error) or that
`map_rows` does not read; each failure of
`map_rows`; an id that holds a tab
(`THEOREM_MAP.md:<line>: `<id>`: check_fingerprints does not accept a tab in an id`);
an id with the prefix whose text after it is not a Lean name
(`THEOREM_MAP.md:<line>: `<id>`: the text after `mathlib:` is not a Lean name`);
the failure line of `library_names`, which is printed first, with the
failures of THEOREM_MAP.md after it and no other; the failure of
`repo_facts`; a lean/lean-toolchain that cannot
be read, is not UTF-8 or is not one word; a lean/lake-manifest.json that
cannot be read, is not UTF-8, is not valid JSON or holds no `packages` list;
for `mathlib` and for each stack library, a number of packages of that name
other than 1, and an `inputRev` or a `rev` that is not a string of one word;
a number other than 1 of lines of lean/lakefile.lean that, with their comments
replaced by spaces, have the form
`require "leanprover-community" / "mathlib" @ git "<tag>"`
(`<lakefile>: <n> line(s) of the form `<form>`, expected exactly 1`), and a
`<tag>` of that line that is not the `inputRev` of `mathlib` (`<lakefile>:<line>:
the tag of `mathlib` is `<tag>`, and its `inputRev` in <manifest> is `<inputRev>``);
for a stack library, a name that is not one word, a `subDir` other than
`lean`, and the failure line of `library_names` on its package folder. Then,
when `lake build --no-build <L>` does not exit 0, the line
`lean build is stale or missing; run `env -C lean lake build <L>`:` with the
output of `lake`; when `lake` cannot run or runs 900 s,
`could not run `lake` in <lean dir>: <error>`; and when the probe does not
exit 0, `lean exited <code>:` with its output. Each `lake` call runs with
lean/ as the working directory, so elan selects the toolchain in
lean/lean-toolchain.

The rows of the probe output are its lines, the texts between its `"\\n"`
characters, that start with `ROW`, `NOROW`, `LINE`, `SHOW` or `END` and a
tab. Each other line, such as the two lines that `lake` prints first for a
package with a local change, is not read. The tree failures of the rows:
`probe printed a `<keyword>` row with the wrong field count: <line>` for a
row with another field count than 4, 4, 7, 4 and 2; `probe printed no END
row`, or `probe printed <k> LINE row(s) and its END row holds <n>`; per id of
THEOREM_MAP.md, in the order of the table and after `THEOREM_MAP.md:<line>:
`<id>``, one of ` is not the user name of a constant of a module in scope
(<libraries>)`, ` is the user name of more than one constant of the modules
in scope (<libraries>)`, ` is not a constant of the environment of the
probe`, ` names a constant of a module in scope (<libraries>); a `mathlib:`
row names a constant outside it`, `: probe printed a NOROW row with the
reason <reason>`, `: probe printed a ROW row and no LINE row of `<user
name>`` and `: probe printed no ROW row`; then per id of a member, in sorted
order, `` `<id>`: the user name of <k> members of the closure (<names>) ``
for two or more members with one user name,
`` `<id>`: the constant has none of the kinds theorem, def, instance, structure, class, inductive, axiom, opaque ``
for a member for which `kindOf` gives no kind, and
`` `<id>`: the id holds `,`, and `--accept` and `--show` cannot name it ``.

With no flag the script compares the output with THEOREM_MAP.lock. The lines
of the file are the texts between its `"\\n"` characters. Its header lines are
its first lines that start with `#`, and each later line is a member line. A
file that is missing is the one failure `<path>: missing; `--init` makes the
first write`, a path that cannot be examined is the one failure
`<path>: cannot be read (<class>)`, with the class of the error, and a file
that cannot be read or is not UTF-8 is one failure that names its path. A
first line that is not `# lean-bridge fingerprints
<n>`, with `<n>` a run of digits, is the one failure
`THEOREM_MAP.lock:1: malformed: the first line is not `# lean-bridge fingerprints <n>``.
An `<n>` other than `1` is the one failure
`THEOREM_MAP.lock:1: format <n>, and this script reads and writes format 1; no line is compared`.
With neither, each difference is one failure line, in this order:

- malformed, in the order of the file: `THEOREM_MAP.lock:<line>: malformed:`
  and one of `no newline ends the last line`, `<k> field(s) between tabs,
  expected 4`, `duplicate id `<id>` (first at line <m>)` and `` `<id>` is not
  after `<id of the line before>` in the order of the ids ``. The line with a
  duplicate id is not compared, and the two others with four fields are.
- stale, per header line after the first whose text is not the text of the
  output at that place:
  `THEOREM_MAP.lock:<line>: stale: the header line is <a>, and the tree gives <b>`,
  where `<a>` and `<b>` are the line between backticks or `no line`.
- per id of a member or of a compared line, in sorted order, one of
  `` THEOREM_MAP.lock: no tracked line: `<id>` (<kind>, hash <hash>) `` for a
  member with no line;
  `` THEOREM_MAP.lock:<line>: changed: `<id>`: the hash is <a> in the file and <b> in the tree; rows whose closure holds it: `<row>`[, `<row>`…] ``
  for a line with another hash, where the rows are the ids of THEOREM_MAP.md,
  in the order of the table, whose closure holds the member;
  `` THEOREM_MAP.lock:<line>: stale: `<id>`: `` and, joined by `; `,
  ``the kind is `<a>` in the file and `<b>` in the tree`` and
  ``the print is `<a>` in the file and `<b>` in the tree`` for a line with
  the hash of the tree and another kind or print; and
  `` THEOREM_MAP.lock:<line>: no statement: `<id>` is no member of the closure ``
  for a line whose id is the id of no member.

Exit 0, printing `check_fingerprints: ok (<n> line(s))` with the number of
members, when there is no failure; the file then holds the bytes of the
output. Exit 1 otherwise, printing each failure on its own line and then
`check_fingerprints: <k> failure(s) over <n> line(s)`, where `<n>` is 0 with
a tree failure.

`--init` writes the output to THEOREM_MAP.lock and prints
`check_fingerprints: wrote THEOREM_MAP.lock (<n> line(s))`. When a file, a
folder or a symlink has that path, it runs no `lake`, writes nothing and
fails with `<path>: exists; `--init` makes the first write and replaces no
file`. When that path cannot be examined, it does the same and fails with
`<path>: cannot be read (<class>)`.

`--accept ID[,ID…]` takes ids joined by `,`; an id given twice counts one
time. It fails and writes nothing on a tree failure, on a file that is
missing or not read, on the failure of the first line or of the format
number, on a malformed line, and when an id is in neither of the states "no
tracked line" and "changed":
`` `<id>`: is no member of the closure, and `--accept` writes the line of a member ``
or
`` `<id>`: line <line> of THEOREM_MAP.lock has the hash of the tree, <hash>; `--accept` writes a line with no tracked line or with another hash ``.
Otherwise it writes the file with the line of each given id as the output
holds it, keeps each other line and the header as they are, and prints
`check_fingerprints: accepted <k> line(s) of THEOREM_MAP.lock`.

`--refresh` fails and writes nothing on the same failures of the tree, of the
file, of its first line and format number and of a malformed line. Otherwise
it writes the header of the output, rewrites each line that has the hash of
the tree as the output holds it, removes each line whose id is the id of no
member, keeps each line with another hash as it is and adds no line, and
prints
`check_fingerprints: refreshed THEOREM_MAP.lock (<a> line(s) rewritten, <b> line(s) removed, <c> header line(s) changed)`.

`--show ID[,ID…]` reads no file but those of the tree and writes none; an id
given twice counts one time. It fails on a tree failure, per id that is the
id of no member, with `` `<id>`: is no member of the closure ``, and per
`SHOW` row that the probe does not print for a member, with
`` `<id>`: probe printed no SHOW row of its <type or value> ``. Otherwise it
prints, per given
id, `<id>\\ttype\\t<print>` and `<id>\\tvalue\\t<print>`, the prints of the
type and of the value of the member by `Meta.ppExpr` with `pp.explicit`, at
the width 100000 with each line break replaced by a space, and then
`check_fingerprints: ok (<k> id(s) shown)`. The value print is `-` for a
theorem, for a member outside the scope and for a member with no value.

A write goes to a temporary file in the folder of THEOREM_MAP.lock that
`os.replace` moves onto it; the file is not written when it holds the bytes
to write. Each write mode and `--show` exits 0 after its last line, and exits
1 on a failure, printing each failure and then the `failure(s)` line above.
Exit 2, printing the usage line on stderr, when the arguments are not an
optional flag with its ids and an optional REPO_ROOT: a first argument that
starts with `-` and is none of the four flags, a flag with no ids where it
takes them, an empty id, and each argument after REPO_ROOT.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: check_fingerprints.py [--init | --refresh | --accept ID[,ID…] | --show ID[,ID…]] [REPO_ROOT]
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_theorem_map as ctm  # noqa: E402
import lakefile_names  # noqa: E402
import print_axioms as pa  # noqa: E402
from check_lean_source import read_source  # noqa: E402

USAGE = "Usage: check_fingerprints.py [--init | --refresh | --accept ID[,ID…] | --show ID[,ID…]] [REPO_ROOT]"
NAME = "check_fingerprints"
LOCK = "THEOREM_MAP.lock"
FORMAT = "1"
FORMAT_HEAD = "# lean-bridge fingerprints "
FORMAT_RE = re.compile(re.escape(FORMAT_HEAD) + "([0-9]+)")
WORD_RE = re.compile(r"\S+")
KINDS = ("theorem", "def", "instance", "structure", "class", "inductive", "axiom", "opaque")
ROW_FIELDS = {"ROW": 4, "NOROW": 4, "LINE": 7, "SHOW": 4, "END": 2}
INIT, REFRESH, ACCEPT, SHOW = "--init", "--refresh", "--accept", "--show"
FLAGS = {INIT: 0, REFRESH: 0, ACCEPT: 1, SHOW: 1}  # flag → the number of arguments that it takes
OWN, MATHLIB = "own", "mathlib"
MATHLIB_PACKAGE = "mathlib"
REQUIRE_FORM = 'require "leanprover-community" / "mathlib" @ git "<tag>"'
REQUIRE_RE = re.compile(r'\s*require\s+"leanprover-community"\s*/\s*"mathlib"\s*@\s*git\s+"(?P<tag>[^"]*)"\s*')
PACKAGES = (".lake", "packages")
STACK_SUBDIR = "lean"
NO_LAKE = "could not run `lake` in {}: {}"

HEAD = """import Lean
import @L@

open Lean

"""
PORT = r"""/-! ## `LibraryIndexCore.lean`, verbatim -/

def auxSuffixes : List String :=
  ["mk", "rec", "recOn", "casesOn", "brecOn", "below", "ibelow", "ndrec",
   "noConfusion", "noConfusionType", "injEq", "sizeOf_spec", "toCtorIdx",
   "ofNat", "ctorIdx", "ctorElim", "ctorElimType", "ofNat_ctorIdx"]

def nameComponentStrings : Name → List String
  | .anonymous => []
  | .str p s => nameComponentStrings p ++ [s]
  | .num p n => nameComponentStrings p ++ [toString n]

def declarationLeaf (n : Name) : String :=
  match n with
  | .str _ s => s
  | .num _ i => toString i
  | .anonymous => ""

def isAuxiliary (n : Name) : Bool :=
  n.isInternalDetail ||
  n.hasMacroScopes ||
  (nameComponentStrings n |>.any (fun s => s.startsWith "_" || auxSuffixes.contains s)) ||
  match n with
  | .str _ s =>
      auxSuffixes.contains s || s.startsWith "proof_" || s.startsWith "match_"
  | _ => true

/-- Module names by module index. `EnvironmentHeader.moduleNames` rebuilds this
array on every call, so the walk computes it once and passes it down. -/
abbrev ModuleNames := Array Name

def moduleNameOf? (mods : ModuleNames) (env : Environment) (n : Name) : Option Name := do
  let midx ← env.getModuleIdxFor? n
  mods[midx.toNat]?

/-- Leaf names of compiler-synthesized companion theorems: `<decl>.congr_simp`
(from `@[congr]`) and the on-demand equation lemmas `<decl>.eq_def`,
`<decl>.eq_unfold`, `<decl>.eq_<i>`.  They have no authored declaration range
or source; the declaration they support is indexed.  Callers that admit
hand-written declarations reusing one of these reserved leaves must pair this
with a declaration-range check (see `entryFor?`). -/
def isSyntheticCompanionLeaf (s : String) : Bool :=
  s == "congr_simp" || s == "eq_def" || s == "eq_unfold" ||
  -- `deriving Fintype, DecidableEq` on a structure emits `<S>.proxyType` /
  -- `<S>.proxyTypeEquiv` with no declaration range; indexing them tripped the
  -- strict paper-index lint (line-zero / null-source) on a correct bundle
  -- (2026-08-26).  Mirrored in `SYNTHETIC_COMPANION_RE` (paper_index_orphans.ts).
  s == "proxyType" || s == "proxyTypeEquiv" ||
  -- functional induction / cases principles that Lean 4.33 realizes for recursive
  -- definitions (`<f>.induct`, `<f>.induct_unfolding`, `<f>.mutual_induct`, `<f>.fun_cases`):
  -- no declaration range or source; surfaced by the module-system migration (2026-09-15).
  s == "induct" || s == "induct_unfolding" || s == "mutual_induct" ||
  s == "fun_cases" || s == "fun_cases_unfolding" ||
  (s.startsWith "eq_" && !(s.drop 3).isEmpty && (s.drop 3).all Char.isDigit)

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : CoreM (Option String) := do
  match ci with
  | .inductInfo _ =>
      if isClass env n then
        return some "class"
      else if isStructure env n then
        return some "structure"
      else
        return some "inductive"
  | .defnInfo _ =>
      if ← Meta.isInstance n then
        return some "instance"
      else
        return some "def"
  | .thmInfo _ =>
      -- Prop-valued instances compile to theorems; classify them as instances too.
      if ← Meta.isInstance n then
        return some "instance"
      else
        return some "theorem"
  | .axiomInfo _ => return some "axiom"
  | .opaqueInfo _ => return some "opaque"
  | .ctorInfo _ => return none
  | .recInfo _ => return none
  | .quotInfo _ => return none

/-! ## `StatementScan.lean` lines 39 to 189, verbatim -/

namespace StatementScan

/-- The user-facing name of a (possibly private) declaration. -/
def userNameOf (n : Name) : Name := (privateToUserName? n).getD n

/-- Whether `n` or a name it sits under is compiler-generated (`f.match_1.splitter`). -/
def hasInternalPrefix : Name → Bool
  | .anonymous => false
  | n@(.str p _) => n.isInternalDetail || hasInternalPrefix p
  | .num _ _ => true

/-- The declaration a constant belongs to: a constructor's inductive, a projection's structure,
otherwise itself. -/
def ownerOf (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo v) => v.induct
  | _ =>
    match env.getProjectionFnInfo? n with
    | some info =>
      match env.find? info.ctorName with
      | some (.ctorInfo v) => v.induct
      | _ => n
    | none => n

/-- Whether a statement reads `n` by name: its owner is a declaration with a row of its own that
no other declaration can share. See the module docstring. -/
def readByName (env : Environment) (n : Name) : Bool :=
  let o := ownerOf env n
  let u := userNameOf o
  !(isPrivateName o || isAuxiliary u || hasInternalPrefix u ||
      isSyntheticCompanionLeaf (declarationLeaf u) || env.isConstructor o.getPrefix) &&
    match env.find? o with
    | some (.inductInfo _) | some (.defnInfo _) | some (.thmInfo _)
    | some (.axiomInfo _) | some (.opaqueInfo _) => true
    | _ => false

structure Ctx where
  env : Environment
  /-- Whether a constant is declared in one of the scanned packages. -/
  inScope : Name → Bool

structure St where
  /-- Content fingerprints of the constants read by content so far, with what each mentions. -/
  aux : NameMap (UInt64 × NameSet) := {}
  /-- Constants being expanded (a self-referential one is read by name). -/
  busy : NameSet := {}
  /-- Fingerprints of the subterms of the expression in hand, by `Expr.equal`. -/
  seen : Std.HashMap ExprStructEq UInt64 := {}
  /-- The in-scope declarations the statement in hand reads by name. -/
  deps : NameSet := {}

abbrev M := ReaderT Ctx (StateM St)

/-- A universe level, its parameters read by position in `ps`. -/
def levelHash (ps : List Name) : Level → UInt64
  | .zero => 11
  | .succ l => mixHash 13 (levelHash ps l)
  | .max a b => mixHash 17 (mixHash (levelHash ps a) (levelHash ps b))
  | .imax a b => mixHash 19 (mixHash (levelHash ps a) (levelHash ps b))
  | .param n => mixHash 23 (hash (ps.idxOf n))
  | .mvar _ => 29

mutual

/-- A structural fingerprint of `e`: binder kinds count, binder names do not. -/
partial def exprHash (ps : List Name) (e : Expr) : M UInt64 := do
  let key : ExprStructEq := ⟨e⟩
  if let some h := (← get).seen[key]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 2 (hash i))
    | .fvar id => pure (mixHash 3 (hash id.name))
    | .mvar id => pure (mixHash 5 (hash id.name))
    | .sort l => pure (mixHash 7 (levelHash ps l))
    | .const n ls => do
      let hn ← constHash n
      pure (ls.foldl (fun a l => mixHash a (levelHash ps l)) (mixHash 31 hn))
    | .app f a => do pure (mixHash 37 (mixHash (← exprHash ps f) (← exprHash ps a)))
    | .lam _ t b bi => do pure (mixHash 41 (mixHash (hash bi) (mixHash (← exprHash ps t) (← exprHash ps b))))
    | .forallE _ t b bi => do pure (mixHash 43 (mixHash (hash bi) (mixHash (← exprHash ps t) (← exprHash ps b))))
    | .letE _ t v b _ => do pure (mixHash 47 (mixHash (← exprHash ps t) (mixHash (← exprHash ps v) (← exprHash ps b))))
    | .lit l => pure (mixHash 53 (hash l))
    | .mdata _ b => exprHash ps b
    | .proj s i b => do
      pure (mixHash 59 (mixHash (← constHash s) (mixHash (hash i) (← exprHash ps b))))
  modify fun s => { s with seen := s.seen.insert key h }
  return h

/-- A constant as a statement mentions it: by name, recording the dependency, or by content. -/
partial def constHash (n : Name) : M UInt64 := do
  let env := (← read).env
  let u := userNameOf n
  let byName := hash u
  if readByName env n then
    if (← read).inScope n then modify fun s => { s with deps := s.deps.insert (ownerOf env n) }
    return byName
  if let some (h, d) := (← get).aux.find? n then
    modify fun s => { s with deps := d.foldl (fun acc x => acc.insert x) s.deps }
    return h
  if (← get).busy.contains n then return byName
  let some ci := env.find? n | return byName
  let outer := (← get).deps
  modify fun s => { s with busy := s.busy.insert n, deps := {} }
  let content ← declHash ci
  let h := if u.isInternalDetail then content else mixHash byName content
  let d := (← get).deps
  modify fun s => { s with busy := s.busy.erase n, aux := s.aux.insert n (h, d),
                           deps := d.foldl (fun acc x => acc.insert x) outer }
  return h

/-- What `ci` states: a theorem's type; an axiom's type, marked as assumed; an inductive's type,
parameter count, constructor types and field names; otherwise the type and, when there is one, the
value. -/
partial def declHash (ci : ConstantInfo) : M UInt64 := do
  let outer := (← get).seen
  modify fun s => { s with seen := {} }
  let ps := ci.levelParams
  let one (e : Expr) : M UInt64 := do
    -- addresses are only comparable inside one expression read under one `ps`
    modify fun s => { s with seen := {} }
    exprHash ps e
  let ty ← one ci.type
  let h ← match ci with
    | .thmInfo _ => pure ty
    | .axiomInfo _ => pure (mixHash 61 ty)
    | .inductInfo v => do
      let mut acc := mixHash ty (hash v.numParams)
      for k in v.ctors do
        if let some kci := (← read).env.find? k then
          modify fun s => { s with seen := {} }
          acc := mixHash acc (← exprHash kci.levelParams kci.type)
      -- a structure's field names and default values are part of what it says
      for f in (getStructureInfo? (← read).env v.name).map (·.fieldNames) |>.getD #[] do
        acc := mixHash acc (hash f)
        if let some dci := (← read).env.find? (v.name ++ f ++ `_default) then
          acc := mixHash acc (← declHash dci)
      pure acc
    | _ => match ci.value? (allowOpaque := true) with
      | some v => do pure (mixHash ty (← one v))
      | none => pure ty
  modify fun s => { s with seen := outer }
  return mixHash (hash ps.length) h

end

/-- Whether `n` is a declaration the scan reports on its own (not an auxiliary, constructor,
projection or compiler-generated companion). -/
def isReported (env : Environment) (n : Name) (ci : ConstantInfo) : CoreM (Option String) := do
  let u := userNameOf n
  if isAuxiliary u || hasInternalPrefix u || env.isConstructor n || env.isProjectionFn n || env.isConstructor n.getPrefix then
    return none
  if isSyntheticCompanionLeaf (declarationLeaf u) && (← findDeclarationRanges? n).isNone then
    return none
  kindOf env n ci

end StatementScan
"""
WALK = r"""
/-! ## The walk -/

/-- One member of the closure. -/
structure Member where
  name : Name
  user : String
  ci : ConstantInfo
  kind : String
  hash : UInt64
  inScope : Bool
  deps : Array Name

/-- The print of `e` at width 100000, each line break replaced by a space. -/
def printExpr (explicit : Bool) (e : Expr) : MetaM String := do
  let fmt ←
    if explicit then
      withOptions (fun o => o.setBool `pp.explicit true) (Meta.ppExpr e)
    else
      Meta.ppExpr e
  return (fmt.pretty 100000).replace "\n" " "

/-- The closure of the rows over the libraries `libs`, printed as `ROW`, `NOROW`, `LINE`, `SHOW`
and `END` rows. `own` holds the row ids with no prefix `mathlib:`, `mathlib` the texts after that
prefix, and `shown` the ids whose explicit prints are printed. -/
def fingerprintMain (libs : List Name) (own mathlib shown : List String) : MetaM Unit := do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let inScope (n : Name) : Bool :=
    match moduleNameOf? modNames env n with
    | some m => libs.any (·.isPrefixOf m)
    | none => false
  let userOf (n : Name) : String := toString (StatementScan.userNameOf n)
  let plain (s : String) : String := (s.replace "«" "").replace "»" ""
  -- the constants of the modules in scope, by the user name with no guillemet
  let mut byUser : Std.HashMap String (Array Name) := {}
  for i in [:modNames.size] do
    if libs.any (·.isPrefixOf modNames[i]!) then
      for n in env.header.moduleData[i]!.constNames do
        let key := plain (userOf n)
        let found := byUser.getD key #[]
        if env.contains n && !found.contains n then
          byUser := byUser.insert key (found.push n)
  let mut queue : Array Name := #[]
  for row in own do
    match byUser.getD (plain row) #[] with
    | #[] => IO.println s!"NOROW\town\t{row}\tnone"
    | #[n] =>
      IO.println s!"ROW\town\t{row}\t{userOf n}"
      queue := queue.push n
    | _ => IO.println s!"NOROW\town\t{row}\tmany"
  for row in mathlib do
    let n := row.toName
    if !env.contains n then
      IO.println s!"NOROW\tmathlib\t{row}\tnone"
    else if inScope n then
      IO.println s!"NOROW\tmathlib\t{row}\tscope"
    else
      IO.println s!"ROW\tmathlib\t{row}\t{userOf n}"
      queue := queue.push n
  let ctx : StatementScan.Ctx := { env, inScope }
  let mut members : NameMap Member := {}
  let mut order : Array Name := #[]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if members.contains n then continue
    let some ci := env.find? n | continue
    let isIn := inScope n
    -- a constant outside the scope is read as its type alone
    let hci : ConstantInfo :=
      if isIn then ci
      else .thmInfo { ci.toConstantVal with value := ci.type, all := [n] }
    let fresh : StatementScan.St := {}
    let (h, st) := (StatementScan.declHash hci).run ctx |>.run fresh
    let deps : Array Name :=
      if isIn then (st.deps.toArray.filter (· != n)).qsort fun a b => userOf a < userOf b
      else #[]
    let kind := (← kindOf env n ci).getD "-"
    members := members.insert n
      { name := n, user := userOf n, ci, kind, hash := h, inScope := isIn, deps }
    order := order.push n
    for d in deps do
      queue := queue.push d
  for n in order do
    let some m := members.find? n | continue
    let depsStr := ",".intercalate (m.deps.map userOf).toList
    let p ← printExpr false m.ci.type
    IO.println s!"LINE\t{m.user}\t{m.name}\t{m.kind}\t{m.hash}\t{depsStr}\t{p}"
  for n in order do
    let some m := members.find? n | continue
    if shown.contains m.user then
      let pt ← printExpr true m.ci.type
      IO.println s!"SHOW\t{m.user}\ttype\t{pt}"
      let value? : Option Expr :=
        if !m.inScope then none
        else match m.ci with
          | .thmInfo _ => none
          | ci => ci.value? (allowOpaque := true)
      match value? with
      | some v =>
        let pv ← printExpr true v
        IO.println s!"SHOW\t{m.user}\tvalue\t{pv}"
      | none => IO.println s!"SHOW\t{m.user}\tvalue\t-"
  IO.println s!"END\t{order.size}"

"""
PROBE = HEAD + PORT + WALK
CALL = "set_option maxHeartbeats 0 in\n#eval fingerprintMain [{}] [{}] [{}] [{}]\n"


@dataclass(frozen=True)
class Line:
    """The four fields of one line of the output."""

    id: str
    kind: str
    hash: str
    print: str

    def text(self) -> str:
        """The four fields joined by tabs."""
        return "\t".join((self.id, self.kind, self.hash, self.print))


@dataclass(frozen=True)
class Member:
    """The fields of a `LINE` row: the user name, the name, the kind, the hash, the user names of the `deps`
    and the print."""

    id: str
    name: str
    kind: str
    hash: str
    deps: tuple[str, ...]
    print: str


@dataclass
class ProbeResult:
    members: list[Member] = field(default_factory=list)  # one per `LINE` row, in the order of the output
    rows: dict[tuple[str, str], str] = field(default_factory=dict)  # (`own` or `mathlib`, text) → user name
    norows: dict[tuple[str, str], str] = field(default_factory=dict)  # (`own` or `mathlib`, text) → reason
    shown: dict[tuple[str, str], str] = field(default_factory=dict)  # (user name, `type` or `value`) → print
    end: str | None = None  # the second field of the last `END` row
    malformed: list[str] = field(default_factory=list)  # each line with a row keyword and the wrong field count


@dataclass
class Tree:
    """The output of the script for a repo: its header lines, the line of each member by id, the `deps` of each
    member by id, the id of the member of each row by the id of THEOREM_MAP.md, in the order of the table, and
    the prints of the `SHOW` rows."""

    header: list[str]
    lines: dict[str, Line]
    deps: dict[str, tuple[str, ...]]
    rows: dict[str, str]
    shown: dict[tuple[str, str], str] = field(default_factory=dict)


@dataclass
class Lock:
    """The lines of a tracked file: its header lines, each member line with four fields and an id that no
    earlier one has, as id → (line, line number), and the failure line of each malformed line."""

    header: list[str]
    lines: dict[str, tuple[Line, int]]
    malformed: list[str]


def lean_string(text: str) -> str:
    """`text` as a Lean string literal: between double quotes, with a backslash before each backslash and each
    double quote of `text`."""
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def probe_source(libs: Sequence[str], own: Sequence[str], mathlib: Sequence[str], shown: Sequence[str]) -> str:
    """The probe: `PROBE` with `@L@` replaced by the first name of `libs`, then `CALL` with four lists: each
    name of `libs` after a backtick, and each text of `own`, of `mathlib` and of `shown` as a Lean string
    literal (`lean_string`)."""
    texts = [", ".join(lean_string(text) for text in group) for group in (own, mathlib, shown)]
    return PROBE.replace("@L@", libs[0]) + CALL.format(", ".join(f"`{lib}" for lib in libs), *texts)


def parse_output(output: str) -> ProbeResult:
    """The rows of the probe output, whose lines are the texts between its `"\\n"` characters. A line whose
    first tab-separated field is a key of `ROW_FIELDS`, and that holds a tab, is a row when it has that number
    of fields and is recorded in `malformed` otherwise; every other line is ignored. The `deps` of a `LINE`
    row are the texts of its sixth field between its `,` that are not empty."""
    result = ProbeResult()
    for line in output.split("\n"):
        parts = line.split("\t")
        if parts[0] not in ROW_FIELDS or len(parts) == 1:
            continue
        if len(parts) != ROW_FIELDS[parts[0]]:
            result.malformed.append(line)
        elif parts[0] == "ROW":
            result.rows[(parts[1], parts[2])] = parts[3]
        elif parts[0] == "NOROW":
            result.norows[(parts[1], parts[2])] = parts[3]
        elif parts[0] == "SHOW":
            result.shown[(parts[1], parts[2])] = parts[3]
        elif parts[0] == "END":
            result.end = parts[1]
        else:
            deps = tuple(dep for dep in parts[5].split(",") if dep)
            result.members.append(Member(parts[1], parts[2], parts[3], parts[4], deps, parts[6]))
    return result


def sent_ids(rows: dict[str, int]) -> tuple[dict[str, tuple[str, str]], list[str]]:
    """Over the ids of `rows` (id of THEOREM_MAP.md → line), in their order: id → (`OWN`, id) for an id with no
    prefix `mathlib:`, and id → (`MATHLIB`, the text after the prefix) for an id with it; and the failures,
    each after `THEOREM_MAP.md:<line>: `<id>``. An id that holds a tab is a failure and has no pair. So is an
    id with the prefix whose text after it is not a Lean name (`pa.MATHLIB_NAME_RE`)."""
    sent: dict[str, tuple[str, str]] = {}
    failures: list[str] = []
    for lean_id, line in rows.items():
        where = f"THEOREM_MAP.md:{line}: `{lean_id}`"
        if "\t" in lean_id:
            failures.append(f"{where}: {NAME} does not accept a tab in an id")
        elif not lean_id.startswith(pa.MATHLIB_PREFIX):
            sent[lean_id] = (OWN, lean_id)
        elif pa.MATHLIB_NAME_RE.fullmatch(lean_id.removeprefix(pa.MATHLIB_PREFIX)):
            sent[lean_id] = (MATHLIB, lean_id.removeprefix(pa.MATHLIB_PREFIX))
        else:
            failures.append(f"{where}: the text after `{pa.MATHLIB_PREFIX}` is not a Lean name")
    return sent, failures


def manifest_packages(path: Path) -> tuple[list[dict[str, object]] | None, str | None]:
    """The tables of the `packages` list of the Lake manifest `path` and no failure; or `None` and one failure
    that names `path`, when `read_source` does not read it, it is not valid JSON, or it holds no `packages`
    list."""
    text, reason = read_source(path)
    if text is None:
        return None, f"{path}: {reason}"
    try:
        data = json.loads(text)
    except ValueError as error:
        return None, f"{path}: not valid JSON: {error}"
    packages = data.get("packages") if isinstance(data, dict) else None
    if not isinstance(packages, list):
        return None, f"{path}: no `packages` list"
    return [package for package in packages if isinstance(package, dict)], None


def pinned(path: Path, packages: list[dict[str, object]], name: str) -> tuple[dict[str, object] | None, str | None]:
    """The one table of `packages` whose `name` is `name` and no failure; or `None` and one failure that starts
    with `path`: the number of such tables is not 1, or the `inputRev` or the `rev` of the table is not a
    string of one word (`WORD_RE`)."""
    found = [package for package in packages if package.get("name") == name]
    if len(found) != 1:
        return None, f"{path}: {len(found)} package(s) with the name `{name}`, expected exactly 1"
    for key in ("inputRev", "rev"):
        value = found[0].get(key)
        if not (isinstance(value, str) and WORD_RE.fullmatch(value)):
            return None, f"{path}: package `{name}`: `{key}` is not a string of one word"
    return found[0], None


def mathlib_require(lakefile: Path) -> tuple[tuple[int, str] | None, str | None]:
    """The line number, counted from 1, and the tag of the one `mathlib` line of the Lake configuration file
    `lakefile`, and no failure; or `None` and one failure that starts with `lakefile`: the failure of
    `lakefile_names.read`, or a number of such lines other than 1. A `mathlib` line is a line that, with its
    comments replaced by spaces (`lakefile_names.strip_comments`), holds the text `REQUIRE_FORM` and no other
    text, with one white space character or more after `require` and after `git`, and any number of them, none
    included, between the other tokens and at the ends; its tag is the text between the last two `"`."""
    text, unread = lakefile_names.read(str(lakefile))
    if text is None:
        return None, unread
    lines = enumerate(lakefile_names.strip_comments(text).split("\n"), start=1)
    found = [(number, m.group("tag")) for number, line in lines if (m := REQUIRE_RE.fullmatch(line))]
    if len(found) != 1:
        return None, f"{lakefile}: {len(found)} line(s) of the form `{REQUIRE_FORM}`, expected exactly 1"
    return found[0], None


def read_pins(root: Path, stack: Sequence[str]) -> tuple[list[str], list[str], list[str]]:
    """The header lines of the output for the repo at `root` with the stack libraries `stack`, the library
    names of the stack libraries, and the failures. The header lines are the format line, `# lean <t>` with
    the text of `root/lean/lean-toolchain` stripped of the white space at its ends, `# mathlib <inputRev>
    <rev>` and `# <name> <inputRev> <rev>` for each name of `stack` in sorted order, one time each, with the
    two values of that package in `root/lean/lake-manifest.json`. The library name of a stack library is
    that of `lakefile_names.library_names` on `root/lean/.lake/packages/<name>`. The failures: a toolchain
    file that `read_source` does not read or whose stripped text is not one word (`WORD_RE`); the failure of
    `mathlib_require` on `root/lean/lakefile.lean`; the failure of
    `manifest_packages`, and then no package is read; the failure of `pinned` for `mathlib` and for each
    stack library; a tag of `mathlib_require` that is not the `inputRev` of `mathlib`; and for a stack
    library a name that is not one word, a `subDir` that is not `lean`, and
    the failure line of `library_names`. A header line is left out with a failure of its file or of its
    package and with a tag that is not the `inputRev`, and a library name with a failure of its package."""
    lean_dir = root / "lean"
    header = [FORMAT_HEAD + FORMAT]
    libs: list[str] = []
    failures: list[str] = []
    toolchain = lean_dir / "lean-toolchain"
    text, reason = read_source(toolchain)
    if text is None:
        failures.append(f"{toolchain}: {reason}")
    elif not WORD_RE.fullmatch(text.strip()):
        failures.append(f"{toolchain}: is not one word")
    else:
        header.append(f"# lean {text.strip()}")
    lakefile = lean_dir / "lakefile.lean"
    require, require_failure = mathlib_require(lakefile)
    failures.extend([require_failure] if require_failure else [])
    manifest = lean_dir / "lake-manifest.json"
    packages, unread = manifest_packages(manifest)
    if packages is None:
        return header, libs, [*failures, unread]
    package, failure = pinned(manifest, packages, MATHLIB_PACKAGE)
    if package is None:
        failures.append(failure)
    elif require is not None and require[1] != package["inputRev"]:
        failures.append(
            f"{lakefile}:{require[0]}: the tag of `{MATHLIB_PACKAGE}` is `{require[1]}`, and its `inputRev` in "
            f"{manifest} is `{package['inputRev']}`"
        )
    else:
        header.append(f"# {MATHLIB_PACKAGE} {package['inputRev']} {package['rev']}")
    for name in sorted(set(stack)):
        if not WORD_RE.fullmatch(name):
            failures.append(f"{root / ctm.FACTS_FILE}: `{ctm.STACK_KEY}`: {name!r} is not one word")
            continue
        package, failure = pinned(manifest, packages, name)
        if package is None:
            failures.append(failure)
            continue
        if package.get("subDir") != STACK_SUBDIR:
            failures.append(
                f"{manifest}: package `{name}`: `subDir` is {json.dumps(package.get('subDir'))}, "
                f'and a stack library has "{STACK_SUBDIR}"'
            )
            continue
        names, names_failure = lakefile_names.library_names(lean_dir.joinpath(*PACKAGES, name))
        if names is None:
            failures.append(names_failure)
            continue
        header.append(f"# {name} {package['inputRev']} {package['rev']}")
        libs.append(names.lib)
    return header, libs, failures


def evaluate(
    result: ProbeResult, rows: dict[str, int], sent: dict[str, tuple[str, str]], libs: Sequence[str]
) -> tuple[dict[str, Line], dict[str, tuple[str, ...]], dict[str, str], list[str]]:
    """The line of each member of the probe rows `result` by id, the `deps` of each member by id, the id of the
    member of each id of `sent` (id of THEOREM_MAP.md → the pair that the probe got, `sent_ids`), and the
    failures, in this order: each row with the wrong field count; a missing `END` row, or an `END` row whose
    number is not the number of `LINE` rows; per id of `sent`, in its order and after `THEOREM_MAP.md:<line>:
    `<id>`` with the line of `rows`, the failure of its `NOROW` row, of a `ROW` row whose user name no `LINE`
    row has, or of no such row; then per id of a member, in sorted order, two or more members with that id, a
    kind of its first member outside `KINDS`, and a `,` in the id. `libs` are the libraries in scope, which
    the failures of a `NOROW` row name."""
    failures: list[str] = []
    for line in result.malformed:
        keyword = line.split("\t", 1)[0]
        failures.append(f"probe printed a `{keyword}` row with the wrong field count: {line!r}")
    if result.end is None:
        failures.append("probe printed no END row")
    elif result.end != str(len(result.members)):
        failures.append(f"probe printed {len(result.members)} LINE row(s) and its END row holds {result.end}")
    by_id: dict[str, list[Member]] = {}
    for member in result.members:
        by_id.setdefault(member.id, []).append(member)
    scope = ", ".join(f"`{lib}`" for lib in libs)
    reasons = {
        (OWN, "none"): f" is not the user name of a constant of a module in scope ({scope})",
        (OWN, "many"): f" is the user name of more than one constant of the modules in scope ({scope})",
        (MATHLIB, "none"): " is not a constant of the environment of the probe",
        (MATHLIB, "scope"): f" names a constant of a module in scope ({scope}); "
        f"a `{pa.MATHLIB_PREFIX}` row names a constant outside it",
    }
    row_members: dict[str, str] = {}
    for lean_id, key in sent.items():
        where = f"THEOREM_MAP.md:{rows[lean_id]}: `{lean_id}`"
        if key in result.norows:
            reason = result.norows[key]
            failures.append(where + reasons.get((key[0], reason), f": probe printed a NOROW row with the reason {reason!r}"))
        elif key not in result.rows:
            failures.append(f"{where}: probe printed no ROW row")
        elif result.rows[key] not in by_id:
            failures.append(f"{where}: probe printed a ROW row and no LINE row of `{result.rows[key]}`")
        else:
            row_members[lean_id] = result.rows[key]
    for member_id in sorted(by_id):
        found = by_id[member_id]
        if len(found) > 1:
            names = ", ".join(f"`{member.name}`" for member in found)
            failures.append(f"`{member_id}`: the user name of {len(found)} members of the closure ({names})")
        if found[0].kind not in KINDS:
            failures.append(f"`{member_id}`: the constant has none of the kinds {', '.join(KINDS)}")
        if "," in member_id:
            failures.append(f"`{member_id}`: the id holds `,`, and `{ACCEPT}` and `{SHOW}` cannot name it")
    lines = {i: Line(i, found[0].kind, found[0].hash, found[0].print) for i, found in by_id.items()}
    deps = {i: found[0].deps for i, found in by_id.items()}
    return lines, deps, row_members, failures


def build_failure(lean_dir: Path, lib: str) -> str | None:
    """The failure line of the build check of the library `lib` in the Lake project `lean_dir`, or `None`. The
    build check is `lake build --no-build <lib>` with `lean_dir` as the working directory, and `None` stands
    for its exit code 0. Another exit code is the line
    `lean build is stale or missing; run `env -C lean lake build <lib>`:` with the output of `lake`, and a
    `lake` that cannot run or runs `pa.TIMEOUT_S` seconds is the line of `NO_LAKE` for `lean_dir`."""
    try:
        fresh = pa.run_lake(["build", "--no-build", lib], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return NO_LAKE.format(lean_dir, e)
    if fresh.returncode == 0:
        return None
    output = (fresh.stdout + fresh.stderr).rstrip()
    return f"lean build is stale or missing; run `env -C lean lake build {lib}`:\n{output}"


def read_tree(
    root: Path, shown: Sequence[str] = (), row_ids: Sequence[str] | None = None
) -> tuple[Tree | None, list[str]]:
    """The output of the script for the repo at `root` and no failure; or `None` and the tree failures. `shown`
    are the ids whose explicit prints the probe prints. A THEOREM_MAP.md that is no file is the failure
    `<path>: missing`, and one that cannot be examined (`lakefile_names.file_there`) is
    `<path>: cannot be read (<class>)`. The failures of THEOREM_MAP.md, of its ids
    (`sent_ids`), of `ctm.repo_facts` and of `read_pins` are given together, and then no `lake` runs. The
    failure line of `lakefile_names.library_names` stands before those of THEOREM_MAP.md, and then no other
    file is read. A build check that does not exit 0 (`build_failure`), a `lake` that cannot run and a probe
    that does not exit 0 are one failure each. The failures of `evaluate` are given together. With `row_ids`
    other than `None`, THEOREM_MAP.md is not read: the rows are the ids of `row_ids` in their order, an id
    given twice one time, and the line of an id, which a failure line names after `THEOREM_MAP.md:`, is its
    first place in `row_ids`, counted from 1."""
    lean_dir = root / "lean"
    map_path = root / "THEOREM_MAP.md"
    failures: list[str] = []
    rows: dict[str, int] = {}
    if row_ids is not None:
        for place, lean_id in enumerate(row_ids, start=1):
            rows.setdefault(lean_id, place)
    else:
        is_file, error = lakefile_names.file_there(map_path)
        if error is not None:
            failures.append(f"{map_path}: cannot be read ({error})")
        elif is_file:
            parsed, map_failures = ctm.map_rows(map_path)
            rows = {lean_id: line for lean_id, (_, line) in (parsed or {}).items()}
            failures.extend(map_failures)
        else:
            failures.append(f"{map_path}: missing")
    sent, id_failures = sent_ids(rows)
    failures.extend(id_failures)
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return None, [names_failure, *failures]
    facts, facts_failure = ctm.repo_facts(root)
    failures.extend([facts_failure] if facts_failure else [])
    header, stack_libs, pin_failures = read_pins(root, facts[ctm.STACK_KEY])
    failures.extend(pin_failures)
    if failures:
        return None, failures
    libs = list(dict.fromkeys([names.lib, *stack_libs]))
    own = [text for kind, text in sent.values() if kind == OWN]
    mathlib = [text for kind, text in sent.values() if kind == MATHLIB]
    unbuilt = build_failure(lean_dir, names.lib)
    if unbuilt is not None:
        return None, [unbuilt]
    try:
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "Probe.lean"
            probe.write_text(probe_source(libs, own, mathlib, shown), encoding="utf-8")
            proc = pa.run_lake(["env", "lean", str(probe)], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return None, [NO_LAKE.format(lean_dir, e)]
    output = proc.stdout + proc.stderr
    if proc.returncode != 0:
        return None, [f"lean exited {proc.returncode}:\n{output.rstrip()}"]
    result = parse_output(output)
    lines, deps, row_members, failures = evaluate(result, rows, sent, libs)
    if failures:
        return None, failures
    return Tree(header, lines, deps, row_members, result.shown), []


def render(header: Sequence[str], lines: dict[str, Line]) -> str:
    """The text of a tracked file: each line of `header`, then the text of each line of `lines` in the sorted
    order of its key, each ended by `"\\n"`."""
    return "".join(f"{row}\n" for row in [*header, *(lines[i].text() for i in sorted(lines))])


def parse_lock(text: str) -> Lock:
    """The lines of the tracked file with the text `text`, which are the texts between its `"\\n"` characters,
    numbered from 1; the text after the last `"\\n"` is a line when it is not empty, and is then one malformed
    line. The header lines are the first lines that start with `#`. Each later line is a member line: with
    another number of tab-separated fields than 4 it is malformed; with the id of an earlier kept line it is
    malformed; else it is kept, and it is also malformed when its id is before the id of the kept line
    before it."""
    rows = text.split("\n")
    malformed: list[str] = []
    if rows[-1] == "":
        rows.pop()
    else:
        malformed.append(f"{LOCK}:{len(rows)}: malformed: no newline ends the last line")
    count = 0
    while count < len(rows) and rows[count].startswith("#"):
        count += 1
    lines: dict[str, tuple[Line, int]] = {}
    last: str | None = None
    for number, row in enumerate(rows[count:], start=count + 1):
        fields = row.split("\t")
        if len(fields) != 4:
            malformed.append(f"{LOCK}:{number}: malformed: {len(fields)} field(s) between tabs, expected 4")
        elif fields[0] in lines:
            first = lines[fields[0]][1]
            malformed.append(f"{LOCK}:{number}: malformed: duplicate id `{fields[0]}` (first at line {first})")
        else:
            if last is not None and fields[0] < last:
                malformed.append(
                    f"{LOCK}:{number}: malformed: `{fields[0]}` is not after `{last}` in the order of the ids"
                )
            lines[fields[0]] = (Line(*fields), number)
            last = fields[0]
    malformed.sort(key=lambda failure: int(failure.split(":")[1]))
    return Lock(rows[:count], lines, malformed)


def format_failure(lock: Lock) -> str | None:
    """The failure of the first line of `lock`, or `None`: a first line that is not a header line of the form
    `# lean-bridge fingerprints <n>` with `<n>` a run of digits, or an `<n>` that is not `FORMAT`."""
    head = FORMAT_RE.fullmatch(lock.header[0]) if lock.header else None
    if head is None:
        return f"{LOCK}:1: malformed: the first line is not `{FORMAT_HEAD}<n>`"
    if head.group(1) != FORMAT:
        return f"{LOCK}:1: format {head.group(1)}, and this script reads and writes format {FORMAT}; no line is compared"
    return None


def closure(deps: dict[str, tuple[str, ...]], start: str) -> set[str]:
    """The ids that `start` reaches through `deps` (id → ids), `start` among them."""
    reached: set[str] = set()
    stack = [start]
    while stack:
        current = stack.pop()
        if current not in reached:
            reached.add(current)
            stack.extend(deps.get(current, ()))
    return reached


def rows_holding(tree: Tree, member_id: str) -> list[str]:
    """The ids of THEOREM_MAP.md, in the order of `tree.rows`, whose member reaches `member_id` through
    `tree.deps` (`closure`)."""
    return [row for row, start in tree.rows.items() if member_id in closure(tree.deps, start)]


def compare(tree: Tree, lock: Lock) -> list[str]:
    """The failures of the tracked file `lock` against the output `tree`. With a failure of `format_failure`:
    that one line. Else, in this order: the malformed lines of `lock`; one stale line per place after the
    first where the header lines of `lock` and of `tree` differ, a place past the end of one of them
    included; then, per id of `tree.lines` or `lock.lines` in sorted order, the line of its state: no tracked
    line (in `tree` only), changed (another hash; it names `rows_holding`), stale (the hash of `tree` and
    another kind or print) or no statement (in `lock` only)."""
    failure = format_failure(lock)
    if failure is not None:
        return [failure]
    failures = list(lock.malformed)
    for place in range(1, max(len(tree.header), len(lock.header))):
        in_file, in_tree = (
            f"`{header[place]}`" if place < len(header) else "no line" for header in (lock.header, tree.header)
        )
        if in_file != in_tree:
            failures.append(f"{LOCK}:{place + 1}: stale: the header line is {in_file}, and the tree gives {in_tree}")
    for member_id in sorted(set(tree.lines) | set(lock.lines)):
        if member_id not in lock.lines:
            line = tree.lines[member_id]
            failures.append(f"{LOCK}: no tracked line: `{member_id}` ({line.kind}, hash {line.hash})")
            continue
        tracked, number = lock.lines[member_id]
        where = f"{LOCK}:{number}"
        if member_id not in tree.lines:
            failures.append(f"{where}: no statement: `{member_id}` is no member of the closure")
            continue
        line = tree.lines[member_id]
        if tracked.hash != line.hash:
            held = ", ".join(f"`{row}`" for row in rows_holding(tree, member_id))
            failures.append(
                f"{where}: changed: `{member_id}`: the hash is {tracked.hash} in the file and {line.hash} in the "
                f"tree; rows whose closure holds it: {held}"
            )
            continue
        stale = [
            f"the {name} is `{in_file}` in the file and `{in_tree}` in the tree"
            for name, in_file, in_tree in (("kind", tracked.kind, line.kind), ("print", tracked.print, line.print))
            if in_file != in_tree
        ]
        if stale:
            failures.append(f"{where}: stale: `{member_id}`: {'; '.join(stale)}")
    return failures


def unwritable(lock: Lock) -> list[str]:
    """The failures of `lock` with which `--accept` and `--refresh` write nothing: the failure of
    `format_failure`, else its malformed lines."""
    failure = format_failure(lock)
    return [failure] if failure is not None else list(lock.malformed)


def accept(tree: Tree, lock: Lock, ids: Sequence[str]) -> tuple[str | None, list[str]]:
    """The text of the tracked file `lock` with the line of each id of `ids` as `tree` holds it, each other
    line and the header kept, and no failure; or `None` and one failure per id of `ids` that is no key of
    `tree.lines`, or whose line in `lock` has the hash of its line in `tree`. `lock` has no failure of
    `unwritable`."""
    failures: list[str] = []
    for member_id in ids:
        if member_id not in tree.lines:
            failures.append(f"`{member_id}`: is no member of the closure, and `{ACCEPT}` writes the line of a member")
        elif member_id in lock.lines and lock.lines[member_id][0].hash == tree.lines[member_id].hash:
            failures.append(
                f"`{member_id}`: line {lock.lines[member_id][1]} of {LOCK} has the hash of the tree, "
                f"{tree.lines[member_id].hash}; `{ACCEPT}` writes a line with no tracked line or with another hash"
            )
    if failures:
        return None, failures
    kept = {member_id: line for member_id, (line, _) in lock.lines.items()}
    kept.update((member_id, tree.lines[member_id]) for member_id in ids)
    return render(lock.header, kept), []


def refresh(tree: Tree, lock: Lock) -> tuple[str, int, int, int]:
    """The text of the tracked file `lock` with the header of `tree`, each line whose id is no key of
    `tree.lines` removed, each line with the hash of its line in `tree` as `tree` holds it, and each other line
    kept; then the number of lines that it rewrites with another text, of lines that it removes, and of places
    where the two headers differ. `lock` has no failure of `unwritable`."""
    kept: dict[str, Line] = {}
    rewritten = 0
    for member_id, (line, _) in lock.lines.items():
        if member_id not in tree.lines:
            continue
        current = tree.lines[member_id]
        kept[member_id] = current if line.hash == current.hash else line
        rewritten += kept[member_id] != line
    places = range(max(len(tree.header), len(lock.header)))
    header = sum(1 for place in places if tree.header[place : place + 1] != lock.header[place : place + 1])
    return render(tree.header, kept), rewritten, len(lock.lines) - len(kept), header


def write_text(path: Path, text: str) -> None:
    """Writes the UTF-8 bytes of `text` to `path`, each character as given: to a temporary file in the
    directory of `path`, opened in binary mode, which `os.replace` then moves onto `path`. The temporary file
    gets the permission bits of `path` when `path` exists, and else the bits `0o666` without those of the
    process umask. When a step raises, `path` keeps its content and the temporary file is removed."""
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(text.encode("utf-8"))
        if path.exists():
            shutil.copymode(path, tmp)
        else:
            mask = os.umask(0)
            os.umask(mask)
            os.chmod(tmp, 0o666 & ~mask)
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def run(flag: str | None, ids: Sequence[str], root: Path) -> tuple[list[str], int, list[str]]:
    """The lines that the mode `flag` (`None` for the comparison) prints for the repo at `root` when it has no
    failure, the number of members, and the failures. `ids` are the ids of `--accept` and `--show`. The number
    is 0 with a tree failure and when `--init` finds the path of the tracked file taken or cannot examine it.
    A write mode writes the file only with no failure, through `write_text`, and not when the file holds the
    text to write. `--init` before each `lake` call, and each other mode but `--show` after the tree is read,
    examines the path of the tracked file itself (`lakefile_names.examined` without `follow`): a path that
    cannot be examined is the one failure `<path>: cannot be read (<class>)`."""
    path = root / LOCK
    if flag == INIT:
        mode, error = lakefile_names.examined(path, follow=False)
        if error is not None:
            return [], 0, [f"{path}: cannot be read ({type(error).__name__})"]
        if mode is not None:
            return [], 0, [f"{path}: exists; `{INIT}` makes the first write and replaces no file"]
    tree, failures = read_tree(root, ids if flag == SHOW else ())
    if tree is None:
        return [], 0, failures
    count = len(tree.lines)
    if flag == SHOW:
        pairs = [(i, part) for i in ids for part in ("type", "value")]
        failures = [f"`{i}`: is no member of the closure" for i in ids if i not in tree.lines]
        failures.extend(
            f"`{i}`: probe printed no SHOW row of its {part}"
            for i, part in pairs
            if i in tree.lines and (i, part) not in tree.shown
        )
        shown = [f"{i}\t{part}\t{tree.shown.get((i, part))}" for i, part in pairs]
        return [*shown, f"{NAME}: ok ({len(ids)} id(s) shown)"], count, failures
    if flag == INIT:
        write_text(path, render(tree.header, tree.lines))
        return [f"{NAME}: wrote {LOCK} ({count} line(s))"], count, []
    mode, error = lakefile_names.examined(path, follow=False)
    if error is not None:
        return [], count, [f"{path}: cannot be read ({type(error).__name__})"]
    if mode is None:
        return [], count, [f"{path}: missing; `{INIT}` makes the first write"]
    text, reason = read_source(path)
    if text is None:
        return [], count, [f"{path}: {reason}"]
    lock = parse_lock(text)
    if flag is None:
        return [f"{NAME}: ok ({count} line(s))"], count, compare(tree, lock)
    failures = unwritable(lock)
    if failures:
        return [], count, failures
    if flag == ACCEPT:
        written, failures = accept(tree, lock, ids)
        if written is None:
            return [], count, failures
        done = f"{NAME}: accepted {len(ids)} line(s) of {LOCK}"
    else:
        written, rewritten, removed, header = refresh(tree, lock)
        done = f"{NAME}: refreshed {LOCK} ({rewritten} line(s) rewritten, {removed} line(s) removed, {header} header line(s) changed)"
    if written != text:
        write_text(path, written)
    return [done], count, []


def command(*args: str | Path) -> int:
    """Prints the lines of `run` for the arguments `args`, which are an optional flag, the ids of a flag that
    takes them, joined by `,`, and the repo root. An id given twice counts one time. With a failure it prints
    each failure and the `failure(s)` line and returns 1; else it prints the lines of the mode and returns
    0."""
    *given, root = args
    flag = str(given[0]) if given else None
    ids = list(dict.fromkeys(str(given[1]).split(","))) if len(given) == 2 else []
    lines, count, failures = run(flag, ids, Path(root))
    if failures:
        for failure in failures:
            print(failure)
        print(f"{NAME}: {len(failures)} failure(s) over {count} line(s)")
        return 1
    for line in lines:
        print(line)
    return 0


def main(argv: list[str]) -> int:
    """The exit code for the argument list `argv`, the script name first. A first argument that starts with
    `-` is a flag. A flag outside `FLAGS`, and an empty id among the ids of a flag that takes them, print
    `USAGE` on stderr and give 2. Each other argument list goes to `lakefile_names.run_script` with the flag
    and its ids as the fixed arguments."""
    flag = argv[1] if len(argv) > 1 and argv[1].startswith("-") else None
    fixed = 0 if flag is None else 1 + FLAGS.get(flag, 0)
    if (flag is not None and flag not in FLAGS) or (fixed == 2 and len(argv) > 2 and "" in argv[2].split(",")):
        print(USAGE, file=sys.stderr)
        return 2
    return lakefile_names.run_script(argv, __file__, USAGE, fixed, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))


# The license of the Lean declarations that the notice at the head of this
# file names. Each line below is `# ` and a line of the license text, or `#`
# for an empty line of it.
#
#                                  Apache License
#                            Version 2.0, January 2004
#                         http://www.apache.org/licenses/
#
#    TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION
#
#    1. Definitions.
#
#       "License" shall mean the terms and conditions for use, reproduction,
#       and distribution as defined by Sections 1 through 9 of this document.
#
#       "Licensor" shall mean the copyright owner or entity authorized by
#       the copyright owner that is granting the License.
#
#       "Legal Entity" shall mean the union of the acting entity and all
#       other entities that control, are controlled by, or are under common
#       control with that entity. For the purposes of this definition,
#       "control" means (i) the power, direct or indirect, to cause the
#       direction or management of such entity, whether by contract or
#       otherwise, or (ii) ownership of fifty percent (50%) or more of the
#       outstanding shares, or (iii) beneficial ownership of such entity.
#
#       "You" (or "Your") shall mean an individual or Legal Entity
#       exercising permissions granted by this License.
#
#       "Source" form shall mean the preferred form for making modifications,
#       including but not limited to software source code, documentation
#       source, and configuration files.
#
#       "Object" form shall mean any form resulting from mechanical
#       transformation or translation of a Source form, including but
#       not limited to compiled object code, generated documentation,
#       and conversions to other media types.
#
#       "Work" shall mean the work of authorship, whether in Source or
#       Object form, made available under the License, as indicated by a
#       copyright notice that is included in or attached to the work
#       (an example is provided in the Appendix below).
#
#       "Derivative Works" shall mean any work, whether in Source or Object
#       form, that is based on (or derived from) the Work and for which the
#       editorial revisions, annotations, elaborations, or other modifications
#       represent, as a whole, an original work of authorship. For the purposes
#       of this License, Derivative Works shall not include works that remain
#       separable from, or merely link (or bind by name) to the interfaces of,
#       the Work and Derivative Works thereof.
#
#       "Contribution" shall mean any work of authorship, including
#       the original version of the Work and any modifications or additions
#       to that Work or Derivative Works thereof, that is intentionally
#       submitted to Licensor for inclusion in the Work by the copyright owner
#       or by an individual or Legal Entity authorized to submit on behalf of
#       the copyright owner. For the purposes of this definition, "submitted"
#       means any form of electronic, verbal, or written communication sent
#       to the Licensor or its representatives, including but not limited to
#       communication on electronic mailing lists, source code control systems,
#       and issue tracking systems that are managed by, or on behalf of, the
#       Licensor for the purpose of discussing and improving the Work, but
#       excluding communication that is conspicuously marked or otherwise
#       designated in writing by the copyright owner as "Not a Contribution."
#
#       "Contributor" shall mean Licensor and any individual or Legal Entity
#       on behalf of whom a Contribution has been received by Licensor and
#       subsequently incorporated within the Work.
#
#    2. Grant of Copyright License. Subject to the terms and conditions of
#       this License, each Contributor hereby grants to You a perpetual,
#       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
#       copyright license to reproduce, prepare Derivative Works of,
#       publicly display, publicly perform, sublicense, and distribute the
#       Work and such Derivative Works in Source or Object form.
#
#    3. Grant of Patent License. Subject to the terms and conditions of
#       this License, each Contributor hereby grants to You a perpetual,
#       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
#       (except as stated in this section) patent license to make, have made,
#       use, offer to sell, sell, import, and otherwise transfer the Work,
#       where such license applies only to those patent claims licensable
#       by such Contributor that are necessarily infringed by their
#       Contribution(s) alone or by combination of their Contribution(s)
#       with the Work to which such Contribution(s) was submitted. If You
#       institute patent litigation against any entity (including a
#       cross-claim or counterclaim in a lawsuit) alleging that the Work
#       or a Contribution incorporated within the Work constitutes direct
#       or contributory patent infringement, then any patent licenses
#       granted to You under this License for that Work shall terminate
#       as of the date such litigation is filed.
#
#    4. Redistribution. You may reproduce and distribute copies of the
#       Work or Derivative Works thereof in any medium, with or without
#       modifications, and in Source or Object form, provided that You
#       meet the following conditions:
#
#       (a) You must give any other recipients of the Work or Derivative
#           Works a copy of this License; and
#
#       (b) You must cause any modified files to carry prominent notices
#           stating that You changed the files; and
#
#       (c) You must retain, in the Source form of any Derivative Works
#           that You distribute, all copyright, patent, trademark, and
#           attribution notices from the Source form of the Work,
#           excluding those notices that do not pertain to any part of
#           the Derivative Works; and
#
#       (d) If the Work includes a "NOTICE" text file as part of its
#           distribution, then any Derivative Works that You distribute must
#           include a readable copy of the attribution notices contained
#           within such NOTICE file, excluding those notices that do not
#           pertain to any part of the Derivative Works, in at least one
#           of the following places: within a NOTICE text file distributed
#           as part of the Derivative Works; within the Source form or
#           documentation, if provided along with the Derivative Works; or,
#           within a display generated by the Derivative Works, if and
#           wherever such third-party notices normally appear. The contents
#           of the NOTICE file are for informational purposes only and do
#           not modify the License. You may add Your own attribution notices
#           within Derivative Works that You distribute, alongside or as an
#           addendum to the NOTICE text from the Work, provided that such
#           additional attribution notices cannot be construed as modifying
#           the License.
#
#       You may add Your own copyright statement to Your modifications and
#       may provide additional or different license terms and conditions
#       for use, reproduction, or distribution of Your modifications, or
#       for any such Derivative Works as a whole, provided Your use,
#       reproduction, and distribution of the Work otherwise complies with
#       the conditions stated in this License.
#
#    5. Submission of Contributions. Unless You explicitly state otherwise,
#       any Contribution intentionally submitted for inclusion in the Work
#       by You to the Licensor shall be under the terms and conditions of
#       this License, without any additional terms or conditions.
#       Notwithstanding the above, nothing herein shall supersede or modify
#       the terms of any separate license agreement you may have executed
#       with Licensor regarding such Contributions.
#
#    6. Trademarks. This License does not grant permission to use the trade
#       names, trademarks, service marks, or product names of the Licensor,
#       except as required for reasonable and customary use in describing the
#       origin of the Work and reproducing the content of the NOTICE file.
#
#    7. Disclaimer of Warranty. Unless required by applicable law or
#       agreed to in writing, Licensor provides the Work (and each
#       Contributor provides its Contributions) on an "AS IS" BASIS,
#       WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
#       implied, including, without limitation, any warranties or conditions
#       of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
#       PARTICULAR PURPOSE. You are solely responsible for determining the
#       appropriateness of using or redistributing the Work and assume any
#       risks associated with Your exercise of permissions under this License.
#
#    8. Limitation of Liability. In no event and under no legal theory,
#       whether in tort (including negligence), contract, or otherwise,
#       unless required by applicable law (such as deliberate and grossly
#       negligent acts) or agreed to in writing, shall any Contributor be
#       liable to You for damages, including any direct, indirect, special,
#       incidental, or consequential damages of any character arising as a
#       result of this License or out of the use or inability to use the
#       Work (including but not limited to damages for loss of goodwill,
#       work stoppage, computer failure or malfunction, or any and all
#       other commercial damages or losses), even if such Contributor
#       has been advised of the possibility of such damages.
#
#    9. Accepting Warranty or Additional Liability. While redistributing
#       the Work or Derivative Works thereof, You may choose to offer,
#       and charge a fee for, acceptance of support, warranty, indemnity,
#       or other liability obligations and/or rights consistent with this
#       License. However, in accepting such obligations, You may act only
#       on Your own behalf and on Your sole responsibility, not on behalf
#       of any other Contributor, and only if You agree to indemnify,
#       defend, and hold each Contributor harmless for any liability
#       incurred by, or claims asserted against, such Contributor by reason
#       of your accepting any such warranty or additional liability.
#
#    END OF TERMS AND CONDITIONS
#
#    APPENDIX: How to apply the Apache License to your work.
#
#       To apply the Apache License to your work, attach the following
#       boilerplate notice, with the fields enclosed by brackets "[]"
#       replaced with your own identifying information. (Don't include
#       the brackets!)  The text should be enclosed in the appropriate
#       comment syntax for the file format. We also recommend that a
#       file or class name and description of purpose be included on the
#       same "printed page" as the copyright notice for easier
#       identification within third-party archives.
#
#    Copyright 2026 Jiyuan Tan
#
#    Licensed under the Apache License, Version 2.0 (the "License");
#    you may not use this file except in compliance with the License.
#    You may obtain a copy of the License at
#
#        http://www.apache.org/licenses/LICENSE-2.0
#
#    Unless required by applicable law or agreed to in writing, software
#    distributed under the License is distributed on an "AS IS" BASIS,
#    WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
#    See the License for the specific language governing permissions and
#    limitations under the License.
