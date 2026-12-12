#!/usr/bin/env python3
"""End-to-end self-test of print_axioms.py against a planted Lean module.

`<L>` and `<L>Lint` are the library name and the linter library name that
`lakefile_names.library_names` reads from lean/lakefile.lean. When it gives a
failure line, the script prints that line, writes no file, runs no `lake`
and exits 1. It does the same with one line that names lean/<L>.lean when
that file is missing, cannot be read, is not UTF-8, or has no line that starts
with `public import ` and no line that is `module`.
Writes lean/<L>/ProbeSelfTest.lean (six axiom plants, constants built with
`sorry` and `native_decide`; six kind plants, an `opaque` declaration, two
`partial def`, one of them in the public section, an `unsafe def`, a
definition with `@[implemented_by]` and a definition with `@[extern]`; four
controls, which are no kind plants, a recursive definition `plantRec` and an
inductive type `PlantTree` of two constructors with `deriving BEq` outside
the public section, and `pubRec` and `PubTree` of the same form inside it;
plus a clean theorem and the safe definition that the `implemented_by`
attribute names), imports it from lean/<L>.lean
(after the last `public import` line, else after the last `module` line), runs
`lake build <L>Lint`, then `lake build <L>` and print_axioms.check,
then restores lean/<L>.lean, deletes the fixture and runs
`lake build <L>` again. Each of these restoring steps runs whether or not
an earlier one failed, also when a step before them raises or the process
receives SIGTERM, which raises `SystemExit` with status 143; a SIGTERM
received during the restoring steps raises it after the last of them. Each
write of lean/<L>.lean goes to a temporary file in lean/ that
`os.replace` moves onto it. When the run ends in an exception, each failed
restoring step, and a failed restoring build when a step before the restoring
steps raised or SIGTERM arrived during them, is a note on that exception.
Refuses to run when the fixture path already exists. Exit 0, printing
`probe_selftest: ok (6 axiom plants, 6 kind plants reported)`, when all of
these hold: the constants for which print_axioms.check gives a
disallowed-axiom line are exactly the six axiom plants; for each kind plant,
the kinds of the kind lines of the constants whose name is the plant or
starts with the plant and a `.` are, taken together, exactly the kinds of the
plant, which are `opaque` for the `opaque` declaration, `opaque` and `partial`
for a `partial def`, `unsafe` for the `unsafe def`, `implemented_by` for the
definition with that attribute and `extern` for the definition with that
attribute; no kind line names another constant, a control and a constant
whose name starts with a control and a `.` among them; print_axioms.check
gives no other failure; and the restoring build succeeds. Exit 1 otherwise, printing
one line per problem and then `probe_selftest: <n> problem(s)`; exit 2,
printing the usage line on stderr, when the argument count is not 0 or 1.
Requires the Mathlib cache.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: probe_selftest.py [REPO_ROOT]
"""

from __future__ import annotations

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import TypeVar

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names  # noqa: E402
import print_axioms as pa  # noqa: E402
from check_lean_source import read_source  # noqa: E402

T = TypeVar("T")
USAGE = "Usage: probe_selftest.py [REPO_ROOT]"
FLAGGED_RE = re.compile(r"`([^`]+)`: depends on ")
KIND_RE = re.compile(r"`([^`]+)`: has the kind (\w+(?:, \w+)*) \(")

FIXTURE = """module

public import Mathlib.Init

namespace @L@.ProbeSelfTest

theorem outsideSorry : (1 : Nat) = 2 := sorry

private theorem privSorry : (3 : Nat) = 4 := sorry

def defSorry : Nat := sorry

opaque plantOpaque : Nat

partial def plantPartial (n : Nat) : Nat := plantPartial (n + 1)

unsafe def plantUnsafe : Nat := 0

def plantImpl (n : Nat) : Nat := n + 1

@[implemented_by plantImpl] def plantSpec (n : Nat) : Nat := n

@[extern "lean_nat_add"] def plantExtern (a b : Nat) : Nat := a + b

def plantRec : Nat → Nat
  | 0 => 0
  | n + 1 => plantRec n + 2

inductive PlantTree where
  | leaf : PlantTree
  | node : PlantTree → PlantTree → PlantTree
  deriving BEq

end @L@.ProbeSelfTest

public section

namespace @L@.ProbeSelfTest

structure Box where
  n : Nat

instance : Inhabited Box := ⟨⟨sorry⟩⟩

theorem pubSorry : (5 : Nat) = 6 := sorry

theorem nativeThm : (10 : Nat) < 11 := by native_decide

theorem clean (p : Prop) : p ∨ ¬p := Classical.em p

partial def pubPartial (n : Nat) : Nat := pubPartial (n + 1)

def pubRec : Nat → Nat
  | 0 => 0
  | n + 1 => pubRec n + 2

inductive PubTree where
  | leaf : PubTree
  | node : PubTree → PubTree → PubTree
  deriving BEq

end @L@.ProbeSelfTest

end
"""
IMPORT = "public import @L@.ProbeSelfTest\n"
PLANTED = {
    "@L@.ProbeSelfTest.outsideSorry",
    "@L@.ProbeSelfTest.privSorry",
    "@L@.ProbeSelfTest.defSorry",
    "@L@.ProbeSelfTest.instInhabitedBox",
    "@L@.ProbeSelfTest.pubSorry",
    "@L@.ProbeSelfTest.nativeThm",
}
KIND_PLANTED = {
    "@L@.ProbeSelfTest.plantOpaque": frozenset({"opaque"}),
    "@L@.ProbeSelfTest.plantPartial": frozenset({"opaque", "partial"}),
    "@L@.ProbeSelfTest.pubPartial": frozenset({"opaque", "partial"}),
    "@L@.ProbeSelfTest.plantUnsafe": frozenset({"unsafe"}),
    "@L@.ProbeSelfTest.plantSpec": frozenset({"implemented_by"}),
    "@L@.ProbeSelfTest.plantExtern": frozenset({"extern"}),
}


def with_import(root_src: str, lib: str, line: str = IMPORT) -> str:
    """`root_src` with the line `line`, `IMPORT` by default, its `@L@` replaced by `lib`, after its last line
    that starts with `public import `, else, when it has
    no such line, after its last line that is `module`. The lines are the texts between the `"\\n"` characters
    of `root_src`. When that line is the last one and no `"\\n"` ends it, a `"\\n"` goes between it and
    `line`. Raises `ValueError` when it has neither line."""
    lines = root_src.split("\n")
    anchors = [i for i, text in enumerate(lines) if text.startswith("public import ")]
    if not anchors:
        anchors = [i for i, text in enumerate(lines) if text.strip() == "module"]
    if not anchors:
        raise ValueError("the root file has no `public import` line and no `module` line")
    last = max(anchors)
    return "\n".join([*lines[: last + 1], line.replace("@L@", lib) + "\n".join(lines[last + 1 :])])


def flagged(failures: list[str]) -> set[str]:
    """The constant named by each disallowed-axiom failure of `failures`, cut at its first `._native.`. A
    disallowed-axiom failure starts with a backtick, a name of one character or more that holds no backtick,
    a backtick and the text `: depends on `; each other failure names no constant."""
    names = set()
    for f in failures:
        m = FLAGGED_RE.match(f)
        if m:
            names.add(m.group(1).split("._native.")[0])
    return names


def kinds(failures: list[str]) -> dict[str, set[str]]:
    """The kinds of each constant that a kind failure of `failures` names. A kind failure starts with a
    backtick, a name of one character or more that holds no backtick, a backtick, the text
    `: has the kind `, one or more words joined by `, `, and ` (`; its kinds are those words. Each other
    failure names no constant."""
    found: dict[str, set[str]] = {}
    for f in failures:
        m = KIND_RE.match(f)
        if m:
            found.setdefault(m.group(1), set()).update(m.group(2).split(", "))
    return found


def kind_text(names: set[str] | frozenset[str]) -> str:
    """The kinds `names` in the order of `pa.KINDS`, then each other name in sorted order, joined by `, `; or
    `no kind` for an empty set."""
    known = [kind for kind in pa.KINDS if kind in names]
    return ", ".join([*known, *sorted(names - set(pa.KINDS))]) or "no kind"


def kind_problems(found: dict[str, set[str]], planted: dict[str, frozenset[str]]) -> list[str]:
    """The problems of the kinds `found` (`kinds`) against the kind plants `planted`, a map from the name of a
    declaration to its kinds. A constant of `found` belongs to the declaration whose name it has, or whose
    name followed by `.` starts its name. First, per declaration in sorted order, one problem when the
    kinds of its constants, taken together, are not its kinds. Then, per constant of `found` in sorted
    order that belongs to no declaration, one problem."""
    problems: list[str] = []
    owned: set[str] = set()
    for decl in sorted(planted):
        own = {name for name in found if name == decl or name.startswith(decl + ".")}
        owned |= own
        got = set().union(*(found[name] for name in own))
        if got != planted[decl]:
            problems.append(
                f"`{decl}`: planted with the kind {kind_text(planted[decl])}, print_axioms reported {kind_text(got)}"
            )
    for name in sorted(set(found) - owned):
        problems.append(f"`{name}`: kind {kind_text(found[name])} reported by print_axioms but not planted")
    return problems


def terminate(signum: int, frame: object) -> None:
    """The SIGTERM handler during `run`: raises `SystemExit` with status 128 + `signum`."""
    raise SystemExit(128 + signum)


def replace_text(path: Path, text: str) -> None:
    """Writes the UTF-8 bytes of `text` to the existing file `path`, each character as given, with no change
    of a `"\\n"` or a `"\\r"`: to a temporary file in the directory of `path`, opened in binary mode and given
    the permission bits of `path`, which `os.replace` then moves onto `path`. When a step raises, `path` keeps
    its content and the temporary file is removed."""
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(text.encode("utf-8"))
        shutil.copymode(path, tmp)
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def build(lean_dir: Path, what: str, target: str) -> list[str]:
    try:
        proc = pa.run_lake(["build", target], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return [f"lake build ({what}) could not run: {e}"]
    if proc.returncode != 0:
        return [f"lake build ({what}) failed ({proc.returncode}):\n{(proc.stdout + proc.stderr).rstrip()}"]
    return []


def with_plant(
    lean_dir: Path,
    lib: str,
    root_file: Path,
    original: str,
    imported: str,
    module: Path,
    text: str,
    steps: Callable[[], T],
) -> tuple[T, list[str]]:
    """Plants the module `module` with the text `text` in the library `lib` of the Lake project `lean_dir`,
    calls `steps` and restores the tree. Returns the value of `steps` and the failures of the restoring build.
    The plant: the folder of `module` is made when it is missing, `module` gets `text`, and the root file
    `root_file`, which holds `original`, gets `imported` through `replace_text`. The restoring steps:
    `root_file` gets `original` through `replace_text`, `module` is removed, its folder is removed when the
    plant made it, `build` runs for `lib`, and the SIGTERM handler of before the call is set again. Each
    restoring step runs whether or not an earlier one failed, also when the plant or `steps` raises or the
    process receives SIGTERM, which raises `SystemExit` with status 143 (`terminate`); a SIGTERM received
    during the restoring steps raises it after the last of them. When the call ends in an exception, each
    failed restoring step, and a failed restoring build when the plant or `steps` raised or SIGTERM arrived
    during the restoring steps, is a note on that exception."""
    created_dir = not module.parent.exists()
    restored_build: list[str] = []

    def remove_created_dir() -> None:
        if created_dir and module.parent.exists():
            module.parent.rmdir()

    def restoring_build() -> None:
        restored_build.extend(build(lean_dir, "after restoring", lib))

    raised: BaseException | None = None
    deferred: list[int] = []
    errors: list[BaseException] = []
    previous = signal.signal(signal.SIGTERM, terminate)
    try:
        module.parent.mkdir(exist_ok=True)
        module.write_text(text, encoding="utf-8")
        replace_text(root_file, imported)
        result = steps()
    except BaseException as e:
        raised = e
        raise
    finally:
        signal.signal(signal.SIGTERM, lambda signum, frame: deferred.append(signum))
        for step in (
            lambda: replace_text(root_file, original),
            lambda: module.unlink(missing_ok=True),
            remove_created_dir,
            restoring_build,
            lambda: signal.signal(signal.SIGTERM, previous),
        ):
            try:
                step()
            except BaseException as e:
                errors.append(e)
        notes = [f"while restoring the tree: {e!r}" for e in errors]
        notes.extend(f"while restoring the tree: {b}" for b in restored_build)
        if deferred:
            exit_ = SystemExit(128 + deferred[0])
            for note in notes:
                exit_.add_note(note)
            raise exit_
        if raised is not None:
            for note in notes:
                raised.add_note(note)
        elif errors:
            for e in errors[1:]:
                errors[0].add_note(f"while restoring the tree: {e!r}")
            raise errors[0]
    return result, restored_build


def run(root: Path) -> list[str]:
    lean_dir = root / "lean"
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return [names_failure]
    lib = names.lib
    planted = {name.replace("@L@", lib) for name in PLANTED}
    kind_planted = {name.replace("@L@", lib): wanted for name, wanted in KIND_PLANTED.items()}
    root_file = lean_dir / f"{lib}.lean"
    fixture = lean_dir / lib / "ProbeSelfTest.lean"
    if fixture.exists():
        return [f"{fixture} already exists; refusing to overwrite it"]
    if not root_file.is_file():
        return [f"{root_file}: missing"]
    original, unread = read_source(root_file)
    if original is None:
        return [f"{root_file}: {unread}"]
    try:
        imported = with_import(original, lib)
    except ValueError as e:
        return [f"{root_file}: {e}"]
    lint_build = build(lean_dir, "of the linter", names.lint)
    if lint_build:
        return lint_build

    def checked() -> tuple[list[str], list[str]]:
        failed = build(lean_dir, "with the fixture", lib)
        return failed, [] if failed else pa.check(root)[1]

    (planted_build, failures), restored_build = with_plant(
        lean_dir, lib, root_file, original, imported, fixture, FIXTURE.replace("@L@", lib), checked
    )
    if planted_build or restored_build:
        return planted_build + restored_build
    problems: list[str] = []
    got = flagged(failures)
    for name in sorted(planted - got):
        problems.append(f"`{name}`: planted but not reported by print_axioms")
    for name in sorted(got - planted):
        problems.append(f"`{name}`: reported by print_axioms but not planted")
    problems.extend(kind_problems(kinds(failures), kind_planted))
    others = [f for f in failures if not flagged([f]) and not kinds([f])]
    problems.extend(f"unexpected print_axioms failure: {f}" for f in others)
    return problems


def command(root: Path) -> int:
    problems = run(root)
    for p in problems:
        print(p)
    if problems:
        print(f"probe_selftest: {len(problems)} problem(s)")
        return 1
    print(f"probe_selftest: ok ({len(PLANTED)} axiom plants, {len(KIND_PLANTED)} kind plants reported)")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
