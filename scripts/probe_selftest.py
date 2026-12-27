#!/usr/bin/env python3
"""End-to-end self-test of print_axioms.py against a planted Lean module.

`<L>` and `<L>Lint` are the library name and the linter library name that
`lakefile_names.library_names` reads from lean/lakefile.lean. When it gives a
failure line, the script prints that line, writes no file, runs no `lake`
and exits 1. It does the same with one line that names lean/<L>.lean when
that file is missing, cannot be read, is not UTF-8, or has no line that starts
with `public import ` and no line that is `module`, with the line
`<path> already exists; refusing to overwrite it` when a file, a folder or a
symlink has the fixture path lean/<L>/ProbeSelfTest.lean, and with the line
`<path>: cannot be read (<class>)`, with the class of the error, when
lean/<L>.lean or the fixture path cannot be examined.
Then runs `lake build --no-build Mathlib`. When that call does not exit 0, the
script prints the line `lake build --no-build Mathlib failed (<code>):` with
the output of `lake`, writes no file, runs no other `lake` call and exits 1;
it does the same with the line
`lake build --no-build Mathlib could not run: <error>` for a `lake` that
cannot run or runs 900 s.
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
receives SIGTERM, SIGHUP or SIGQUIT, which raises `SystemExit` with status
128 + the signal number (143, 129, 131); such a signal
received during the restoring steps raises it after the last of them. Each
write of lean/<L>.lean goes to a temporary file in lean/ that
`os.replace` moves onto it. When the run ends in an exception, each failed
restoring step, and a failed restoring build when a step before the restoring
steps raised or such a signal arrived during them, is a note on that exception.
Exit 0, printing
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

In a model root (`print_axioms.model_map_there`), with the generated library name
`<L>Gen` of `print_axioms.gen_library`, the script also writes
lean/<L>Gen/ProbeSelfTest.lean (two axiom plants, a definition and a theorem
built with `sorry`; two kind plants, an `opaque` declaration and a
`partial def`; one control, a recursive definition `genRec`) and imports it
from lean/<L>Gen.lean. The rules above for lean/<L>.lean and its fixture path
hold for lean/<L>Gen.lean and that path too, and the lines of lean/<L>.lean
and its fixture path come first. The build with the fixtures is
`lake build <L>Gen <L>`, the restoring steps restore both root files and
delete both fixtures, and the restoring build is `lake build <L>Gen <L>`.
The axiom plants are then eight and the kind plants eight, with the kinds
`opaque` for the `opaque` declaration and `opaque` and `partial` for the
`partial def` of the generated library, and the line of exit 0 is
`probe_selftest: ok (8 axiom plants, 8 kind plants reported)`. A
MODEL_MAP.md that cannot be examined, and a lakefile with no one library line
`<L>Gen` in a model root, is the one failure line of `print_axioms`, with no
file written and no `lake` run.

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
from dataclasses import dataclass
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
CACHE_CHECK = ["build", "--no-build", "Mathlib"]
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT)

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

GEN_FIXTURE = """module

public import Mathlib.Init

@[expose] public section

namespace @L@Gen.ProbeSelfTest

def genSorry : Nat := sorry

theorem genThm : (1 : Nat) = 2 := sorry

opaque genOpaque : Nat

partial def genPartial (n : Nat) : Nat := genPartial (n + 1)

def genRec : Nat → Nat
  | 0 => 0
  | n + 1 => genRec n + 2

end @L@Gen.ProbeSelfTest

end
"""
GEN_IMPORT = "public import @L@Gen.ProbeSelfTest\n"
GEN_PLANTED = {
    "@L@Gen.ProbeSelfTest.genSorry",
    "@L@Gen.ProbeSelfTest.genThm",
}
GEN_KIND_PLANTED = {
    "@L@Gen.ProbeSelfTest.genOpaque": frozenset({"opaque"}),
    "@L@Gen.ProbeSelfTest.genPartial": frozenset({"opaque", "partial"}),
}


@dataclass(frozen=True)
class Plant:
    """A planted module: the root file `root_file` of its library, the text `original` that the file holds
    and the text `imported` that it gets, and the path `module` and the text `text` of the module."""

    root_file: Path
    original: str
    imported: str
    module: Path
    text: str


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
    """The handler of each signal of `SIGNALS` during `with_plants`: raises `SystemExit` with status 128 +
    `signum`."""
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


def build(lean_dir: Path, what: str, *targets: str) -> list[str]:
    try:
        proc = pa.run_lake(["build", *targets], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return [f"lake build ({what}) could not run: {e}"]
    if proc.returncode != 0:
        return [f"lake build ({what}) failed ({proc.returncode}):\n{(proc.stdout + proc.stderr).rstrip()}"]
    return []


def cache_failure(lean_dir: Path) -> list[str]:
    """The failure line of the check that the Mathlib build of the Lake project `lean_dir` is current, in a
    list, or an empty list. The check is `lake build --no-build Mathlib` with `lean_dir` as the working
    directory, and the empty list stands for its exit code 0. Another exit code is the line
    `lake build --no-build Mathlib failed (<code>):` with the output of `lake`, and a `lake` that cannot run
    or runs `pa.TIMEOUT_S` seconds is the line `lake build --no-build Mathlib could not run: <error>`."""
    try:
        proc = pa.run_lake(CACHE_CHECK, lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return [f"lake {' '.join(CACHE_CHECK)} could not run: {e}"]
    if proc.returncode != 0:
        return [f"lake {' '.join(CACHE_CHECK)} failed ({proc.returncode}):\n{(proc.stdout + proc.stderr).rstrip()}"]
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
    """`with_plants` for the one target `lib` and the one plant of `root_file`, `original`, `imported`,
    `module` and `text`."""
    return with_plants(lean_dir, [lib], [Plant(root_file, original, imported, module, text)], steps)


def with_plants(lean_dir: Path, targets: list[str], plants: list[Plant], steps: Callable[[], T]) -> tuple[T, list[str]]:
    """Plants each module of `plants` in the Lake project `lean_dir`, in order, calls `steps` and restores the
    tree. Returns the value of `steps` and the failures of the restoring build.
    The plant of a module: its folder is made when it is missing, the module gets its text, and its root
    file, which holds `original`, gets `imported` through `replace_text`. The restoring steps: per plant, in
    order, the root file gets `original` through `replace_text`, the module is removed, and its folder is
    removed when the plant made it; then one `build` runs for `targets`, and the handler that each signal of
    `SIGNALS` had before the call is set again. Each
    restoring step runs whether or not an earlier one failed, also when a plant or `steps` raises or the
    process receives a signal of `SIGNALS`, which raises `SystemExit` with status 128 + its number
    (`terminate`); such a signal received during the restoring steps raises it, with the number of the
    first one, after the last of them. When the call ends in an exception, each
    failed restoring step, and a failed restoring build when a plant or `steps` raised or such a signal
    arrived during the restoring steps, is a note on that exception."""
    created = [not plant.module.parent.exists() for plant in plants]
    restored_build: list[str] = []

    def remove_created_dir(plant: Plant, made: bool) -> None:
        if made and plant.module.parent.exists():
            plant.module.parent.rmdir()

    def restoring_build() -> None:
        restored_build.extend(build(lean_dir, "after restoring", *targets))

    restoring: list[Callable[[], object]] = []
    for plant, made in zip(plants, created):
        restoring.append(lambda plant=plant: replace_text(plant.root_file, plant.original))
        restoring.append(lambda plant=plant: plant.module.unlink(missing_ok=True))
        restoring.append(lambda plant=plant, made=made: remove_created_dir(plant, made))
    raised: BaseException | None = None
    deferred: list[int] = []
    errors: list[BaseException] = []
    previous = {signum: signal.signal(signum, terminate) for signum in SIGNALS}

    def set_previous() -> None:
        for signum, handler in previous.items():
            signal.signal(signum, handler)

    try:
        for plant in plants:
            plant.module.parent.mkdir(exist_ok=True)
            plant.module.write_text(plant.text, encoding="utf-8")
            replace_text(plant.root_file, plant.imported)
        result = steps()
    except BaseException as e:
        raised = e
        raise
    finally:
        for signum in SIGNALS:
            signal.signal(signum, lambda number, frame: deferred.append(number))
        for step in (*restoring, restoring_build, set_previous):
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


def prepared(lean_dir: Path, name: str, lib: str, line: str, text: str) -> tuple[Plant | None, str | None]:
    """The plant of the module `<name>.ProbeSelfTest` of the library `name` of the Lake project `lean_dir`,
    and `None`; or `None` and the first failure line that applies. The module is
    `lean_dir/<name>/ProbeSelfTest.lean` with the text `text`, and the root file `lean_dir/<name>.lean` gets
    the line `line` (`with_import`); each `@L@` of `text` and of `line` is replaced by `lib`. The failure
    lines, in order: `<module>: cannot be read (<class>)` for a module path that cannot be examined;
    `<module> already exists; refusing to overwrite it` for a file, a folder or a symlink at the module path;
    `<root file>: cannot be read (<class>)`, `<root file>: missing`, the reason of `read_source` and the
    reason of `with_import` for the root file. No file is written."""
    root_file = lean_dir / f"{name}.lean"
    fixture = lean_dir / name / "ProbeSelfTest.lean"
    taken, unexamined = lakefile_names.examined(fixture, follow=False)
    if unexamined is not None:
        return None, f"{fixture}: cannot be read ({type(unexamined).__name__})"
    if taken is not None:
        return None, f"{fixture} already exists; refusing to overwrite it"
    is_file, unexamined = lakefile_names.file_there(root_file)
    if unexamined is not None:
        return None, f"{root_file}: cannot be read ({unexamined})"
    if not is_file:
        return None, f"{root_file}: missing"
    original, unread = read_source(root_file)
    if original is None:
        return None, f"{root_file}: {unread}"
    try:
        imported = with_import(original, lib, line)
    except ValueError as e:
        return None, f"{root_file}: {e}"
    return Plant(root_file, original, imported, fixture, text.replace("@L@", lib)), None


def run(root: Path) -> list[str]:
    lean_dir = root / "lean"
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return [names_failure]
    lib = names.lib
    model, unexamined_model = pa.model_map_there(root)
    if unexamined_model is not None:
        return [unexamined_model]
    planted = {name.replace("@L@", lib) for name in PLANTED}
    kind_planted = {name.replace("@L@", lib): wanted for name, wanted in KIND_PLANTED.items()}
    targets = [lib]
    sources = [(lib, IMPORT, FIXTURE)]
    if model:
        gen, gen_failure = pa.gen_library(root, lib)
        if gen is None:
            return [gen_failure]
        planted |= {name.replace("@L@", lib) for name in GEN_PLANTED}
        kind_planted |= {name.replace("@L@", lib): wanted for name, wanted in GEN_KIND_PLANTED.items()}
        targets = [gen, lib]
        sources.append((gen, GEN_IMPORT, GEN_FIXTURE))
    plants: list[Plant] = []
    for name, line, text in sources:
        plant, unfit = prepared(lean_dir, name, lib, line, text)
        if plant is None:
            return [unfit]
        plants.append(plant)
    uncached = cache_failure(lean_dir)
    if uncached:
        return uncached
    lint_build = build(lean_dir, "of the linter", names.lint)
    if lint_build:
        return lint_build

    def checked() -> tuple[list[str], list[str]]:
        failed = build(lean_dir, "with the fixture", *targets)
        return failed, [] if failed else pa.check(root)[1]

    (planted_build, failures), restored_build = with_plants(lean_dir, targets, plants, checked)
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


def plant_counts(root: Path) -> tuple[int, int]:
    """The number of axiom plants and of kind plants of the root `root`: those of `PLANTED` and of
    `KIND_PLANTED`, and in a model root (`pa.model_map_there`) also those of `GEN_PLANTED` and of
    `GEN_KIND_PLANTED`."""
    model = pa.model_map_there(root)[0]
    return (
        len(PLANTED) + (len(GEN_PLANTED) if model else 0),
        len(KIND_PLANTED) + (len(GEN_KIND_PLANTED) if model else 0),
    )


def command(root: Path) -> int:
    problems = run(root)
    for p in problems:
        print(p)
    if problems:
        print(f"probe_selftest: {len(problems)} problem(s)")
        return 1
    axioms, kind_plants = plant_counts(root)
    print(f"probe_selftest: ok ({axioms} axiom plants, {kind_plants} kind plants reported)")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
