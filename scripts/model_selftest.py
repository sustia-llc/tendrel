#!/usr/bin/env python3
"""End-to-end self-test of the form (c) probe of check_model.py against a planted Lean module.

REPO_ROOT is a model root `<R>`, as check_model.py reads it: a root whose
MODEL_MAP.md, symbolic links followed, is a regular file
(`print_axioms.model_map_there`). `<L>`, `<L>Lint` and `<L>Gen` are the
library name and the linter library name that `lakefile_names.library_names`
reads from lean/lakefile.lean, and the generated library name of
`print_axioms.gen_library`. The script prints one line, writes no file, runs
no `lake` and exits 1 for the first that applies of: `<R>/MODEL_MAP.md: missing`
for a root with no such file; `<R>/MODEL_MAP.md: cannot be read (<class>)` for
one whose MODEL_MAP.md cannot be examined; the failure line of
`library_names`; the failure line of `gen_library`;
`<path>: cannot be read (<class>)` when the fixture path
lean/<L>Gen/ModelSelfTest.lean cannot be examined;
`<path> already exists; refusing to overwrite it` when a file, a folder or a
symlink has the fixture path; and one line that names lean/<L>Gen.lean when
that file cannot be examined, is missing, cannot be read, is not UTF-8, or has
no line that starts with `public import ` and no line that is `module`.

Then runs `lake build --no-build Mathlib`. When that call does not exit 0, the
script prints the line `lake build --no-build Mathlib failed (<code>):` with
the output of `lake`, writes no file, runs no other `lake` call and exits 1;
it does the same with the line
`lake build --no-build Mathlib could not run: <error>` for a `lake` that
cannot run or runs 900 s.

Writes lean/<L>Gen/ModelSelfTest.lean, which imports `Mathlib.Basic.Nonempty`
and holds, in the namespace `<L>Gen.ModelSelfTest`, five definitions whose
value is `Classical.arbitrary _`:

- `same`, of the type `∀ {α : Type}, α → Bool → Option (Bool × α)`;
- `renamed`, of that type with the binder name `β`;
- `explicit`, of that type with the binder `(α : Type)`;
- `poly`, of that type with the binder `{α : Type _}`;
- `other`, of the type `∀ {α : Type}, α → Bool → Option (α × Bool)`.

Imports it from lean/<L>Gen.lean (after the last `public import` line, else
after the last `module` line), runs `lake build <L>Gen <L>` and then the
probe of check_model.py (`check_model.run_probe`) with the module
`<L>Gen.ModelSelfTest` in its list, so that the probe reads the constants of
that module as it reads those of `<L>Gen.FunsExternal`. Then restores
lean/<L>Gen.lean, deletes the fixture and runs `lake build <L>Gen <L>` again.
The plant and the restoring steps are those of `probe_selftest.with_plants`:
each restoring step runs whether or not an earlier one failed, also when a
step before them raises or the process receives SIGTERM, SIGHUP or SIGQUIT.

A plant is one of the five constants, under its name without a
`_private.<module>.0.` prefix and without `«` and `»`. Exit 0, printing
`model_selftest: ok (4 one-type plants reported, 1 control kept)`, when all of
these hold: the two builds succeed; `run_probe` gives the rows of the probe;
`check_model.output_failures` gives no line for them; each plant has a `FORMC`
row; each of the six pairs of `same`, `renamed`, `explicit` and `poly` has a
`SAME` row; and no `SAME` row holds `other` and another plant. A `SAME` row
that holds a constant that is no plant is not read. Exit 1 otherwise, printing
one line per problem and then `model_selftest: <n> problem(s)`. The problems,
in this order: the line of a build that fails, or the line of `run_probe`;
else the lines of `output_failures`; then
`` `<plant>`: planted with the value `Classical.arbitrary _`, expected a `FORMC` row of the probe, and it printed none``
per plant with no `FORMC` row, in the order above;
`` `<a>` and `<b>`: planted with one type, expected a `SAME` row of the probe, and it printed none``
per pair with no `SAME` row, in the order of the pairs of the list above; and
`` `<other>` and `<b>`: planted with two types, expected no `SAME` row of the probe, and it printed one``
per other plant `<b>` that a `SAME` row holds with `other`, in the order
above. Exit 2, printing the usage line on stderr, when the argument count is
not 0 or 1. Requires the Mathlib cache and an up-to-date build of `<L>Lint`.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: model_selftest.py [REPO_ROOT]
"""

from __future__ import annotations

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_model as cm  # noqa: E402
import lakefile_names  # noqa: E402
import print_axioms as pa  # noqa: E402
import probe_selftest as ps  # noqa: E402
from check_lean_source import read_source  # noqa: E402

USAGE = "Usage: model_selftest.py [REPO_ROOT]"
MODULE = "ModelSelfTest"
FIXTURE = """module

public import Mathlib.Basic.Nonempty

@[expose] public section

namespace @L@Gen.ModelSelfTest

noncomputable def same : ∀ {α : Type}, α → Bool → Option (Bool × α) :=
  Classical.arbitrary _

noncomputable def renamed : ∀ {β : Type}, β → Bool → Option (Bool × β) :=
  Classical.arbitrary _

noncomputable def explicit : ∀ (α : Type), α → Bool → Option (Bool × α) :=
  Classical.arbitrary _

noncomputable def poly : ∀ {α : Type _}, α → Bool → Option (Bool × α) :=
  Classical.arbitrary _

noncomputable def other : ∀ {α : Type}, α → Bool → Option (α × Bool) :=
  Classical.arbitrary _

end @L@Gen.ModelSelfTest

end
"""
IMPORT = "public import @L@Gen.ModelSelfTest\n"
ONE_TYPE = ("same", "renamed", "explicit", "poly")
CONTROL = "other"


def prepared(lean_dir: Path, gen: str, lib: str) -> tuple[ps.Plant | None, str | None]:
    """The plant of the module `<gen>.ModelSelfTest` of the Lake project `lean_dir`, and `None`; or `None` and
    the first failure line that applies. The module is `lean_dir/<gen>/ModelSelfTest.lean` with the text
    `FIXTURE`, and the root file `lean_dir/<gen>.lean` gets the line `IMPORT` (`ps.with_import`); each `@L@`
    of the two texts is replaced by `lib`. The failure lines, in order: `<module>: cannot be read (<class>)`
    for a module path that cannot be examined; `<module> already exists; refusing to overwrite it` for a
    file, a folder or a symlink at the module path; `<root file>: cannot be read (<class>)`,
    `<root file>: missing`, the reason of `read_source` and the reason of `ps.with_import` for the root file.
    No file is written."""
    root_file = lean_dir / f"{gen}.lean"
    fixture = lean_dir / gen / f"{MODULE}.lean"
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
        imported = ps.with_import(original, lib, IMPORT)
    except ValueError as e:
        return None, f"{root_file}: {e}"
    return ps.Plant(root_file, original, imported, fixture, FIXTURE.replace("@L@", lib)), None


def problems(result: cm.ProbeResult, module: str) -> list[str]:
    """The problems of the probe rows `result` for the plants of the module `module`, as the module docstring
    has them and in its order: the lines of `cm.output_failures`; the line of each plant with no `FORMC`
    row; the line of each pair of `ONE_TYPE` with no `SAME` row; and the line of each plant that a `SAME`
    row holds with the plant `CONTROL`. A plant is `<module>.<name>`, and the name of a row is compared
    under `pa.display_name`. A `SAME` row with a name that is no plant is not read."""
    found = cm.output_failures(result)
    formc = {pa.display_name(name) for name in result.formc}
    same = {frozenset((pa.display_name(a), pa.display_name(b))) for a, b in result.same}
    one_type = [f"{module}.{name}" for name in ONE_TYPE]
    control = f"{module}.{CONTROL}"
    found.extend(
        f"`{plant}`: planted with the value `Classical.arbitrary _`, expected a `FORMC` row of the probe, "
        "and it printed none"
        for plant in (*one_type, control)
        if plant not in formc
    )
    found.extend(
        f"`{a}` and `{b}`: planted with one type, expected a `SAME` row of the probe, and it printed none"
        for a, b in itertools.combinations(one_type, 2)
        if frozenset((a, b)) not in same
    )
    found.extend(
        f"`{control}` and `{plant}`: planted with two types, expected no `SAME` row of the probe, "
        "and it printed one"
        for plant in one_type
        if frozenset((control, plant)) in same
    )
    return found


def run(root: Path) -> list[str]:
    """The problems of the root `root`, as the module docstring has them: the one line of a root that is no
    model root, of a lakefile or of a path of the plant that does not fit, or of the Mathlib check; else the
    lines of the build with the fixture or of `cm.run_probe`, and those of the restoring build; else
    `problems` of the rows of the probe."""
    model, unexamined = pa.model_map_there(root)
    if unexamined is not None:
        return [unexamined]
    if not model:
        return [f"{root / pa.MODEL_MAP}: missing"]
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return [names_failure]
    gen, gen_failure = pa.gen_library(root, names.lib)
    if gen is None:
        return [gen_failure]
    lean_dir = root / "lean"
    plant, unfit = prepared(lean_dir, gen, names.lib)
    if plant is None:
        return [unfit]
    uncached = ps.cache_failure(lean_dir)
    if uncached:
        return uncached
    targets = [gen, names.lib]
    module = f"{gen}.{MODULE}"

    def probed() -> tuple[cm.ProbeResult | None, list[str]]:
        failed = ps.build(lean_dir, "with the fixture", *targets)
        return (None, failed) if failed else cm.run_probe(lean_dir, names.lib, gen, names.lint, [module])

    (result, unrun), restored_build = ps.with_plants(lean_dir, targets, [plant], probed)
    if result is None or restored_build:
        return unrun + restored_build
    return problems(result, module)


def command(root: Path) -> int:
    found = run(root)
    for p in found:
        print(p)
    if found:
        print(f"model_selftest: {len(found)} problem(s)")
        return 1
    print(f"model_selftest: ok ({len(ONE_TYPE)} one-type plants reported, 1 control kept)")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
