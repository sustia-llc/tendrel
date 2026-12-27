#!/usr/bin/env python3
"""End-to-end self-test of check_fingerprints.py against a planted Lean module.

`<L>` is the library name that `lakefile_names.library_names` reads from
lean/lakefile.lean. When it gives a failure line, the script prints that line,
writes no file, runs no `lake` and exits 1. It does the same with one line
that names lean/<L>.lean when that file is missing, cannot be read, is not
UTF-8, or has no line that starts with `public import ` and no line that is
`module`, and with the line
`<path> already exists; refusing to overwrite it` when a file, a folder or a
symlink has the path lean/<L>/FingerprintSelfTest.lean, and with the line
`<path>: cannot be read (<class>)`, with the class of the error, when
lean/<L>.lean or that path cannot be examined.

Then runs the build check of check_fingerprints.py
(`check_fingerprints.build_failure`), which is `lake build --no-build <L>`.
When the check gives a failure line, the script prints that line, writes no
file, runs no other `lake` call and exits 1. The line is
`lean build is stale or missing; run `env -C lean lake build <L>`:` with the
output of `lake` for an exit code other than 0, and
`could not run `lake` in <lean dir>: <error>` for a `lake` that cannot run or
runs 900 s.

Writes lean/<L>/FingerprintSelfTest.lean, a module whose `public section`
holds, in the namespace `<L>.FingerprintSelfTest`, the theorems `hypPlant`,
`binderPlant`, `overValue` and `control` and the definition `valuePlant`; the
type of `overValue` is `0 < valuePlant`. Imports it from lean/<L>.lean (after
the last `public import` line, else after the last `module` line), runs
`lake build <L>` and reads the tree with `check_fingerprints.read_tree`, with
the four theorems as the rows in place of the table of THEOREM_MAP.md. Then
writes the module again with four lines changed, runs `lake build <L>` and
reads the tree again. The four changes: `hypPlant` has the hypothesis
`0 < n` more; the binder `n` of `binderPlant` is implicit in place of
explicit; the value of `valuePlant` is 2 in place of 1; and the binder of the
hypothesis of `control` has the name `g` in place of `h`. After a build that
fails and after a read that gives a tree failure, the module is not written
again, and no later build or read runs before the restoring steps.

Then restores lean/<L>.lean, deletes the module and runs `lake build <L>`
again. Each of these restoring steps runs whether or not an earlier one
failed, also when a step before them raises or the process receives SIGTERM,
SIGHUP or SIGQUIT, which raises `SystemExit` with status 128 + the signal
number (143, 129, 131); such a signal received during the
restoring steps raises it after the last of them. Each write of lean/<L>.lean
goes to a temporary file in lean/ that `os.replace` moves onto it. When the
run ends in an exception, each failed restoring step, and a failed restoring
build when a step before the restoring steps raised or such a signal arrived
during them, is a note on that exception.

The comparison is that of check_fingerprints.py: the text that `render` gives
for the first tree, read by `parse_lock`, against the second tree by
`compare`. The script reads no THEOREM_MAP.lock and writes none.

Exit 0, printing
`fingerprint_selftest: ok (3 changed plants reported, 1 control kept)`, when
all of these hold: the two builds and the two reads succeed; the ids for which
`compare` gives a `changed` line are exactly `hypPlant`, `binderPlant` and
`valuePlant`; the `changed` line of `valuePlant` names `overValue` among its
rows; `compare` gives no other line, so none for `control` and none for
`overValue`; and the restoring build succeeds. Exit 1 otherwise, printing one
line per problem and then `fingerprint_selftest: <n> problem(s)`. The problem
lines: `lake build (<stage>) failed (<code>):` with the output of `lake`, or
`lake build (<stage>) could not run: <error>`, where `<stage>` is
`with the plant`, `with the changed plant` or `after restoring`;
`check_fingerprints.read_tree (<stage>): <failure>` per tree failure of a
read; and, with neither,
`` `<id>`: planted with a changed statement but not reported as changed by check_fingerprints ``
per plant with no `changed` line,
`` `<id>`: reported as changed by check_fingerprints but not planted with a changed statement ``
per other id with a `changed` line,
`` `<id>`: its changed line names <rows>, and the row `<id of overValue>` over it is not among them ``,
where `<rows>` is `no row` or `the row(s)` and the rows between backticks,
and `unexpected check_fingerprints failure: <line>` per line of `compare`
that is no `changed` line. Exit 2, printing the usage line on stderr, when
the argument count is not 0 or 1. Requires the Mathlib cache.

REPO_ROOT has its symbolic links resolved. It defaults to the parent of the
folder of the absolute path of this script, `.` and `..` segments removed,
symbolic links not resolved. While the script runs, a character that stdout
cannot encode is printed as a backslash escape.

Usage: fingerprint_selftest.py [REPO_ROOT]
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_fingerprints as cf  # noqa: E402
import lakefile_names  # noqa: E402
import probe_selftest as ps  # noqa: E402
from check_lean_source import read_source  # noqa: E402

USAGE = "Usage: fingerprint_selftest.py [REPO_ROOT]"
NAME = "fingerprint_selftest"
CHANGED_RE = re.compile(
    re.escape(cf.LOCK) + r":[0-9]+: changed: `([^`]+)`: the hash is \S+ in the file and \S+ in the tree; "
    r"rows whose closure holds it: (.*)"
)
ROW_RE = re.compile(r"`([^`]+)`")

MODULE = """module

public import Mathlib.Init

public section

namespace @L@.FingerprintSelfTest

theorem hypPlant (n : Nat) : n + 0 = n := Nat.add_zero n

theorem binderPlant (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h

def valuePlant : Nat := 1

theorem overValue : 0 < valuePlant := by decide

theorem control (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h

end @L@.FingerprintSelfTest

end
"""
CHANGES = {
    "theorem hypPlant (n : Nat) : n + 0 = n := Nat.add_zero n": (
        "theorem hypPlant (n : Nat) (_h : 0 < n) : n + 0 = n := Nat.add_zero n"
    ),
    "theorem binderPlant (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h": (
        "theorem binderPlant {n : Nat} (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h"
    ),
    "def valuePlant : Nat := 1": "def valuePlant : Nat := 2",
    "theorem control (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h": (
        "theorem control (n : Nat) (g : 0 < n) : n ≠ 0 := Nat.ne_of_gt g"
    ),
}
IMPORT = "public import @L@.FingerprintSelfTest\n"
ROWS = (
    "@L@.FingerprintSelfTest.hypPlant",
    "@L@.FingerprintSelfTest.binderPlant",
    "@L@.FingerprintSelfTest.overValue",
    "@L@.FingerprintSelfTest.control",
)
CHANGED = (
    "@L@.FingerprintSelfTest.hypPlant",
    "@L@.FingerprintSelfTest.binderPlant",
    "@L@.FingerprintSelfTest.valuePlant",
)
VALUE = "@L@.FingerprintSelfTest.valuePlant"
OVER = "@L@.FingerprintSelfTest.overValue"
CONTROLS = ("@L@.FingerprintSelfTest.control",)
FIRST, SECOND = "with the plant", "with the changed plant"


def changed_module() -> str:
    """`MODULE` with each line that is a key of `CHANGES` replaced by its value. The lines are the texts between
    the `"\\n"` characters of `MODULE`."""
    return "\n".join(CHANGES.get(line, line) for line in MODULE.split("\n"))


def changed_lines(failures: list[str]) -> dict[str, list[str]]:
    """The rows that each `changed` line of `failures` names, by the id of the line. A `changed` line is, in
    full, `THEOREM_MAP.lock:<digits>: changed: `<id>`: the hash is <word> in the file and <word> in the tree;
    rows whose closure holds it: <rest>`, with an id of one character or more that holds no backtick; its rows
    are the texts of `<rest>` between two backticks. Each other failure names no id."""
    found: dict[str, list[str]] = {}
    for failure in failures:
        m = CHANGED_RE.fullmatch(failure)
        if m:
            found[m.group(1)] = ROW_RE.findall(m.group(2))
    return found


def comparison_problems(failures: list[str], lib: str) -> list[str]:
    """The problems of the lines `failures` of `cf.compare` for the plants of the library `lib`, in this order:
    per id of `CHANGED`, in its order, with no `changed` line (`changed_lines`), one problem; per other id
    with a `changed` line, in sorted order, one problem; one problem when `VALUE` has a `changed` line whose
    rows do not hold `OVER`; and one problem per line of `failures`, in its order, that is no `changed`
    line. `@L@` in the ids is `lib`."""
    planted = [name.replace("@L@", lib) for name in CHANGED]
    value, over = VALUE.replace("@L@", lib), OVER.replace("@L@", lib)
    found = changed_lines(failures)
    problems = [
        f"`{name}`: planted with a changed statement but not reported as changed by check_fingerprints"
        for name in planted
        if name not in found
    ]
    problems.extend(
        f"`{name}`: reported as changed by check_fingerprints but not planted with a changed statement"
        for name in sorted(set(found) - set(planted))
    )
    if value in found and over not in found[value]:
        rows = ", ".join(f"`{row}`" for row in found[value])
        named = f"the row(s) {rows}" if rows else "no row"
        problems.append(f"`{value}`: its changed line names {named}, and the row `{over}` over it is not among them")
    problems.extend(f"unexpected check_fingerprints failure: {f}" for f in failures if not changed_lines([f]))
    return problems


def run(root: Path) -> list[str]:
    lean_dir = root / "lean"
    names, names_failure = lakefile_names.library_names(root)
    if names is None:
        return [names_failure]
    lib = names.lib
    rows = [name.replace("@L@", lib) for name in ROWS]
    root_file = lean_dir / f"{lib}.lean"
    module = lean_dir / lib / "FingerprintSelfTest.lean"
    taken, unexamined = lakefile_names.examined(module, follow=False)
    if unexamined is not None:
        return [f"{module}: cannot be read ({type(unexamined).__name__})"]
    if taken is not None:
        return [f"{module} already exists; refusing to overwrite it"]
    is_file, unexamined = lakefile_names.file_there(root_file)
    if unexamined is not None:
        return [f"{root_file}: cannot be read ({unexamined})"]
    if not is_file:
        return [f"{root_file}: missing"]
    original, unread = read_source(root_file)
    if original is None:
        return [f"{root_file}: {unread}"]
    try:
        imported = ps.with_import(original, lib, IMPORT)
    except ValueError as e:
        return [f"{root_file}: {e}"]
    unbuilt = cf.build_failure(lean_dir, lib)
    if unbuilt is not None:
        return [unbuilt]
    staged: list[str] = []

    def read(what: str) -> cf.Tree | None:
        failed = ps.build(lean_dir, what, lib)
        if failed:
            staged.extend(failed)
            return None
        tree, failures = cf.read_tree(root, row_ids=rows)
        if tree is None:
            staged.extend(f"check_fingerprints.read_tree ({what}): {failure}" for failure in failures)
        return tree

    def read_both() -> tuple[cf.Tree | None, cf.Tree | None]:
        first = read(FIRST)
        if first is None:
            return None, None
        module.write_text(changed_module().replace("@L@", lib), encoding="utf-8")
        return first, read(SECOND)

    (before, after), restored_build = ps.with_plant(
        lean_dir, lib, root_file, original, imported, module, MODULE.replace("@L@", lib), read_both
    )
    if before is None or after is None or restored_build:
        return staged + restored_build
    lock = cf.parse_lock(cf.render(before.header, before.lines))
    return comparison_problems(cf.compare(after, lock), lib)


def command(root: Path) -> int:
    problems = run(root)
    for p in problems:
        print(p)
    if problems:
        print(f"{NAME}: {len(problems)} problem(s)")
        return 1
    print(f"{NAME}: ok ({len(CHANGED)} changed plants reported, {len(CONTROLS)} control kept)")
    return 0


def main(argv: list[str]) -> int:
    return lakefile_names.run_script(argv, __file__, USAGE, 0, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
