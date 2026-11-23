#!/usr/bin/env python3
"""End-to-end self-test of print_axioms.py against a planted Lean module.

Writes lean/Tendrel/ProbeSelfTest.lean (constants built with `sorry` and
`native_decide`, plus a clean theorem), imports it from lean/Tendrel.lean
(after the last `public import` line, else after the last `module` line), runs
`lake build TendrelLint`, then `lake build Tendrel` and print_axioms.check,
then restores lean/Tendrel.lean, deletes the fixture and runs
`lake build Tendrel` again. Each of these restoring steps runs whether or not
an earlier one failed, also when a step before them raises or the process
receives SIGTERM, which raises `SystemExit` with status 143; a SIGTERM
received during the restoring steps raises it after the last of them. Each
write of lean/Tendrel.lean goes to a temporary file in lean/ that
`os.replace` moves onto it. When the run ends in an exception, each failed
restoring step, and a failed restoring build when a step before the restoring
steps raised or SIGTERM arrived during them, is a note on that exception.
Refuses to run when the fixture path already exists. Exit 0 when the probe reports a
disallowed-axiom failure for exactly the planted constants and nothing else,
and the restoring build succeeds; exit 1 otherwise. Requires the Mathlib
cache.

Usage: probe_selftest.py [REPO_ROOT]
"""

from __future__ import annotations

import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import print_axioms as pa  # noqa: E402

FIXTURE = """module

public import Mathlib.Init

namespace Tendrel.ProbeSelfTest

theorem outsideSorry : (1 : Nat) = 2 := sorry

private theorem privSorry : (3 : Nat) = 4 := sorry

def defSorry : Nat := sorry

end Tendrel.ProbeSelfTest

public section

namespace Tendrel.ProbeSelfTest

structure Box where
  n : Nat

instance : Inhabited Box := ⟨⟨sorry⟩⟩

theorem pubSorry : (5 : Nat) = 6 := sorry

theorem nativeThm : (10 : Nat) < 11 := by native_decide

theorem clean (p : Prop) : p ∨ ¬p := Classical.em p

end Tendrel.ProbeSelfTest

end
"""
IMPORT = "public import Tendrel.ProbeSelfTest\n"
PLANTED = {
    "Tendrel.ProbeSelfTest.outsideSorry",
    "Tendrel.ProbeSelfTest.privSorry",
    "Tendrel.ProbeSelfTest.defSorry",
    "Tendrel.ProbeSelfTest.instInhabitedBox",
    "Tendrel.ProbeSelfTest.pubSorry",
    "Tendrel.ProbeSelfTest.nativeThm",
}


def with_import(root_src: str) -> str:
    """`root_src` with the line `IMPORT` after its last line that starts with `public import `, else, when it has
    no such line, after its last line that is `module`. Raises `ValueError` when it has neither line."""
    lines = root_src.splitlines(keepends=True)
    anchors = [i for i, line in enumerate(lines) if line.startswith("public import ")]
    if not anchors:
        anchors = [i for i, line in enumerate(lines) if line.strip() == "module"]
    if not anchors:
        raise ValueError("the root file has no `public import` line and no `module` line")
    last = max(anchors)
    return "".join([*lines[: last + 1], IMPORT, *lines[last + 1 :]])


def flagged(failures: list[str]) -> set[str]:
    """The constant named by each disallowed-axiom failure of `failures`, cut at its first `._native.`."""
    names = set()
    for f in failures:
        if ": depends on " in f and f.startswith("`"):
            names.add(f[1 : f.index("`", 1)].split("._native.")[0])
    return names


def terminate(signum: int, frame: object) -> None:
    """The SIGTERM handler during `run`: raises `SystemExit` with status 128 + `signum`."""
    raise SystemExit(128 + signum)


def replace_text(path: Path, text: str) -> None:
    """Writes `text` to the existing file `path`: to a temporary file in the directory of `path`, given the
    permission bits of `path`, which `os.replace` then moves onto `path`. When a step raises, `path` keeps its
    content and the temporary file is removed."""
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        shutil.copymode(path, tmp)
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def build(lean_dir: Path, what: str, target: str = "Tendrel") -> list[str]:
    try:
        proc = pa.run_lake(["build", target], lean_dir)
    except (OSError, subprocess.TimeoutExpired) as e:
        return [f"lake build ({what}) could not run: {e}"]
    if proc.returncode != 0:
        return [f"lake build ({what}) failed ({proc.returncode}):\n{(proc.stdout + proc.stderr).rstrip()}"]
    return []


def run(root: Path) -> list[str]:
    lean_dir = root / "lean"
    root_file = lean_dir / "Tendrel.lean"
    fixture = lean_dir / "Tendrel" / "ProbeSelfTest.lean"
    if fixture.exists():
        return [f"{fixture} already exists; refusing to overwrite it"]
    lint_build = build(lean_dir, "of the linter", "TendrelLint")
    if lint_build:
        return lint_build
    original = root_file.read_text(encoding="utf-8")
    created_dir = not fixture.parent.exists()
    restored_build: list[str] = []

    def remove_created_dir() -> None:
        if created_dir and fixture.parent.exists():
            fixture.parent.rmdir()

    def restoring_build() -> None:
        restored_build.extend(build(lean_dir, "after restoring"))

    raised: BaseException | None = None
    deferred: list[int] = []
    errors: list[BaseException] = []
    previous = signal.signal(signal.SIGTERM, terminate)
    try:
        fixture.parent.mkdir(exist_ok=True)
        fixture.write_text(FIXTURE, encoding="utf-8")
        replace_text(root_file, with_import(original))
        planted_build = build(lean_dir, "with the fixture")
        failures = [] if planted_build else pa.check(root)[1]
    except BaseException as e:
        raised = e
        raise
    finally:
        signal.signal(signal.SIGTERM, lambda signum, frame: deferred.append(signum))
        for step in (
            lambda: replace_text(root_file, original),
            lambda: fixture.unlink(missing_ok=True),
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
    if planted_build or restored_build:
        return planted_build + restored_build
    problems: list[str] = []
    got = flagged(failures)
    for name in sorted(PLANTED - got):
        problems.append(f"`{name}`: planted but not reported by print_axioms")
    for name in sorted(got - PLANTED):
        problems.append(f"`{name}`: reported by print_axioms but not planted")
    others = [f for f in failures if ": depends on " not in f]
    problems.extend(f"unexpected print_axioms failure: {f}" for f in others)
    return problems


def main(argv: list[str]) -> int:
    root = Path(argv[1]).resolve() if len(argv) > 1 else Path(__file__).resolve().parent.parent
    problems = run(root)
    for p in problems:
        print(p)
    if problems:
        print(f"probe_selftest: {len(problems)} problem(s)")
        return 1
    print(f"probe_selftest: ok ({len(PLANTED)} planted constants reported)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
