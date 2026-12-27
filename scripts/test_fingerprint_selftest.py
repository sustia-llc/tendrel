#!/usr/bin/env python3
"""Unit tests for fingerprint_selftest (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import os
import signal
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import NamedTuple
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fingerprint_selftest as fs  # noqa: E402
from test_lakefile_names import ascii_stdout, denied, linked_lean, linked_script, tree_bytes, write_lakefile  # noqa: E402
from test_probe_selftest import FakeLake as BuildLake  # noqa: E402

LIB = "Demo"
CHECK = ["build", "--no-build", "Demo"]
STALE = "lean build is stale or missing; run `env -C lean lake build Demo`:\nouterr"
NS = "Demo.FingerprintSelfTest"
HYP, BINDER, VALUE, OVER, CONTROL = (f"{NS}.{name}" for name in ("hypPlant", "binderPlant", "valuePlant", "overValue", "control"))
ROW_IDS = [HYP, BINDER, OVER, CONTROL]
IMPORT = "public import Demo.FingerprintSelfTest\n"
ROOT_SOURCE = "module\n\npublic import Demo.Sub.Leaf\n"
LEAN_FILES = ["Demo.lean", "lakefile.lean"]
OK = "fingerprint_selftest: ok (3 changed plants reported, 1 control kept)\n"
FIRST_TEXT = """module

public import Mathlib.Init

public section

namespace Demo.FingerprintSelfTest

theorem hypPlant (n : Nat) : n + 0 = n := Nat.add_zero n

theorem binderPlant (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h

def valuePlant : Nat := 1

theorem overValue : 0 < valuePlant := by decide

theorem control (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h

end Demo.FingerprintSelfTest

end
"""
SECOND_TEXT = """module

public import Mathlib.Init

public section

namespace Demo.FingerprintSelfTest

theorem hypPlant (n : Nat) (_h : 0 < n) : n + 0 = n := Nat.add_zero n

theorem binderPlant {n : Nat} (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h

def valuePlant : Nat := 2

theorem overValue : 0 < valuePlant := by decide

theorem control (n : Nat) (g : 0 < n) : n ≠ 0 := Nat.ne_of_gt g

end Demo.FingerprintSelfTest

end
"""
HEADER = ["# lean-bridge fingerprints 1", "# lean leanprover/lean4:v4.36.0", "# mathlib v4.36.0 " + "0" * 40]
BEFORE = {
    HYP: ("theorem", "11", "∀ (n : Nat), n + 0 = n"),
    BINDER: ("theorem", "12", "∀ (n : Nat), 0 < n → n ≠ 0"),
    VALUE: ("def", "13", "Nat"),
    OVER: ("theorem", "14", f"0 < {VALUE}"),
    CONTROL: ("theorem", "15", "∀ (n : Nat), 0 < n → n ≠ 0"),
}
AFTER = {
    **BEFORE,
    HYP: ("theorem", "21", "∀ (n : Nat), 0 < n → n + 0 = n"),
    BINDER: ("theorem", "22", "∀ {n : Nat}, 0 < n → n ≠ 0"),
    VALUE: ("def", "23", "Nat"),
}
DEPS = {HYP: (), BINDER: (), VALUE: (), OVER: (VALUE,), CONTROL: ()}
NUMBER = {BINDER: 4, CONTROL: 5, HYP: 6, OVER: 7, VALUE: 8}


def tree(
    lines: dict[str, tuple[str, str, str]] | None = None,
    deps: dict[str, tuple[str, ...]] | None = None,
    header: list[str] | None = None,
) -> fs.cf.Tree:
    """The tree with the header `header`, `HEADER` by default, the lines `lines` (id → kind, hash, print),
    `AFTER` by default, the `deps` `deps`, `DEPS` by default, and the four theorems as the rows."""
    fields = AFTER if lines is None else lines
    members = {member_id: fs.cf.Line(member_id, *rest) for member_id, rest in fields.items()}
    return fs.cf.Tree(list(HEADER if header is None else header), members, dict(DEPS if deps is None else deps), {row: row for row in ROW_IDS})


def changed(name: str, in_file: str, in_tree: str, *rows: str) -> str:
    """The `changed` line of `cf.compare` for the id `name` at its line of `NUMBER`."""
    held = ", ".join(f"`{row}`" for row in rows)
    return f"THEOREM_MAP.lock:{NUMBER[name]}: changed: `{name}`: the hash is {in_file} in the file and {in_tree} in the tree; rows whose closure holds it: {held}"


CHANGED_LINES = [changed(BINDER, "12", "22", BINDER), changed(HYP, "11", "21", HYP), changed(VALUE, "13", "23", OVER)]


def not_reported(name: str) -> str:
    return f"`{name}`: planted with a changed statement but not reported as changed by check_fingerprints"


def not_planted(name: str) -> str:
    return f"`{name}`: reported as changed by check_fingerprints but not planted with a changed statement"


def not_over(named: str, lib: str = LIB) -> str:
    return f"`{lib}.FingerprintSelfTest.valuePlant`: its changed line names {named}, and the row `{lib}.FingerprintSelfTest.overValue` over it is not among them"


def unexpected(line: str) -> str:
    return f"unexpected check_fingerprints failure: {line}"


class FakeRead:
    """A `read_tree` that records each call and returns `results[k]` for call `k`, or raises it when it is an
    exception. A result that is a tree stands for that tree and no failure, and a list for no tree and those
    failures."""

    def __init__(self, *results: object) -> None:
        self.results = results
        self.calls: list[tuple[Path, tuple[str, ...], list[str] | None]] = []

    def __call__(self, root: Path, shown: tuple[str, ...] = (), row_ids: list[str] | None = None) -> tuple[object, list[str]]:
        self.calls.append((root, tuple(shown), None if row_ids is None else list(row_ids)))
        result = self.results[len(self.calls) - 1]
        if isinstance(result, BaseException):
            raise result
        return (None, result) if isinstance(result, list) else (result, [])


def reads(after: object = None, before: object = None) -> FakeRead:
    """A `FakeRead` whose first result is `before`, the tree of `BEFORE` by default, and whose second is
    `after`, the tree of `AFTER` by default."""
    return FakeRead(tree(BEFORE) if before is None else before, tree() if after is None else after)


class FakeLake(BuildLake):
    """A `FakeLake` of `test_probe_selftest` for each call that is no build check. A build check is a call whose
    first two arguments are `build` and `--no-build`. It is added to `checks`, with its folder, and not to
    `calls`, and it returns the exit code `fresh` with the stdout `out` and the stderr `err`."""

    def __init__(self, returncode: int = 0, returncodes: dict[int, int] | None = None, fresh: int = 0) -> None:
        super().__init__(returncode, returncodes)
        self.fresh = fresh
        self.checks: list[tuple[list[str], Path]] = []

    def __call__(self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        if args[:2] == CHECK[:2]:
            self.checks.append((args, lean_dir))
            return subprocess.CompletedProcess(["lake", *args], self.fresh, "out", "err")
        return super().__call__(args, lean_dir, env)


class SeeingLake(FakeLake):
    """A `FakeLake` that records, at each call, the text of the module of the library `lib`, `None` when the
    path does not exist, and the text of the root file: in `at_check` for a build check, and in `seen` for
    each other call."""

    def __init__(self, returncode: int = 0, returncodes: dict[int, int] | None = None, lib: str = LIB, fresh: int = 0) -> None:
        super().__init__(returncode, returncodes, fresh)
        self.lib = lib
        self.seen: list[tuple[str | None, str]] = []
        self.at_check: list[tuple[str | None, str]] = []

    def __call__(self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        module = lean_dir / self.lib / "FingerprintSelfTest.lean"
        text = module.read_text(encoding="utf-8") if module.exists() else None
        state = (text, (lean_dir / f"{self.lib}.lean").read_text(encoding="utf-8"))
        (self.at_check if args[:2] == CHECK[:2] else self.seen).append(state)
        return super().__call__(args, lean_dir, env)


SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT)


class Case(NamedTuple):
    """What `fs.run` returned or raised, the root, `lean/Demo.lean` and the names under `lean/` afterwards,
    whether each signal of `SIGNALS` has afterwards the handler that `run_in_tree` set before the run, and the
    signals that those handlers got."""

    outcome: object
    root: Path
    restored: str
    leftovers: list[str]
    handler: bool
    unhandled: list[int]


def run_in_tree(lake: object, read: object, source: str = ROOT_SOURCE) -> Case:
    """`fs.run` on a tree holding `lean/Demo.lean` = `source`, with `pa.run_lake` = `lake`, `cf.read_tree`
    = `read` and a handler of this function for each signal of `SIGNALS`."""
    unhandled: list[int] = []
    marks = {signum: (lambda number, frame: unhandled.append(number)) for signum in SIGNALS}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        lean = write_lakefile(root).parent
        root_file = lean / "Demo.lean"
        root_file.write_text(source, encoding="utf-8")
        before = {signum: signal.signal(signum, marks[signum]) for signum in SIGNALS}
        try:
            with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                outcome: object = fs.run(root)
        except BaseException as e:
            outcome = e
        finally:
            handler = all(signal.getsignal(signum) is marks[signum] for signum in SIGNALS)
            for signum, was in before.items():
                signal.signal(signum, was)
        restored = root_file.read_text(encoding="utf-8")
        leftovers = sorted(p.name for p in lean.iterdir())
    return Case(outcome, root, restored, leftovers, handler, unhandled)


class Restored(unittest.TestCase):
    def assert_restored(self, case: Case, source: str = ROOT_SOURCE) -> None:
        self.assertEqual(case.restored, source, f"lean/Demo.lean after run: expected {source!r}, observed {case.restored!r}")
        self.assertEqual(case.leftovers, LEAN_FILES, f"lean/ after run: expected {LEAN_FILES}, observed {case.leftovers}")
        self.assertIs(case.handler, True, f"expected the handler of before the run for each of {[s.name for s in SIGNALS]}, observed another one")
        self.assertEqual(case.unhandled, [], f"expected no signal at the handlers of before the run, observed {case.unhandled}")

    def assert_problems(self, after: object, expected: list[str], before: object = None) -> None:
        """`fs.run` with the two trees `before` and `after` returns `expected` and restores the tree."""
        lake, read = FakeLake(0), reads(after, before)
        case = run_in_tree(lake, read)
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        got = (lake.calls, len(read.calls))
        self.assertEqual(got, ([["build", "Demo"]] * 3, 2), f"lake calls and reads: expected three builds and 2, observed {got}")
        self.assert_restored(case)


class Module(unittest.TestCase):
    def test_module_and_changed_module_of_the_library_are_the_two_texts(self) -> None:
        got = fs.MODULE.replace("@L@", LIB)
        self.assertEqual(got, FIRST_TEXT, f"the module: expected {FIRST_TEXT!r}, observed {got!r}")
        got = fs.changed_module().replace("@L@", LIB)
        self.assertEqual(got, SECOND_TEXT, f"the changed module: expected {SECOND_TEXT!r}, observed {got!r}")

    def test_changed_module_differs_in_four_lines_one_per_plant_and_the_line_of_the_theorem_over_the_definition_is_kept(self) -> None:
        first, second = fs.MODULE.split("\n"), fs.changed_module().split("\n")
        self.assertEqual(len(second), len(first), f"expected {len(first)} lines, observed {len(second)}")
        got = [(a, b) for a, b in zip(first, second) if a != b]
        expected = [
            ("theorem hypPlant (n : Nat) : n + 0 = n := Nat.add_zero n", "theorem hypPlant (n : Nat) (_h : 0 < n) : n + 0 = n := Nat.add_zero n"),
            ("theorem binderPlant (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h", "theorem binderPlant {n : Nat} (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h"),
            ("def valuePlant : Nat := 1", "def valuePlant : Nat := 2"),
            ("theorem control (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.ne_of_gt h", "theorem control (n : Nat) (g : 0 < n) : n ≠ 0 := Nat.ne_of_gt g"),
        ]
        self.assertEqual(got, expected, f"the changed lines: expected {expected!r}, observed {got!r}")
        over = "theorem overValue : 0 < valuePlant := by decide"
        got_over = (first.count(over), second.count(over))
        self.assertEqual(got_over, (1, 1), f"{over!r} in the two texts: expected (1, 1), observed {got_over}")

    def test_rows_are_the_four_theorems_and_the_changed_plants_are_the_two_theorems_and_the_definition(self) -> None:
        got = tuple([name.replace("@L@", LIB) for name in names] for names in (fs.ROWS, fs.CHANGED, fs.CONTROLS))
        expected = ([HYP, BINDER, OVER, CONTROL], [HYP, BINDER, VALUE], [CONTROL])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        got_pair = (fs.VALUE.replace("@L@", LIB), fs.OVER.replace("@L@", LIB))
        self.assertEqual(got_pair, (VALUE, OVER), f"expected {(VALUE, OVER)!r}, observed {got_pair!r}")


class WithImport(unittest.TestCase):
    def test_import_goes_where_the_import_of_probe_selftest_goes(self) -> None:
        for source, expected in (
            ("module\n\npublic import A\npublic import B\n\n/-! doc -/\n", "module\n\npublic import A\npublic import B\n" + IMPORT + "\n/-! doc -/\n"),
            ("/-\nheader\n-/\nmodule\n\n/-!\n# Demo\n-/\n", "/-\nheader\n-/\nmodule\n" + IMPORT + "\n/-!\n# Demo\n-/\n"),
            ("module\n\npublic import A", "module\n\npublic import A\n" + IMPORT),
            ("module", "module\n" + IMPORT),
            ("module\r\npublic import A\r\n\r\n", "module\r\npublic import A\r\n" + IMPORT + "\r\n"),
            ("module\n\npublic section\n", "module\n" + IMPORT + "\npublic section\n"),
        ):
            with self.subTest(source=source):
                got = fs.ps.with_import(source, LIB, fs.IMPORT)
                self.assertEqual(got, expected, f"{source!r}: expected {expected!r}, observed {got!r}")

    def test_root_that_holds_the_import_line_of_probe_selftest_keeps_it(self) -> None:
        probe, probe_ = "public import Demo.ProbeSelfTest\n", "public import Demo_.ProbeSelfTest\n"
        for source, expected in (
            ("module\n" + probe + "\ndef x := 1\n", "module\n" + probe + IMPORT + "\ndef x := 1\n"),
            ("module\n" + probe + "public import A\n", "module\n" + probe + "public import A\n" + IMPORT),
            ("module\n" + probe + probe_ + "-- " + probe, "module\n" + probe + probe_ + IMPORT + "-- " + probe),
            ("module\n-- " + probe + "-- " + probe_, "module\n" + IMPORT + "-- " + probe + "-- " + probe_),
        ):
            with self.subTest(source=source):
                got = fs.ps.with_import(source, LIB, fs.IMPORT)
                self.assertEqual(got, expected, f"{source!r}: expected {expected!r}, observed {got!r}")

    def test_library_name_is_the_first_part_of_the_imported_module(self) -> None:
        got = fs.ps.with_import("module\n", "Other", fs.IMPORT)
        expected = "module\npublic import Other.FingerprintSelfTest\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_root_with_no_import_line_and_no_module_line_raises(self) -> None:
        with self.assertRaisesRegex(ValueError, "no `public import` line and no `module` line"):
            fs.ps.with_import("/-! doc -/\n", LIB, fs.IMPORT)


class ChangedLines(unittest.TestCase):
    def test_ids_and_rows_of_the_changed_lines_of_compare(self) -> None:
        lock = fs.cf.parse_lock(fs.cf.render(HEADER, tree(BEFORE).lines))
        deps = {**DEPS, HYP: (VALUE,), CONTROL: (OVER,)}
        failures = fs.cf.compare(tree(deps=deps), lock)
        expected_failures = [changed(BINDER, "12", "22", BINDER), changed(HYP, "11", "21", HYP), changed(VALUE, "13", "23", HYP, OVER, CONTROL)]
        self.assertEqual(failures, expected_failures, f"the lines of compare: expected {expected_failures!r}, observed {failures!r}")
        got = fs.changed_lines(failures)
        expected = {BINDER: [BINDER], HYP: [HYP], VALUE: [HYP, OVER, CONTROL]}
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_changed_line_with_no_row_names_its_id_and_no_row(self) -> None:
        got = fs.changed_lines([changed(VALUE, "13", "23")])
        self.assertEqual(got, {VALUE: []}, f"expected {({VALUE: []})!r}, observed {got!r}")

    def test_line_that_is_not_of_the_changed_form_names_no_id(self) -> None:
        kept = changed(HYP, "11", "21", HYP)
        for failure in (
            f"THEOREM_MAP.lock:5: stale: `{CONTROL}`: the print is `a` in the file and `b` in the tree",
            f"THEOREM_MAP.lock: no tracked line: `{CONTROL}` (theorem, hash 15)",
            f"THEOREM_MAP.lock:5: no statement: `{CONTROL}` is no member of the closure",
            "THEOREM_MAP.lock:2: stale: the header line is `# lean a`, and the tree gives `# lean b`",
            "THEOREM_MAP.lock:1: format 2, and this script reads and writes format 1; no line is compared",
            "note: " + changed(CONTROL, "15", "25", CONTROL),
            changed(CONTROL, "15", "25", CONTROL).replace("THEOREM_MAP.lock:5", "THEOREM_MAP.lock"),
            changed(CONTROL, "15", "25", CONTROL).replace(": changed: ", ": stale: "),
            changed(CONTROL, "15", "25", CONTROL).replace(f"`{CONTROL}`: the hash", "``: the hash"),
            changed(CONTROL, "15", "25", CONTROL).replace("; rows whose closure holds it: ", "; rows: "),
            "lean exited 1:\n" + changed(CONTROL, "15", "25", CONTROL),
        ):
            with self.subTest(failure=failure):
                got = fs.changed_lines([failure, kept])
                self.assertEqual(got, {HYP: [HYP]}, f"{failure!r}: expected {({HYP: [HYP]})!r}, observed {got!r}")


class Comparison(unittest.TestCase):
    def test_changed_lines_of_the_three_plants_with_the_theorem_over_the_definition_are_no_problem(self) -> None:
        got = fs.comparison_problems(CHANGED_LINES, LIB)
        self.assertEqual(got, [], f"expected [], observed {got!r}")
        got = fs.comparison_problems([*CHANGED_LINES[:2], changed(VALUE, "13", "23", CONTROL, OVER, HYP)], LIB)
        self.assertEqual(got, [], f"three rows over the definition: expected [], observed {got!r}")

    def test_plant_with_no_changed_line_is_one_problem(self) -> None:
        for name in (HYP, BINDER, VALUE):
            with self.subTest(name=name):
                got = fs.comparison_problems([f for f in CHANGED_LINES if f"`{name}`: the hash" not in f], LIB)
                self.assertEqual(got, [not_reported(name)], f"expected {[not_reported(name)]!r}, observed {got!r}")
        got = fs.comparison_problems([], LIB)
        expected = [not_reported(HYP), not_reported(BINDER), not_reported(VALUE)]
        self.assertEqual(got, expected, f"no line: expected {expected!r}, observed {got!r}")

    def test_changed_line_of_the_control_of_the_theorem_over_the_definition_or_of_another_id_is_one_problem(self) -> None:
        for name in (CONTROL, OVER, f"{NS}.other", "Demo.one", "Other.FingerprintSelfTest.hypPlant"):
            with self.subTest(name=name):
                line = changed(HYP, "1", "2", name).replace(f"`{HYP}`: the hash", f"`{name}`: the hash")
                got = fs.comparison_problems([*CHANGED_LINES, line], LIB)
                self.assertEqual(got, [not_planted(name)], f"expected {[not_planted(name)]!r}, observed {got!r}")

    def test_changed_line_of_the_definition_that_does_not_name_the_theorem_over_it_is_one_problem(self) -> None:
        for rows, named in (
            ((), "no row"),
            ((CONTROL,), f"the row(s) `{CONTROL}`"),
            ((HYP, VALUE), f"the row(s) `{HYP}`, `{VALUE}`"),
            ((OVER + "X",), f"the row(s) `{OVER}X`"),
        ):
            with self.subTest(rows=rows):
                got = fs.comparison_problems([*CHANGED_LINES[:2], changed(VALUE, "13", "23", *rows)], LIB)
                self.assertEqual(got, [not_over(named)], f"expected {[not_over(named)]!r}, observed {got!r}")

    def test_line_of_compare_that_is_no_changed_line_is_one_problem(self) -> None:
        for line in (
            f"THEOREM_MAP.lock:5: stale: `{CONTROL}`: the print is `a` in the file and `b` in the tree",
            f"THEOREM_MAP.lock: no tracked line: `{NS}.more` (theorem, hash 15)",
            f"THEOREM_MAP.lock:5: no statement: `{CONTROL}` is no member of the closure",
            "THEOREM_MAP.lock:2: stale: the header line is `# lean a`, and the tree gives `# lean b`",
            "THEOREM_MAP.lock:1: format 2, and this script reads and writes format 1; no line is compared",
        ):
            with self.subTest(line=line):
                got = fs.comparison_problems([*CHANGED_LINES, line], LIB)
                self.assertEqual(got, [unexpected(line)], f"expected {[unexpected(line)]!r}, observed {got!r}")

    def test_problems_are_the_plants_then_the_other_ids_then_the_rows_of_the_definition_then_the_other_lines(self) -> None:
        stale = f"THEOREM_MAP.lock:5: stale: `{CONTROL}`: the kind is `def` in the file and `theorem` in the tree"
        missing = f"THEOREM_MAP.lock: no tracked line: `{NS}.more` (theorem, hash 15)"
        lines = [missing, changed(OVER, "14", "24", OVER), changed(CONTROL, "15", "25", CONTROL), stale, changed(VALUE, "13", "23", HYP)]
        got = fs.comparison_problems(lines, LIB)
        expected = [
            not_reported(HYP),
            not_reported(BINDER),
            not_planted(CONTROL),
            not_planted(OVER),
            not_over(f"the row(s) `{HYP}`"),
            unexpected(missing),
            unexpected(stale),
        ]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_plants_of_another_library_name_are_not_the_plants(self) -> None:
        got = fs.comparison_problems(CHANGED_LINES, "Other")
        expected = [not_reported(f"Other.FingerprintSelfTest.{name}") for name in ("hypPlant", "binderPlant", "valuePlant")]
        expected += [not_planted(name) for name in (BINDER, HYP, VALUE)]
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class Run(Restored):
    def test_three_changed_plants_and_a_kept_control_give_no_problem(self) -> None:
        lake, read = SeeingLake(), reads()
        case = run_in_tree(lake, read)
        self.assertEqual(case.outcome, [], f"expected [], observed {case.outcome!r}")
        self.assertEqual(lake.calls, [["build", "Demo"]] * 3, f"lake calls: expected three builds of Demo, observed {lake.calls}")
        expected_reads = [(case.root, (), ROW_IDS)] * 2
        self.assertEqual(read.calls, expected_reads, f"read_tree calls: expected {expected_reads!r}, observed {read.calls!r}")
        expected_seen = [(FIRST_TEXT, ROOT_SOURCE + IMPORT), (SECOND_TEXT, ROOT_SOURCE + IMPORT), (None, ROOT_SOURCE)]
        self.assertEqual(lake.seen, expected_seen, f"the module and the root file at each lake call: expected {expected_seen!r}, observed {lake.seen!r}")
        self.assert_restored(case)

    def test_each_read_follows_the_build_of_its_text(self) -> None:
        events: list[object] = []
        lake, read = FakeLake(0), reads()

        def run_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            events.append(args)
            return lake(args, lean_dir, env)

        def read_tree(root: Path, shown: tuple[str, ...] = (), row_ids: list[str] | None = None) -> tuple[object, list[str]]:
            events.append((root / "lean" / "Demo" / "FingerprintSelfTest.lean").read_text(encoding="utf-8"))
            return read(root, shown, row_ids)

        case = run_in_tree(run_lake, read_tree)
        expected = [CHECK, ["build", "Demo"], FIRST_TEXT, ["build", "Demo"], SECOND_TEXT, ["build", "Demo"]]
        self.assertEqual(events, expected, f"expected {expected!r}, observed {events!r}")
        self.assertEqual(case.outcome, [], f"expected [], observed {case.outcome!r}")

    def test_comparison_is_compare_of_the_second_tree_with_the_text_of_the_first_read_by_parse_lock(self) -> None:
        before, after = tree(BEFORE), tree()
        text = "".join(f"{row}\n" for row in [*HEADER, *("\t".join((i, *BEFORE[i])) for i in sorted(BEFORE))])
        calls: dict[str, list[object]] = {"render": [], "parse_lock": [], "compare": []}
        real = {name: getattr(fs.cf, name) for name in calls}

        def recording(name: str):
            def call(*args: object) -> object:
                result = real[name](*args)
                calls[name].append((args, result))
                return result

            return call

        with contextlib.ExitStack() as stack:
            for name in calls:
                stack.enter_context(mock.patch.object(fs.cf, name, recording(name)))
            case = run_in_tree(FakeLake(0), reads(after, before))
        self.assertEqual(case.outcome, [], f"expected [], observed {case.outcome!r}")
        got = {name: [args for args, _ in found] for name, found in calls.items()}
        lock = fs.cf.Lock(list(HEADER), {i: (fs.cf.Line(i, *BEFORE[i]), NUMBER[i]) for i in sorted(BEFORE)}, [])
        expected = {"render": [(HEADER, before.lines)], "parse_lock": [(text,)], "compare": [(after, lock)]}
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        lines = calls["compare"][0][1]
        self.assertEqual(lines, CHANGED_LINES, f"the lines of compare: expected {CHANGED_LINES!r}, observed {lines!r}")

    def test_plant_with_no_changed_line_is_a_problem(self) -> None:
        for name in (HYP, BINDER, VALUE):
            with self.subTest(name=name):
                self.assert_problems(tree({**AFTER, name: BEFORE[name]}), [not_reported(name)])
        self.assert_problems(tree(BEFORE), [not_reported(HYP), not_reported(BINDER), not_reported(VALUE)])

    def test_plant_with_the_hash_of_before_and_another_print_is_two_problems(self) -> None:
        after = tree({**AFTER, BINDER: ("theorem", "12", AFTER[BINDER][2])})
        stale = f"THEOREM_MAP.lock:4: stale: `{BINDER}`: the print is `{BEFORE[BINDER][2]}` in the file and `{AFTER[BINDER][2]}` in the tree"
        self.assert_problems(after, [not_reported(BINDER), unexpected(stale)])

    def test_changed_line_for_the_control_is_a_problem(self) -> None:
        self.assert_problems(tree({**AFTER, CONTROL: ("theorem", "25", AFTER[CONTROL][2])}), [not_planted(CONTROL)])

    def test_changed_line_for_the_theorem_over_the_definition_is_a_problem(self) -> None:
        self.assert_problems(tree({**AFTER, OVER: ("theorem", "24", AFTER[OVER][2])}), [not_planted(OVER)])

    def test_each_line_changed_is_a_problem_for_the_control_and_for_the_theorem_over_the_definition(self) -> None:
        after = tree({name: (kind, digits + "0", text) for name, (kind, digits, text) in BEFORE.items()})
        self.assert_problems(after, [not_planted(CONTROL), not_planted(OVER)])

    def test_changed_line_of_the_definition_that_does_not_name_the_theorem_over_it_is_a_problem(self) -> None:
        self.assert_problems(tree(deps={}), [not_over("no row")])
        self.assert_problems(tree(deps={**DEPS, OVER: (), CONTROL: (VALUE,)}), [not_over(f"the row(s) `{CONTROL}`")])

    def test_other_failure_line_of_compare_is_a_problem(self) -> None:
        more = f"{NS}.more"
        for after, line in (
            (tree({**AFTER, CONTROL: ("theorem", "15", "∀ (n : Nat), 0 < n → n ≠ 1")}), f"THEOREM_MAP.lock:5: stale: `{CONTROL}`: the print is `{BEFORE[CONTROL][2]}` in the file and `∀ (n : Nat), 0 < n → n ≠ 1` in the tree"),
            (tree({**AFTER, OVER: ("def", "14", AFTER[OVER][2])}), f"THEOREM_MAP.lock:7: stale: `{OVER}`: the kind is `theorem` in the file and `def` in the tree"),
            (tree({**AFTER, more: ("theorem", "16", "True")}), f"THEOREM_MAP.lock: no tracked line: `{more}` (theorem, hash 16)"),
            (tree({name: rest for name, rest in AFTER.items() if name != CONTROL}), f"THEOREM_MAP.lock:5: no statement: `{CONTROL}` is no member of the closure"),
            (tree(header=[*HEADER[:2], "# mathlib v4.37.0 " + "1" * 40]), f"THEOREM_MAP.lock:3: stale: the header line is `{HEADER[2]}`, and the tree gives `# mathlib v4.37.0 {'1' * 40}`"),
        ):
            with self.subTest(line=line):
                self.assert_problems(after, [unexpected(line)])

    def test_failed_build_with_the_plant_is_the_problem_and_no_tree_is_read_and_the_module_is_not_written_again(self) -> None:
        lake, read = SeeingLake(0, {0: 1}), reads()
        case = run_in_tree(lake, read)
        expected = ["lake build (with the plant) failed (1):\nouterr"]
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        expected_seen = [(FIRST_TEXT, ROOT_SOURCE + IMPORT), (None, ROOT_SOURCE)]
        got = (lake.seen, len(read.calls))
        self.assertEqual(got, (expected_seen, 0), f"the texts at each lake call and the reads: expected {(expected_seen, 0)!r}, observed {got!r}")
        self.assert_restored(case)

    def test_failed_build_with_the_changed_plant_is_the_problem_and_the_second_tree_is_not_read(self) -> None:
        lake, read = SeeingLake(0, {1: 1}), reads()
        case = run_in_tree(lake, read)
        expected = ["lake build (with the changed plant) failed (1):\nouterr"]
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        expected_seen = [(FIRST_TEXT, ROOT_SOURCE + IMPORT), (SECOND_TEXT, ROOT_SOURCE + IMPORT), (None, ROOT_SOURCE)]
        got = (lake.seen, len(read.calls))
        self.assertEqual(got, (expected_seen, 1), f"the texts at each lake call and the reads: expected {(expected_seen, 1)!r}, observed {got!r}")
        self.assert_restored(case)

    def test_failed_build_after_restoring_is_the_problem(self) -> None:
        lake, read = FakeLake(0, {2: 1}), reads()
        case = run_in_tree(lake, read)
        expected = ["lake build (after restoring) failed (1):\nouterr"]
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        self.assertEqual(len(read.calls), 2, f"expected 2 reads, observed {len(read.calls)}")
        self.assert_restored(case)

    def test_failed_build_after_restoring_stands_after_the_problems_before_it_and_in_place_of_the_comparison(self) -> None:
        for lake, read, expected in (
            (FakeLake(0, {0: 1, 1: 1}), reads(), ["lake build (with the plant) failed (1):\nouterr", "lake build (after restoring) failed (1):\nouterr"]),
            (FakeLake(0, {1: 1}), reads(before=["boom"]), ["check_fingerprints.read_tree (with the plant): boom", "lake build (after restoring) failed (1):\nouterr"]),
            (FakeLake(0, {2: 1}), reads(tree(BEFORE)), ["lake build (after restoring) failed (1):\nouterr"]),
        ):
            with self.subTest(expected=expected):
                case = run_in_tree(lake, read)
                self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
                self.assert_restored(case)

    def test_build_that_cannot_run_is_the_problem(self) -> None:
        def no_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            if args[:2] == CHECK[:2]:
                return subprocess.CompletedProcess(["lake", *args], 0, "", "")
            raise OSError("no lake")

        read = reads()
        case = run_in_tree(no_lake, read)
        expected = ["lake build (with the plant) could not run: no lake", "lake build (after restoring) could not run: no lake"]
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        self.assertEqual(len(read.calls), 0, f"expected no read, observed {len(read.calls)}")
        self.assert_restored(case)

    def test_tree_failure_of_the_first_read_is_one_problem_per_failure_and_the_module_is_not_written_again(self) -> None:
        lake, read = SeeingLake(), reads(before=["lean exited 1:\nboom", "second"])
        case = run_in_tree(lake, read)
        expected = ["check_fingerprints.read_tree (with the plant): lean exited 1:\nboom", "check_fingerprints.read_tree (with the plant): second"]
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        expected_seen = [(FIRST_TEXT, ROOT_SOURCE + IMPORT), (None, ROOT_SOURCE)]
        got = (lake.seen, len(read.calls))
        self.assertEqual(got, (expected_seen, 1), f"the texts at each lake call and the reads: expected {(expected_seen, 1)!r}, observed {got!r}")
        self.assert_restored(case)

    def test_tree_failure_of_the_second_read_is_one_problem_per_failure(self) -> None:
        missing = f"THEOREM_MAP.md:3: `{OVER}` is not the user name of a constant of a module in scope (`Demo`)"
        lake, read = FakeLake(0), reads(after=[missing])
        case = run_in_tree(lake, read)
        expected = [f"check_fingerprints.read_tree (with the changed plant): {missing}"]
        self.assertEqual(case.outcome, expected, f"expected {expected!r}, observed {case.outcome!r}")
        got = (lake.calls, len(read.calls))
        self.assertEqual(got, ([["build", "Demo"]] * 3, 2), f"lake calls and reads: expected three builds and 2, observed {got}")
        self.assert_restored(case)

    def test_no_tracked_file_is_read_or_written(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            (root / "THEOREM_MAP.lock").write_bytes(b"not a tracked file\xff")
            before = tree_bytes(root)
            with (
                mock.patch.object(fs.ps.pa, "run_lake", FakeLake(0)),
                mock.patch.object(fs.cf, "read_tree", reads()),
                mock.patch.object(fs.cf, "run", side_effect=AssertionError("check_fingerprints.run ran")),
                mock.patch.object(fs.cf, "write_text", side_effect=AssertionError("check_fingerprints.write_text ran")),
                mock.patch.object(fs.cf, "read_source", side_effect=AssertionError("check_fingerprints.read_source ran")),
            ):
                outcome = fs.run(root)
            after = tree_bytes(root)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_raising_read_restores_the_tree(self) -> None:
        for read, builds in ((FakeRead(RuntimeError("probe broke")), 2), (reads(after=RuntimeError("probe broke")), 3)):
            with self.subTest(builds=builds):
                lake = FakeLake(0)
                case = run_in_tree(lake, read)
                self.assertIsInstance(case.outcome, RuntimeError, f"run returned or raised {case.outcome!r}")
                self.assertEqual(str(case.outcome), "probe broke", f"run raised {case.outcome!r}")
                self.assertEqual(lake.calls, [["build", "Demo"]] * builds, f"lake calls: expected {builds} builds of Demo, observed {lake.calls}")
                self.assert_restored(case)

    def test_signal_during_a_build_before_the_restoring_steps_restores_the_tree(self) -> None:
        for signum in SIGNALS:
            for at in (1, 2):
                with self.subTest(signal=signum.name, at=at):
                    lake = FakeLake(0)

                    def killing(
                        args: list[str], lean_dir: Path, env: dict[str, str] | None = None, lake: FakeLake = lake, at: int = at, signum: int = signum
                    ) -> subprocess.CompletedProcess[str]:
                        result = lake(args, lean_dir, env)
                        if len(lake.calls) == at:
                            os.kill(os.getpid(), signum)
                        return result

                    read = reads()
                    case = run_in_tree(killing, read)
                    got = (type(case.outcome).__name__, getattr(case.outcome, "code", None), lake.calls, len(read.calls))
                    expected = ("SystemExit", 128 + signum, [["build", "Demo"]] * (at + 1), at - 1)
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r} for the outcome {case.outcome!r}")
                    self.assert_restored(case)

    def killing_unlink(self, signum: int = signal.SIGTERM) -> object:
        """A `Path.unlink` that sends the signal `signum` to this process before it unlinks the module."""
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "FingerprintSelfTest.lean":
                os.kill(os.getpid(), signum)
            real_unlink(self, missing_ok=missing_ok)

        return unlink

    def test_signal_during_a_restoring_step_is_raised_after_the_steps(self) -> None:
        for signum in SIGNALS:
            with self.subTest(signal=signum.name):
                lake = FakeLake(0)
                with mock.patch.object(Path, "unlink", self.killing_unlink(signum)):
                    case = run_in_tree(lake, reads())
                got = (type(case.outcome).__name__, getattr(case.outcome, "code", None), lake.calls)
                expected = ("SystemExit", 128 + signum, [["build", "Demo"]] * 3)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r} for the outcome {case.outcome!r}")
                self.assert_restored(case)

    def test_failed_restoring_build_is_a_note_on_the_deferred_exit_of_a_signal(self) -> None:
        for signum in SIGNALS:
            with self.subTest(signal=signum.name):
                with mock.patch.object(Path, "unlink", self.killing_unlink(signum)):
                    case = run_in_tree(FakeLake(0, {2: 1}), reads())
                got = (type(case.outcome).__name__, getattr(case.outcome, "code", None), getattr(case.outcome, "__notes__", []))
                expected = ("SystemExit", 128 + signum, ["while restoring the tree: lake build (after restoring) failed (1):\nouterr"])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assert_restored(case)

    def test_failed_restoring_build_is_a_note_on_the_raised_exception(self) -> None:
        case = run_in_tree(FakeLake(0, {1: 1}), FakeRead(RuntimeError("probe broke")))
        self.assertIsInstance(case.outcome, RuntimeError, f"run returned or raised {case.outcome!r}")
        notes = getattr(case.outcome, "__notes__", [])
        expected = ["while restoring the tree: lake build (after restoring) failed (1):\nouterr"]
        self.assertEqual(notes, expected, f"notes on {case.outcome!r}: expected {expected}, observed {notes}")
        self.assert_restored(case)

    def test_root_file_is_written_through_replace_text_of_probe_selftest(self) -> None:
        writes: list[tuple[str, str]] = []
        real = fs.ps.replace_text

        def recording(path: Path, text: str) -> None:
            writes.append((path.name, text))
            real(path, text)

        with mock.patch.object(fs.ps, "replace_text", recording):
            case = run_in_tree(FakeLake(0), reads())
        expected = [("Demo.lean", ROOT_SOURCE + IMPORT), ("Demo.lean", ROOT_SOURCE)]
        self.assertEqual(writes, expected, f"replace_text calls: expected {expected}, observed {writes}")
        self.assertEqual(case.outcome, [], f"run returned or raised {case.outcome!r}")
        self.assert_restored(case)

    def test_module_is_planted_and_the_tree_restored_through_with_plant_of_probe_selftest(self) -> None:
        calls: list[tuple[object, ...]] = []
        real = fs.ps.with_plant

        def recording(*args: object) -> object:
            calls.append(args[:-1])
            return real(*args)

        with mock.patch.object(fs.ps, "with_plant", recording):
            case = run_in_tree(FakeLake(0), reads())
        lean = case.root / "lean"
        module = lean / "Demo" / "FingerprintSelfTest.lean"
        expected = [(lean, LIB, lean / "Demo.lean", ROOT_SOURCE, ROOT_SOURCE + IMPORT, module, FIRST_TEXT)]
        self.assertEqual(calls, expected, f"with_plant calls: expected {expected!r}, observed {calls!r}")
        self.assertEqual(case.outcome, [], f"run returned or raised {case.outcome!r}")
        self.assert_restored(case)

    def test_failed_restoring_step_does_not_skip_the_later_steps(self) -> None:
        lake = FakeLake(0)
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "FingerprintSelfTest.lean":
                real_unlink(self, missing_ok=missing_ok)
                raise OSError("unlink broke")
            real_unlink(self, missing_ok=missing_ok)

        with mock.patch.object(Path, "unlink", unlink):
            case = run_in_tree(lake, reads())
        self.assertIsInstance(case.outcome, OSError, f"run returned or raised {case.outcome!r}")
        self.assertEqual(str(case.outcome), "unlink broke", f"run raised {case.outcome!r}")
        self.assertEqual(lake.calls, [["build", "Demo"]] * 3, f"lake calls: expected three builds of Demo, observed {lake.calls}")
        self.assert_restored(case)

    def test_folder_of_the_library_that_exists_is_kept_with_its_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            (root / "lean" / "Demo" / "Sub").mkdir(parents=True)
            (root / "lean" / "Demo" / "Sub" / "Leaf.lean").write_text("module\n", encoding="utf-8")
            before = tree_bytes(root)
            with mock.patch.object(fs.ps.pa, "run_lake", FakeLake(0)), mock.patch.object(fs.cf, "read_tree", reads()):
                outcome = fs.run(root)
            after = tree_bytes(root)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")


class BuildCheck(Restored):
    def test_build_check_of_the_library_runs_one_time_in_the_lean_folder_before_a_file_is_written(self) -> None:
        lake, read = SeeingLake(), reads()
        case = run_in_tree(lake, read)
        got = (case.outcome, lake.checks, lake.at_check, lake.calls)
        expected = ([], [(CHECK, case.root / "lean")], [(None, ROOT_SOURCE)], [["build", "Demo"]] * 3)
        message = (
            f"the problems, the build checks, the module and the root file at each build check, and the other "
            f"lake calls: expected {expected!r}, observed {got!r}"
        )
        self.assertEqual(got, expected, message)
        self.assert_restored(case)

    def test_stale_build_is_the_line_of_check_fingerprints_and_no_file_is_written_and_no_other_lake_call_runs(self) -> None:
        for code in (1, 3):
            with self.subTest(code=code), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                before = tree_bytes(root)
                lake, read = SeeingLake(fresh=code), reads()
                with (
                    mock.patch.object(fs.ps.pa, "run_lake", lake),
                    mock.patch.object(fs.cf, "read_tree", read),
                    mock.patch.object(fs.ps, "with_plant", wraps=fs.ps.with_plant) as plant,
                ):
                    printed = main_output(["fingerprint_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (printed, lake.checks, lake.calls, len(read.calls), plant.call_count)
                expected = ((1, f"{STALE}\nfingerprint_selftest: 1 problem(s)\n", ""), [(CHECK, root / "lean")], [], 0, 0)
                message = (
                    f"a build check that exits {code}: the result, the build checks, the other lake calls, the "
                    f"reads and the plants: expected {expected!r}, observed {got!r}"
                )
                self.assertEqual(got, expected, message)
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_lake_that_cannot_run_at_the_build_check_is_the_line_of_check_fingerprints_and_no_file_is_written(self) -> None:
        def no_lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            raise OSError("no lake")

        read = reads()
        with mock.patch.object(fs.ps, "with_plant", wraps=fs.ps.with_plant) as plant:
            case = run_in_tree(no_lake, read)
        got = (case.outcome, len(read.calls), plant.call_count)
        expected = ([f"could not run `lake` in {case.root / 'lean'}: no lake"], 0, 0)
        self.assertEqual(got, expected, f"the problems, the reads and the plants: expected {expected!r}, observed {got!r}")
        self.assert_restored(case)


class LibraryName(unittest.TestCase):
    def test_lakefile_that_does_not_fit_gives_the_line_of_library_names_and_no_file_is_written(self) -> None:
        for lakefile, line in (
            (None, "LAKEFILE: missing"),
            ("lean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"),
            ("lean_lib «Demo»\nlean_lib «DemoTest»\n", "LAKEFILE: 0 lean_lib line(s) with the name `DemoLint`, expected exactly 1"),
        ):
            with self.subTest(lakefile=lakefile), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "lean").mkdir()
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                path = root / "lean" / "lakefile.lean"
                if lakefile is not None:
                    path.write_text(lakefile, encoding="utf-8")
                before = tree_bytes(root)
                lake, read = FakeLake(0), reads()
                with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                    problems = fs.run(root)
                after = tree_bytes(root)
                got = ([p.replace(str(path), "LAKEFILE") for p in problems], lake.checks + lake.calls, read.calls)
                expected = ([line], [], [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_nothing_behind_it_is_read_or_written(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            line = linked_lean(root, Path(other))
            before = tree_bytes(Path(other))
            lake, read = FakeLake(0), reads()
            with (
                mock.patch.object(fs.ps.pa, "run_lake", lake),
                mock.patch.object(fs.cf, "read_tree", read),
                mock.patch.object(fs, "read_source", side_effect=AssertionError("the root file was read")),
                mock.patch.object(fs.lakefile_names, "read", side_effect=AssertionError("the lakefile was read")),
            ):
                code, out, err = main_output(["fingerprint_selftest.py", str(root)])
            after = tree_bytes(Path(other))
        got = (code, out, err, lake.checks + lake.calls, read.calls)
        expected = (1, f"{line}\nfingerprint_selftest: 1 problem(s)\n", "", [], [])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_root_file_that_does_not_fit_is_one_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        no_anchor = "the root file has no `public import` line and no `module` line"
        for source, line in (
            (b"/-! doc -/\n", f"ROOT: {no_anchor}"),
            (b"import Demo.Sub\n\ndef module := 1\n", f"ROOT: {no_anchor}"),
            (None, "ROOT: missing"),
            (b"module\n\xff", "ROOT: is not UTF-8"),
        ):
            with self.subTest(source=source), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                write_lakefile(root)
                path = root / "lean" / "Demo.lean"
                if source is not None:
                    path.write_bytes(source)
                before = tree_bytes(root)
                lake, read = FakeLake(0), reads()
                with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                    code, out, err = main_output(["fingerprint_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out.replace(str(path), "ROOT"), err, lake.checks + lake.calls, read.calls)
                expected = (1, f"{line}\nfingerprint_selftest: 1 problem(s)\n", "", [], [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_module_path_that_exists_is_one_refusal_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        for folder in (False, True):
            with self.subTest(folder=folder), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                module = root / "lean" / "Demo" / "FingerprintSelfTest.lean"
                module.parent.mkdir()
                if folder:
                    module.mkdir()
                else:
                    module.write_text("-- kept\n", encoding="utf-8")
                before = tree_bytes(root)
                lake, read = FakeLake(0), reads()
                with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                    code, out, err = main_output(["fingerprint_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out, err, lake.checks + lake.calls, read.calls)
                line = f"{module} already exists; refusing to overwrite it"
                expected = (1, f"{line}\nfingerprint_selftest: 1 problem(s)\n", "", [], [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_module_path_that_is_a_dangling_symlink_is_one_refusal_line_and_no_file_appears_at_its_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp).resolve()
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            module = root / "lean" / "Demo" / "FingerprintSelfTest.lean"
            module.parent.mkdir()
            target = Path(other).resolve() / "target.lean"
            os.symlink(target, module)
            before = tree_bytes(root)
            lake, read = FakeLake(0), reads()
            with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                code, out, err = main_output(["fingerprint_selftest.py", str(root)])
            after = tree_bytes(root)
            got = (code, out, err, lake.checks + lake.calls, read.calls, os.path.lexists(target), os.path.islink(module))
            line = f"{module} already exists; refusing to overwrite it"
            expected = (1, f"{line}\nfingerprint_selftest: 1 problem(s)\n", "", [], [], False, True)
            self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
            self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_path_that_cannot_be_examined_is_one_line_and_no_file_is_written_and_no_lake_runs(self) -> None:
        """`os.lstat` is patched to raise `PermissionError` on the module path, then `os.stat` on
        lean/Demo.lean."""
        for name, link in (("Demo/FingerprintSelfTest.lean", True), ("Demo.lean", False)):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                write_lakefile(root)
                (root / "lean" / "Demo.lean").write_text(ROOT_SOURCE, encoding="utf-8")
                path = root / "lean" / name
                before = tree_bytes(root)
                lake, read = FakeLake(0), reads()
                with denied(path, link=link), mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                    code, out, err = main_output(["fingerprint_selftest.py", str(root)])
                after = tree_bytes(root)
                got = (code, out, err, lake.checks + lake.calls, read.calls)
                line = f"{path}: cannot be read (PermissionError)"
                expected = (1, f"{line}\nfingerprint_selftest: 1 problem(s)\n", "", [], [])
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_root_file_with_carriage_returns_is_restored_with_them(self) -> None:
        source = b"module\r\n\r\npublic import Demo.Sub\r\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root)
            (root / "lean" / "Demo.lean").write_bytes(source)
            before = tree_bytes(root)
            with mock.patch.object(fs.ps.pa, "run_lake", FakeLake(0)), mock.patch.object(fs.cf, "read_tree", reads()):
                outcome = fs.run(root)
            after = tree_bytes(root)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        self.assertEqual(after, before, f"expected the tree {before!r}, observed {after!r}")

    def test_library_name_of_the_lakefile_names_the_files_the_target_the_rows_and_the_plants(self) -> None:
        ids = {name: f"Other.FingerprintSelfTest.{name}" for name in ("hypPlant", "binderPlant", "valuePlant", "overValue", "control")}
        rows = [ids["hypPlant"], ids["binderPlant"], ids["overValue"], ids["control"]]

        def other(fields: dict[str, tuple[str, str, str]]) -> fs.cf.Tree:
            lines = {name.replace("Demo.", "Other."): fs.cf.Line(name.replace("Demo.", "Other."), *rest) for name, rest in fields.items()}
            return fs.cf.Tree(list(HEADER), lines, {ids["overValue"]: (ids["valuePlant"],)}, {row: row for row in rows})

        lake, read = SeeingLake(lib="Other"), FakeRead(other(BEFORE), other(AFTER))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root, "Other")
            (root / "lean" / "Other.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                outcome = fs.run(root)
            after = tree_bytes(root)
        self.assertEqual(outcome, [], f"expected [], observed {outcome!r}")
        self.assertEqual(lake.calls, [["build", "Other"]] * 3, f"lake calls: expected three builds of Other, observed {lake.calls}")
        expected_checks = [(["build", "--no-build", "Other"], root / "lean")]
        self.assertEqual(lake.checks, expected_checks, f"build checks: expected {expected_checks!r}, observed {lake.checks!r}")
        expected_reads = [(root, (), rows)] * 2
        self.assertEqual(read.calls, expected_reads, f"read_tree calls: expected {expected_reads!r}, observed {read.calls!r}")
        root_text = ROOT_SOURCE + "public import Other.FingerprintSelfTest\n"
        expected_seen = [(FIRST_TEXT.replace("Demo", "Other"), root_text), (SECOND_TEXT.replace("Demo", "Other"), root_text), (None, ROOT_SOURCE)]
        self.assertEqual(lake.seen, expected_seen, f"the module and the root file at each lake call: expected {expected_seen!r}, observed {lake.seen!r}")
        expected_tree = {"lean": None, "lean/Other.lean": ROOT_SOURCE.encode("utf-8"), "lean/lakefile.lean": after["lean/lakefile.lean"]}
        self.assertEqual(after, expected_tree, f"expected the tree {expected_tree!r}, observed {after!r}")

    def test_changed_lines_of_another_library_name_are_not_those_of_the_plants(self) -> None:
        lake, read = FakeLake(0), reads()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_lakefile(root, "Other")
            (root / "lean" / "Other.lean").write_text(ROOT_SOURCE, encoding="utf-8")
            with mock.patch.object(fs.ps.pa, "run_lake", lake), mock.patch.object(fs.cf, "read_tree", read):
                outcome = fs.run(root)
        expected = [not_reported(f"Other.FingerprintSelfTest.{name}") for name in ("hypPlant", "binderPlant", "valuePlant")]
        expected += [not_planted(name) for name in (BINDER, HYP, VALUE)]
        self.assertEqual(outcome, expected, f"expected {expected!r}, observed {outcome!r}")


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `fs.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = fs.main(argv)
    return code, out.getvalue(), err.getvalue()


class CommandLine(unittest.TestCase):
    def test_two_arguments_exit_2_with_the_usage_line(self) -> None:
        with mock.patch.object(fs, "run", side_effect=AssertionError("run ran")):
            got = main_output(["fingerprint_selftest.py", "root", "more"])
        expected = (2, "", "Usage: fingerprint_selftest.py [REPO_ROOT]\n")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = linked_script(Path(tmp), Path(fs.__file__).resolve())
            for script in scripts:
                run = mock.Mock(return_value=[])
                with self.subTest(script=script), mock.patch.object(fs, "__file__", script), mock.patch.object(fs, "run", run):
                    got = (main_output(["fingerprint_selftest.py"]), run.call_args_list)
                    expected = ((0, OK, ""), [mock.call(root)])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        run = mock.Mock(return_value=["x", "y\nz"])
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(fs, "run", run):
            real = Path(tmp).resolve() / "real"
            real.mkdir()
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            got = (main_output(["fingerprint_selftest.py", str(link)]), run.call_args_list)
        expected = ((1, "x\ny\nz\nfingerprint_selftest: 2 problem(s)\n", ""), [mock.call(real)])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with mock.patch.object(fs, "run", return_value=["the print is `∀ (n : Nat), n = n`"]), contextlib.redirect_stdout(out):
            code = fs.main(["fingerprint_selftest.py", "root"])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        expected = (1, b"the print is `\\u2200 (n : Nat), n = n`\nfingerprint_selftest: 1 problem(s)\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
