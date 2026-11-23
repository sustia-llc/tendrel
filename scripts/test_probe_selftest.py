#!/usr/bin/env python3
"""Unit tests for probe_selftest (no Lean needed)."""

from __future__ import annotations

import os
import signal
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe_selftest as ps  # noqa: E402

ROOT_SOURCE = "module\n\npublic import Tendrel.Sub.Leaf\n"
PLANTED_FAILURES = [f"`{name}`: depends on sorryAx (allowed: propext)" for name in sorted(ps.PLANTED)]


class FakeLake:
    """A `run_lake` that records each call and returns `returncode`, or `returncodes[k]` for call `k`."""

    def __init__(self, returncode: int, returncodes: dict[int, int] | None = None) -> None:
        self.returncode = returncode
        self.returncodes = returncodes or {}
        self.calls: list[list[str]] = []

    def __call__(
        self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None
    ) -> subprocess.CompletedProcess[str]:
        self.calls.append(args)
        code = self.returncodes.get(len(self.calls) - 1, self.returncode)
        return subprocess.CompletedProcess(["lake", *args], code, "out", "err")


class Build(unittest.TestCase):
    def test_builds_the_tendrel_target(self) -> None:
        lake = FakeLake(0)
        with mock.patch.object(ps.pa, "run_lake", lake):
            failures = ps.build(Path("lean"), "x")
        self.assertEqual(lake.calls, [["build", "Tendrel"]], f"lake calls were {lake.calls}")
        self.assertEqual(failures, [], f"failures: {failures}")

    def test_failed_build_is_reported(self) -> None:
        with mock.patch.object(ps.pa, "run_lake", FakeLake(1)):
            failures = ps.build(Path("lean"), "x")
        self.assertEqual(failures, ["lake build (x) failed (1):\nouterr"], f"failures: {failures}")


class WithImport(unittest.TestCase):
    def test_import_goes_after_the_last_public_import_line(self) -> None:
        got = ps.with_import("module\n\npublic import A\npublic import B\n\n/-! doc -/\n")
        expected = "module\n\npublic import A\npublic import B\n" + ps.IMPORT + "\n/-! doc -/\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_root_with_no_import_line_gets_the_import_after_the_module_line(self) -> None:
        got = ps.with_import("/-\nheader\n-/\nmodule\n\n/-!\n# Tendrel\n-/\n")
        expected = "/-\nheader\n-/\nmodule\n" + ps.IMPORT + "\n/-!\n# Tendrel\n-/\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_import_goes_after_the_last_line_that_is_exactly_module(self) -> None:
        got = ps.with_import("/-\nmodule\nthis module header\n-/\nmodule\n\n/-! the module doc -/\n")
        expected = "/-\nmodule\nthis module header\n-/\nmodule\n" + ps.IMPORT + "\n/-! the module doc -/\n"
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_root_with_no_import_line_and_no_module_line_raises(self) -> None:
        with self.assertRaisesRegex(ValueError, "no `public import` line and no `module` line"):
            ps.with_import("/-! doc -/\n")


class ReplaceText(unittest.TestCase):
    def test_text_goes_through_a_temporary_file_in_the_same_directory(self) -> None:
        calls: list[tuple[Path, str, Path, str]] = []
        real = os.replace

        def replace(src: str, dst: Path) -> None:
            calls.append((Path(src).parent, Path(src).read_text(encoding="utf-8"), Path(dst), Path(dst).read_text(encoding="utf-8")))
            real(src, dst)

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Tendrel.lean"
            path.write_text("old\n", encoding="utf-8")
            path.chmod(0o640)
            with mock.patch.object(ps.os, "replace", replace):
                ps.replace_text(path, "new\n")
            after = (path.read_text(encoding="utf-8"), stat.S_IMODE(path.stat().st_mode), sorted(p.name for p in Path(tmp).iterdir()))
            expected_calls = [(Path(tmp), "new\n", path, "old\n")]
        self.assertEqual(calls, expected_calls, f"os.replace calls: expected {expected_calls}, observed {calls}")
        expected = ("new\n", 0o640, ["Tendrel.lean"])
        self.assertEqual(after, expected, f"text, mode and directory after: expected {expected}, observed {after}")

    def test_failed_replace_keeps_the_file_and_removes_the_temporary_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Tendrel.lean"
            path.write_text("old\n", encoding="utf-8")
            with mock.patch.object(ps.os, "replace", side_effect=OSError("replace broke")):
                with self.assertRaisesRegex(OSError, "replace broke"):
                    ps.replace_text(path, "new\n")
            after = (path.read_text(encoding="utf-8"), sorted(p.name for p in Path(tmp).iterdir()))
        expected = ("old\n", ["Tendrel.lean"])
        self.assertEqual(after, expected, f"text and directory after: expected {expected}, observed {after}")


class Flagged(unittest.TestCase):
    def test_names_of_disallowed_axiom_failures(self) -> None:
        failures = [
            "`Tendrel.a`: depends on sorryAx (allowed: propext)",
            "`_x.y`: depends on sorryAx (allowed: propext)",
            "`Tendrel.n._native.native_decide.ax_1_1`: depends on Tendrel.n._native.native_decide.ax_1_1 (allowed: propext)",
            "`Tendrel.Orphan`: library file is not imported (transitively) by lean/Tendrel.lean",
        ]
        got = ps.flagged(failures)
        expected = {"Tendrel.a", "_x.y", "Tendrel.n"}
        self.assertEqual(got, expected, f"expected {expected}, observed {got}")


class Run(unittest.TestCase):
    def test_root_with_no_import_line_is_built_with_the_import_and_restored(self) -> None:
        source = "module\n\n/-! doc -/\n"
        seen: list[str] = []
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "lean"
            lean.mkdir()
            root_file = lean / "Tendrel.lean"
            root_file.write_text(source, encoding="utf-8")

            def lake(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                seen.append(root_file.read_text(encoding="utf-8"))
                return subprocess.CompletedProcess(["lake", *args], 0, "", "")

            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", return_value=(0, [])):
                ps.run(Path(tmp))
            restored = root_file.read_text(encoding="utf-8")
        planted = "module\n" + ps.IMPORT + "\n/-! doc -/\n"
        self.assertEqual(seen, [source, planted, source], f"lean/Tendrel.lean at each lake call: {seen}")
        self.assertEqual(restored, source, f"lean/Tendrel.lean after run: {restored!r}")

    def test_builds_linter_then_tendrel_twice_and_restores_the_tree(self) -> None:
        lake = FakeLake(0)
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "lean"
            lean.mkdir()
            root_file = lean / "Tendrel.lean"
            root_file.write_text(ROOT_SOURCE, encoding="utf-8")
            with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", return_value=(0, [])):
                ps.run(Path(tmp))
            restored = root_file.read_text(encoding="utf-8")
            leftovers = sorted(p.name for p in lean.iterdir())
        self.assertEqual(
            lake.calls, [["build", "TendrelLint"], ["build", "Tendrel"], ["build", "Tendrel"]], f"lake calls were {lake.calls}"
        )
        self.assertEqual(restored, ROOT_SOURCE, f"lean/Tendrel.lean after run: {restored!r}")
        self.assertEqual(leftovers, ["Tendrel.lean"], f"lean/ after run: {leftovers}")

    def run_in_tree(self, lake: object, check: object) -> tuple[object, str, list[str], object]:
        """`ps.run` on a tree holding `lean/Tendrel.lean` = `ROOT_SOURCE`, with `pa.run_lake` = `lake` and
        `pa.check` = `check`: what it returned or raised, `lean/Tendrel.lean` and the names under `lean/`
        afterwards, and the SIGTERM handler afterwards."""
        before = signal.getsignal(signal.SIGTERM)
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "lean"
            lean.mkdir()
            root_file = lean / "Tendrel.lean"
            root_file.write_text(ROOT_SOURCE, encoding="utf-8")
            try:
                with mock.patch.object(ps.pa, "run_lake", lake), mock.patch.object(ps.pa, "check", check):
                    outcome: object = ps.run(Path(tmp))
            except BaseException as e:
                outcome = e
            finally:
                handler = signal.getsignal(signal.SIGTERM)
                signal.signal(signal.SIGTERM, before)
            restored = root_file.read_text(encoding="utf-8")
            leftovers = sorted(p.name for p in lean.iterdir())
        return outcome, restored, leftovers, handler == before

    def assert_restored(self, restored: str, leftovers: list[str], handler: object) -> None:
        self.assertEqual(restored, ROOT_SOURCE, f"lean/Tendrel.lean after run: {restored!r}")
        self.assertEqual(leftovers, ["Tendrel.lean"], f"lean/ after run: {leftovers}")
        self.assertIs(handler, True, "the SIGTERM handler after run is not the one before it")

    def test_failure_that_is_not_an_axiom_failure_is_unexpected(self) -> None:
        check = mock.Mock(return_value=(0, [*PLANTED_FAILURES, "boom"]))
        outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), check)
        expected = ["unexpected print_axioms failure: boom"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")
        self.assert_restored(restored, leftovers, handler)

    def test_flagged_name_starting_with_an_underscore_is_reported(self) -> None:
        check = mock.Mock(return_value=(0, [*PLANTED_FAILURES, "`_x.y`: depends on sorryAx (allowed: propext)"]))
        outcome, _, _, _ = self.run_in_tree(FakeLake(0), check)
        expected = ["`_x.y`: reported by print_axioms but not planted"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")

    def test_failed_planted_build_restores_the_tree(self) -> None:
        lake = FakeLake(0, {1: 1})
        check = mock.Mock(return_value=(0, []))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        expected = ["lake build (with the fixture) failed (1):\nouterr"]
        self.assertEqual(outcome, expected, f"expected {expected}, observed {outcome}")
        self.assertEqual(check.call_count, 0, f"pa.check ran {check.call_count} time(s) after a failed planted build")
        self.assertEqual(lake.calls[2:], [["build", "Tendrel"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_raising_check_restores_the_tree(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(side_effect=RuntimeError("probe broke"))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, RuntimeError, f"run returned or raised {outcome!r}")
        self.assertEqual(str(outcome), "probe broke", f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Tendrel"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_sigterm_during_the_planted_build_restores_the_tree(self) -> None:
        lake = FakeLake(0)

        def killing(args: list[str], lean_dir: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
            result = lake(args, lean_dir, env)
            if len(lake.calls) == 2:
                os.kill(os.getpid(), signal.SIGTERM)
            return result

        check = mock.Mock(return_value=(0, []))
        outcome, restored, leftovers, handler = self.run_in_tree(killing, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        self.assertEqual(outcome.code, 128 + signal.SIGTERM, f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Tendrel"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def killing_unlink(self) -> object:
        """A `Path.unlink` that sends SIGTERM to this process before it unlinks the fixture."""
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "ProbeSelfTest.lean":
                os.kill(os.getpid(), signal.SIGTERM)
            real_unlink(self, missing_ok=missing_ok)

        return unlink

    def test_sigterm_during_a_restoring_step_is_raised_after_the_steps(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        with mock.patch.object(Path, "unlink", self.killing_unlink()):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        self.assertEqual(outcome.code, 128 + signal.SIGTERM, f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Tendrel"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_build_is_a_note_on_the_deferred_sigterm_exit(self) -> None:
        lake = FakeLake(0, {2: 1})
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        with mock.patch.object(Path, "unlink", self.killing_unlink()):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, SystemExit, f"run returned or raised {outcome!r}")
        notes = getattr(outcome, "__notes__", [])
        expected = ["while restoring the tree: lake build (after restoring) failed (1):\nouterr"]
        self.assertEqual(notes, expected, f"notes on {outcome!r}: expected {expected}, observed {notes}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_build_is_a_note_on_the_raised_exception(self) -> None:
        lake = FakeLake(0, {2: 1})
        check = mock.Mock(side_effect=RuntimeError("probe broke"))
        outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, RuntimeError, f"run returned or raised {outcome!r}")
        notes = getattr(outcome, "__notes__", [])
        expected = ["while restoring the tree: lake build (after restoring) failed (1):\nouterr"]
        self.assertEqual(notes, expected, f"notes on {outcome!r}: expected {expected}, observed {notes}")
        self.assert_restored(restored, leftovers, handler)

    def test_root_file_is_written_through_replace_text(self) -> None:
        writes: list[tuple[str, str]] = []
        real = ps.replace_text

        def recording(path: Path, text: str) -> None:
            writes.append((path.name, text))
            real(path, text)

        with mock.patch.object(ps, "replace_text", recording):
            outcome, restored, leftovers, handler = self.run_in_tree(FakeLake(0), mock.Mock(return_value=(0, PLANTED_FAILURES)))
        expected = [("Tendrel.lean", ROOT_SOURCE + ps.IMPORT), ("Tendrel.lean", ROOT_SOURCE)]
        self.assertEqual(writes, expected, f"replace_text calls: expected {expected}, observed {writes}")
        self.assertEqual(outcome, [], f"run returned or raised {outcome!r}")
        self.assert_restored(restored, leftovers, handler)

    def test_failed_restoring_step_does_not_skip_the_later_steps(self) -> None:
        lake = FakeLake(0)
        check = mock.Mock(return_value=(0, PLANTED_FAILURES))
        real_unlink = Path.unlink

        def unlink(self: Path, missing_ok: bool = False) -> None:
            if self.name == "ProbeSelfTest.lean":
                real_unlink(self, missing_ok=missing_ok)
                raise OSError("unlink broke")
            real_unlink(self, missing_ok=missing_ok)

        with mock.patch.object(Path, "unlink", unlink):
            outcome, restored, leftovers, handler = self.run_in_tree(lake, check)
        self.assertIsInstance(outcome, OSError, f"run returned or raised {outcome!r}")
        self.assertEqual(str(outcome), "unlink broke", f"run raised {outcome!r}")
        self.assertEqual(lake.calls[2:], [["build", "Tendrel"]], f"lake calls were {lake.calls}")
        self.assert_restored(restored, leftovers, handler)


if __name__ == "__main__":
    unittest.main()
