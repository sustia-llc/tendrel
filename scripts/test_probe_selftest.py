#!/usr/bin/env python3
"""Unit tests for probe_selftest (no Lean needed)."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe_selftest as ps  # noqa: E402

ROOT_SOURCE = "module\n\npublic import Tendrel.Markov.Derived\n"


class FakeLake:
    def __init__(self, returncode: int) -> None:
        self.returncode = returncode
        self.calls: list[list[str]] = []

    def __call__(
        self, args: list[str], lean_dir: Path, env: dict[str, str] | None = None
    ) -> subprocess.CompletedProcess[str]:
        self.calls.append(args)
        return subprocess.CompletedProcess(["lake", *args], self.returncode, "out", "err")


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

    def test_root_with_no_import_line_and_no_module_line_raises(self) -> None:
        with self.assertRaisesRegex(ValueError, "no `public import` line and no `module` line"):
            ps.with_import("/-! doc -/\n")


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


if __name__ == "__main__":
    unittest.main()
