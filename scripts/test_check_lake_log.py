#!/usr/bin/env python3
"""Unit tests for check_lake_log (no Lean needed)."""

from __future__ import annotations

import contextlib
import io
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lake_log as cll  # noqa: E402
from test_lakefile_names import linked_lean  # noqa: E402

REPO = Path(__file__).resolve().parent.parent

OK = "check_lake_log: ok (1 audit line, 0 warning lines, 0 error lines)\n"
NO_NAMES = "check_lake_log: failed (library names not read)\n"
NO_LOG = "check_lake_log: failed (log not read)\n"
LIBS = "lean_lib «Demo»\nlean_lib «DemoLint»\n"
OTHER_LAKEFILE = "lean_lib «Other»\nlean_lib «OtherLint»\nlean_lib «OtherTest»\n"

LAKEFILE = """\
import Lake
open Lake DSL

package «demo» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «Demo»

lean_lib «DemoLint»

@[default_target]
lean_lib «DemoTest» where
  globs := #[.andSubmodules `DemoTest]
"""

AUDIT = "info: DemoTest/Audit.lean:19:0: demoTest audit: 38 files, 37 imported DemoTest modules\n"
REPLAY = "ℹ [234/236] Replayed DemoTest.Audit\n"
BUILT = "ℹ [234/236] Built DemoTest.Audit (379ms)\n"

CLEAN_BUILD = """\
✔ [4342/4355] Built Demo.Independence.Composition (2.3s)
✔ [4347/4355] Built DemoTest.Independence.Composition (1.3s)
ℹ [4351/4355] Built DemoTest.Lint (2.4s)
info: DemoTest/Lint.lean:16:0: -- Found 0 errors in 336 declarations (plus 179 automatically generated ones) in Demo with 15 linters


-- All linting checks passed!
ℹ [4353/4355] Built DemoTest.Audit (1.4s)
info: DemoTest/Audit.lean:19:0: demoTest audit: 38 files, 37 imported DemoTest modules
Build completed successfully (4355 jobs).
"""

WARNING_BUILD = """\
⚠ [4342/4355] Built Demo.Independence.Composition (2.3s)
warning: Demo/Independence/Composition.lean:15:9: Variable name `x` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _x

Note: This linter can be disabled with `set_option linter.unusedVariables false`
ℹ [4351/4355] Built DemoTest.Lint (2.4s)
info: DemoTest/Lint.lean:16:0: -- Found 0 errors in 336 declarations (plus 179 automatically generated ones) in Demo with 15 linters


-- All linting checks passed!
ℹ [4353/4355] Built DemoTest.Audit (1.4s)
info: DemoTest/Audit.lean:19:0: demoTest audit: 38 files, 37 imported DemoTest modules
Build completed successfully (4355 jobs).
"""

NO_AUDIT_BUILD = """\
✔ [4342/4355] Built Demo.Independence.Composition (2.3s)
ℹ [4351/4355] Built DemoTest.Lint (2.4s)
info: DemoTest/Lint.lean:16:0: -- Found 0 errors in 336 declarations (plus 179 automatically generated ones) in Demo with 15 linters


-- All linting checks passed!
✔ [4353/4355] Built DemoTest.Audit (1.4s)
Build completed successfully (4355 jobs).
"""


FAILED_BUILD = """\
✔ [4351/4355] Built DemoTest.Plant.PlainTheorem (1.4s)
✖ [4353/4355] Building DemoTest.Audit (1.4s)
trace: .> LEAN_PATH=/repo/lean/.lake/build/lib/lean /toolchain/bin/lean /repo/lean/DemoTest/Audit.lean --json
error: DemoTest/Audit.lean:18:0: demoTest audit: DemoTest.Audit does not import DemoTest.Lint
info: DemoTest/Audit.lean:18:0: demoTest audit: 38 files, 37 imported DemoTest modules
Some required targets logged failures:
- DemoTest.Audit
error: build failed
"""

REPLAYED_BUILD = """\
ℹ [206/210] Built DemoTest.Lint (1.2s)
info: DemoTest/Lint.lean:16:0: -- Found 0 errors in 2 declarations (plus 0 automatically generated ones) in Demo with 1 linters


-- All linting checks passed!
ℹ [208/210] Replayed DemoTest.Audit
info: DemoTest/Audit.lean:20:0: demoTest audit: 7 files, 6 imported DemoTest modules
Build completed successfully (210 jobs).
"""


def failed(warnings: int, audits: int, errors: int = 0) -> str:
    return f"check_lake_log: failed ({warnings} warning line(s), {errors} error line(s), {audits} audit line(s))\n"


def no_audit(audits: int = 0) -> str:
    return f"LOG: {audits} audit line(s), expected exactly 1\n"


def replayed(lineno: int, name: str = "DemoTest") -> str:
    return f"LOG:{lineno}: {name}.Audit was replayed, and its audit line is not counted\n"


def no_library(count: int = 0) -> str:
    return f"LAKEFILE: {count} lean_lib line(s) with a name that ends in `Test`, expected exactly 1\n" + NO_NAMES


def no_named(count: int, name: str) -> str:
    return f"LAKEFILE: {count} lean_lib line(s) with the name `{name}`, expected exactly 1\n" + NO_NAMES


def run(
    content: str | bytes | None,
    lakefile: str | None = LAKEFILE,
    stdout: io.TextIOBase | None = None,
    directory: bool = False,
) -> tuple[int, str]:
    """The exit code and stdout of `main` on a log file that holds `content`, in a repo root whose
    `lean/lakefile.lean` holds `lakefile`. With `content` `None` the log file does not exist, and with
    `lakefile` `None` the lakefile does not exist. With `directory`, the log path is a directory. The log and
    the repo root are in two separate folders. The path of the lakefile is replaced by `LAKEFILE` in stdout,
    and the path of the log by `LOG`. With `stdout` given, `main` prints to it and the text is empty."""
    out = stdout if stdout is not None else io.StringIO()
    with tempfile.TemporaryDirectory() as root_tmp, tempfile.TemporaryDirectory() as log_tmp:
        root = Path(root_tmp)
        (root / "lean").mkdir()
        lake = root / "lean" / "lakefile.lean"
        if lakefile is not None:
            lake.write_text(lakefile, encoding="utf-8")
        log = Path(log_tmp) / "lake-build.log"
        if directory:
            log.mkdir()
        elif content is not None:
            log.write_bytes(content.encode("utf-8") if isinstance(content, str) else content)
        with contextlib.redirect_stdout(out):
            code = cll.main(["check_lake_log.py", str(log), str(root)])
        text = "" if stdout is not None else out.getvalue().replace(str(lake), "LAKEFILE").replace(str(log), "LOG")
    return code, text


class Main(unittest.TestCase):
    def assert_run(self, content: str | bytes, expected: tuple[int, str]) -> None:
        got = run(content)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_clean_log_passes_with_the_ok_line(self) -> None:
        self.assert_run("Built Demo\n" + AUDIT + "Build completed successfully (4355 jobs).\n", (0, OK))

    def test_one_warning_line_fails_and_names_its_line_number(self) -> None:
        expected = "LOG:2: warning: unused variable\n" + failed(1, 1)
        self.assert_run("Built Demo\nwarning: unused variable\n" + AUDIT, (1, expected))

    def test_warning_line_and_missing_audit_line_give_both_failures(self) -> None:
        expected = "LOG:1: warning: unused variable\n" + no_audit() + failed(1, 0)
        self.assert_run("warning: unused variable\nBuild completed successfully (4355 jobs).\n", (1, expected))

    def test_zero_audit_lines_fail(self) -> None:
        self.assert_run("Built Demo\nBuild completed successfully (4355 jobs).\n", (1, no_audit() + failed(0, 0)))

    def test_two_audit_lines_fail(self) -> None:
        self.assert_run(AUDIT + "Built Demo\n" + AUDIT, (1, no_audit(2) + failed(0, 2)))

    def test_warning_inside_a_longer_line_fails(self) -> None:
        line = "warning: Demo.lean:15:9: Variable name `x` is not explicitly referenced."
        for content, lineno in ((AUDIT + line + "\n", 2), (AUDIT + "\n\n  lake: " + line + " (1)\n", 4)):
            with self.subTest(content=content):
                shown = content.split("\n")[lineno - 1]
                self.assert_run(content, (1, f"LOG:{lineno}: {shown}\n" + failed(1, 1)))

    def test_audit_like_lines_that_do_not_match_are_not_counted(self) -> None:
        prefix = "info: DemoTest/Audit.lean:19:0: "
        for line in (
            prefix + "demoTest audit: x files, 37 imported DemoTest modules",
            prefix + "demoTest audit:  38 files, 37 imported DemoTest modules",
            prefix + "demoTest audit: files, 37 imported DemoTest modules",
            prefix + "demoTest audit:  files, 37 imported DemoTest modules",
            prefix + "demoTest audit: 38 files,  imported DemoTest modules",
            prefix + "demoTest audit: 38 files, x imported DemoTest modules",
            prefix + "demoTest audit: 38 files, imported DemoTest modules",
            "info: DemoTest/Audit.lean::0: demoTest audit: 38 files, 37 imported DemoTest modules",
            "info: DemoTest/Audit.lean:19:: demoTest audit: 38 files, 37 imported DemoTest modules",
            "info: DemoTest/Audit.lean:x:0: demoTest audit: 38 files, 37 imported DemoTest modules",
            "info: DemoTest/Audit.lean:19:x: demoTest audit: 38 files, 37 imported DemoTest modules",
            "info: DemoTest/Audit.lean:19: demoTest audit: 38 files, 37 imported DemoTest modules",
            prefix + "demoTest audit: 38 file, 37 imported DemoTest modules",
            prefix + "demotest audit: 38 files, 37 imported DemoTest modules",
            prefix + "DemoTest audit: 38 files, 37 imported DemoTest modules",
            prefix + "demoTest audit: 38 files",
            "info: DemoTest/Lint.lean:19:0: demoTest audit: 38 files, 37 imported DemoTest modules",
            "info: OtherTest/Audit.lean:19:0: otherTest audit: 38 files, 37 imported OtherTest modules",
            "info: OtherTest/Audit.lean:19:0: demoTest audit: 38 files, 37 imported DemoTest modules",
            "info: DemoTest/Audit.lean:19:0: otherTest audit: 38 files, 37 imported DemoTest modules",
            "demoTest audit: 38 files, 37 imported DemoTest modules",
            "  " + AUDIT.rstrip("\n"),
            "- " + AUDIT.rstrip("\n"),
        ):
            with self.subTest(line=line):
                self.assert_run(line + "\n", (1, no_audit() + failed(0, 0)))
                self.assert_run(line + "\n" + AUDIT, (0, OK))

    def test_error_line_with_the_audit_text_is_an_error_line_and_is_not_counted_as_an_audit_line(self) -> None:
        for line in (
            "error: DemoTest/Audit.lean:19:0: demoTest audit: A does not import B",
            "error: DemoTest/Audit.lean:19:0: demoTest audit: 38 files, 37 imported DemoTest modules",
        ):
            with self.subTest(line=line):
                self.assert_run(line + "\n", (1, f"LOG:1: {line}\n" + no_audit() + failed(0, 0, 1)))
                self.assert_run(line + "\n" + AUDIT, (1, f"LOG:1: {line}\n" + failed(0, 1, 1)))

    def test_one_error_line_fails_and_names_its_line_number(self) -> None:
        expected = "LOG:2: error: build failed\n" + failed(0, 1, 1)
        self.assert_run("Built Demo\nerror: build failed\n" + AUDIT, (1, expected))
        self.assert_run(AUDIT + "error: build failed\n", (1, expected))

    def test_error_inside_a_longer_line_fails(self) -> None:
        line = "error: Demo.lean:15:9: unknown identifier `x`"
        for content, lineno in ((AUDIT + line + "\n", 2), (AUDIT + "\n\n  lake: " + line + " (1)\n", 4)):
            with self.subTest(content=content):
                shown = content.split("\n")[lineno - 1]
                self.assert_run(content, (1, f"LOG:{lineno}: {shown}\n" + failed(0, 1, 1)))

    def test_text_with_error_and_no_colon_directly_after_it_is_no_error_line(self) -> None:
        for line in (
            "info: DemoTest/Lint.lean:16:0: -- Found 0 errors in 336 declarations",
            "error : x",
            "errors: 0",
            "Error: x",
            "ERROR: x",
        ):
            with self.subTest(line=line):
                self.assert_run(line + "\n" + AUDIT, (0, OK))

    def test_warning_lines_are_printed_before_error_lines_and_both_are_counted(self) -> None:
        content = "error: a\nwarning: b\n" + AUDIT + "error: c\nwarning: d\n"
        expected = "LOG:2: warning: b\nLOG:5: warning: d\nLOG:1: error: a\nLOG:4: error: c\n" + failed(2, 1, 2)
        self.assert_run(content, (1, expected))

    def test_piece_with_both_texts_is_a_warning_and_an_error_line(self) -> None:
        line = "warning: x error: y"
        self.assert_run(line + "\n" + AUDIT, (1, f"LOG:1: {line}\nLOG:1: {line}\n" + failed(1, 1, 1)))

    def test_error_and_no_audit_line_give_both_failures(self) -> None:
        expected = "LOG:1: error: build failed\n" + no_audit() + failed(0, 0, 1)
        self.assert_run("error: build failed\n", (1, expected))

    def test_error_piece_is_reported_without_its_control_sequences_and_after_a_carriage_return(self) -> None:
        content = "[1/2] Running\r\x1b[31merror: x\x1b[0m\n" + AUDIT
        self.assert_run(content, (1, "LOG:1: error: x\n" + failed(0, 1, 1)))
        self.assert_run("error: x\r\n" + AUDIT.replace("\n", "\r\n"), (1, "LOG:1: error: x\n" + failed(0, 1, 1)))

    def test_error_that_a_control_sequence_match_hides_is_reported_as_the_line(self) -> None:
        self.assert_run("\x1b[error: x\r\n" + AUDIT, (1, "LOG:1: \x1b[error: x\n" + failed(0, 1, 1)))
        self.assert_run("a\rb \x1b[error: x\n" + AUDIT, (1, "LOG:1: a\rb \x1b[error: x\n" + failed(0, 1, 1)))

    def test_audit_line_with_other_numbers_of_one_or_more_digits_is_counted(self) -> None:
        for line in (
            "info: DemoTest/Audit.lean:7:12: demoTest audit: 5 files, 1234 imported DemoTest modules",
            "info: DemoTest/Audit.lean:1203:4: demoTest audit: 120 files, 0 imported DemoTest modules",
        ):
            with self.subTest(line=line):
                self.assert_run(line + "\n", (0, OK))

    def test_empty_log_fails_with_zero_audit_lines(self) -> None:
        self.assert_run("", (1, no_audit() + failed(0, 0)))

    def test_undecodable_bytes_are_replaced(self) -> None:
        self.assert_run(b"\xff\xfe Built\n" + AUDIT.encode("utf-8"), (0, OK))
        expected = "LOG:1: � warning: x\n" + failed(1, 1)
        self.assert_run(b"\xff warning: x\n" + AUDIT.encode("utf-8"), (1, expected))

    def test_crlf_log_passes_and_reports_a_warning_line_without_the_carriage_return(self) -> None:
        crlf_audit = AUDIT.replace("\n", "\r\n")
        self.assert_run("Built Demo\r\n" + crlf_audit, (0, OK))
        self.assert_run("warning: x\r\n" + crlf_audit, (1, "LOG:1: warning: x\n" + failed(1, 1)))

    def test_audit_line_after_a_control_sequence_or_a_carriage_return_is_counted(self) -> None:
        for content in (
            "\x1b[2K\r" + AUDIT,
            "\x1b[2K" + AUDIT,
            "\x1b[36;1m" + AUDIT.rstrip("\n") + "\x1b[0m\n",
            "\x1b[38:5:6m" + AUDIT,
            "\x1b[1~" + AUDIT,
            "\x1b[0 q" + AUDIT,
            "\x1b[<=>m" + AUDIT,
            "[4353/4355] Running DemoTest.Audit\r" + AUDIT,
        ):
            with self.subTest(content=content):
                self.assert_run(content, (0, OK))

    def test_audit_line_after_an_escape_that_is_not_a_control_sequence_is_not_counted(self) -> None:
        for content in ("\x1b(B" + AUDIT, "\x1b]8;;https://example.org\x1b\\" + AUDIT, "\x1b" + AUDIT):
            with self.subTest(content=content):
                self.assert_run(content, (1, no_audit() + failed(0, 0)))

    def test_warning_that_a_control_sequence_match_hides_is_reported_as_the_line(self) -> None:
        self.assert_run("\x1b[warning: x\r\n" + AUDIT, (1, "LOG:1: \x1b[warning: x\n" + failed(1, 1)))
        self.assert_run("a\rb \x1b[warning: x\n" + AUDIT, (1, "LOG:1: a\rb \x1b[warning: x\n" + failed(1, 1)))

    def test_warning_piece_is_reported_without_its_control_sequences(self) -> None:
        content = "[1/2] Running\r\x1b[33mwarning: x\x1b[0m\n" + AUDIT
        self.assert_run(content, (1, "LOG:1: warning: x\n" + failed(1, 1)))

    def test_missing_log_fails(self) -> None:
        got = run(None)
        expected = (1, "LOG: missing\n" + NO_LOG)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_directory_as_the_log_is_not_readable(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            try:
                open(tmp, "rb").close()
                reason = None
            except OSError as exc:
                reason = exc.strerror
        self.assertIsNotNone(reason, "expected an OSError from open() on a directory, observed none")
        got = run(None, directory=True)
        expected = (1, f"LOG: not readable: {reason}\n" + NO_LOG)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw = io.BytesIO()
        out = io.TextIOWrapper(raw, encoding="ascii", errors="strict")
        code, _ = run("warning: unused ∀ binder\n" + AUDIT, stdout=out)
        out.flush()
        lines = raw.getvalue().decode("ascii").splitlines()
        got = (code, len(lines), lines[0].split(":1: ", 1)[-1], lines[-1] + "\n")
        expected = (1, 2, "warning: unused \\u2200 binder", failed(1, 1))
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_error_handler_of_stdout_is_restored(self) -> None:
        for content in ("warning: unused ∀ binder\n" + AUDIT, AUDIT, None):
            with self.subTest(content=content):
                out = io.TextIOWrapper(io.BytesIO(), encoding="ascii", errors="strict")
                run(content, stdout=out)
                self.assertEqual(out.errors, "strict", f"expected 'strict', observed {out.errors!r}")

    def test_wrong_argument_count_exits_2_with_the_usage_line(self) -> None:
        for argv in (["check_lake_log.py"], ["check_lake_log.py", "a.log", "root", "more"]):
            with self.subTest(argv=argv):
                out, err = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    code = cll.main(argv)
                got = (code, out.getvalue(), err.getvalue())
                expected = (2, "", "Usage: check_lake_log.py LOG [REPO_ROOT]\n")
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class Replay(unittest.TestCase):
    def assert_run(self, content: str, expected: tuple[int, str]) -> None:
        got = run(content)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_log_of_the_replay_line_and_the_audit_line_fails_with_the_replay_line_and_zero_audit_lines(self) -> None:
        self.assert_run(REPLAY + AUDIT, (1, replayed(1) + no_audit() + failed(0, 0)))

    def test_log_of_a_built_audit_and_the_audit_line_passes(self) -> None:
        self.assert_run(BUILT + AUDIT, (0, OK))

    def test_replay_of_another_module_beside_a_built_audit_passes(self) -> None:
        self.assert_run("ℹ [232/236] Replayed DemoTest.Lint\n" + BUILT + AUDIT, (0, OK))

    def test_replay_text_of_another_module_or_another_library_is_no_replay_piece(self) -> None:
        for line in (
            "ℹ [234/236] Replayed DemoTest.AuditTwo",
            "ℹ [234/236] Replayed DemoTest.Audit.Sub",
            "ℹ [234/236] Replayed DemoTest.Audit:c.o",
            "ℹ [234/236] Replayed DemoTest.Audit:ltar",
            "ℹ [234/236] Replayed OtherTest.Audit",
            "ℹ [234/236] Replayed DemoTest.Audit_x",
            "ℹ [234/236] Replayed DemoTest.Audit2",
            "ℹ [234/236] Replayed DemoTestXAudit",
            "ℹ [234/236] Replayed DemoTest/Audit",
            "ℹ [234/236] Replayed  DemoTest.Audit",
            "ℹ [234/236] replayed DemoTest.Audit",
            "ℹ [234/236] Replayed \rDemoTest.Audit",
            "Replayed DemoTest.Audit",
        ):
            with self.subTest(line=line):
                self.assert_run(line + "\n" + AUDIT, (0, OK))

    def test_replay_text_with_other_text_before_and_after_it_is_a_replay_piece(self) -> None:
        content = "lake: " + REPLAY.rstrip("\n") + " (12ms), done\n" + AUDIT
        self.assert_run(content, (1, replayed(1) + no_audit() + failed(0, 0)))

    def test_replay_piece_after_a_control_sequence_or_a_carriage_return_is_read(self) -> None:
        for content in (
            "\x1b[2K\r" + REPLAY,
            "\x1b[2K" + REPLAY,
            "\x1b[36;1m" + REPLAY.rstrip("\n") + "\x1b[0m\n",
            "ℹ [234/236]\x1b[0m Replayed \x1b[1mDemoTest.Audit\n",
            "[233/236] Running DemoTest.Lint\r" + REPLAY,
            REPLAY.replace("\n", "\r\n"),
        ):
            with self.subTest(content=content):
                self.assert_run(content + AUDIT, (1, replayed(1) + no_audit() + failed(0, 0)))

    def test_two_replay_pieces_give_two_lines_each_with_its_line_number(self) -> None:
        content = REPLAY + AUDIT + "Build completed successfully (236 jobs).\n" + REPLAY
        self.assert_run(content, (1, replayed(1) + replayed(4) + no_audit() + failed(0, 0)))
        content = AUDIT + REPLAY.rstrip("\n") + "\r" + REPLAY
        self.assert_run(content, (1, replayed(2) + replayed(2) + no_audit() + failed(0, 0)))

    def test_replay_line_is_printed_after_the_warning_and_the_error_line_and_before_the_count_line(self) -> None:
        content = "error: a\n" + REPLAY + "warning: b\n" + AUDIT
        expected = "LOG:3: warning: b\nLOG:1: error: a\n" + replayed(2) + no_audit() + failed(1, 0, 1)
        self.assert_run(content, (1, expected))


class TestLibrary(unittest.TestCase):
    def assert_run(self, content: str, lakefile: str | None, expected: tuple[int, str]) -> None:
        got = run(content, lakefile)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_bare_library_name_is_read(self) -> None:
        self.assert_run(AUDIT, "import Lake\nlean_lib Demo\nlean_lib DemoLint\nlean_lib DemoTest where\n", (0, OK))
        self.assert_run(AUDIT, "lean_lib DemoTest\n" + LIBS, (0, OK))

    def test_package_name_is_not_read(self) -> None:
        for package in ("package «demo» where\n", "package «Other» where\n", "package «OtherTest» where\n", ""):
            with self.subTest(package=package):
                self.assert_run(AUDIT, package + LIBS + "lean_lib «DemoTest» where\n", (0, OK))

    def test_only_the_first_letter_goes_to_lower_case(self) -> None:
        audit = "info: DemoLibTest/Audit.lean:19:0: demoLibTest audit: 6 files, 5 imported DemoLibTest modules\n"
        lakefile = "lean_lib «DemoLib»\nlean_lib «DemoLibLint»\nlean_lib «DemoLibTest» where\n"
        self.assert_run(audit, lakefile, (0, OK))
        wrong = "info: DemoLibTest/Audit.lean:19:0: demolibTest audit: 6 files, 5 imported DemoLibTest modules\n"
        self.assert_run(wrong, lakefile, (1, no_audit() + failed(0, 0)))
        self.assert_run(AUDIT, lakefile, (1, no_audit() + failed(0, 0)))

    def test_replay_piece_is_read_under_the_test_library_name_of_the_lakefile(self) -> None:
        audit = SymbolicLink.OTHER_AUDIT
        expected = replayed(1, "OtherTest") + no_audit() + failed(0, 0)
        self.assert_run("ℹ [234/236] Replayed OtherTest.Audit\n" + audit, OTHER_LAKEFILE, (1, expected))
        self.assert_run(REPLAY + audit, OTHER_LAKEFILE, (0, OK))

    def test_library_name_that_is_not_an_identifier_is_refused(self) -> None:
        for name, line in (
            ("De.oTest", "lean_lib «De.oTest» where"),
            ('"demoTest', 'lean_lib "demoTest where'),
            ("9xTest", "lean_lib 9xTest"),
            ("_Test", "lean_lib «_Test»"),
        ):
            with self.subTest(line=line):
                expected = f"LAKEFILE:3: library name `{name}` is not a letter followed by letters, digits or `_`\n"
                self.assert_run(AUDIT, "import Lake\n\n" + line + "\n", (1, expected + NO_NAMES))

    def test_lakefile_without_a_test_library_line_fails(self) -> None:
        for lakefile in (
            "",
            "import Lake\nlean_lib «Demo»\nlean_lib «DemoLint»\n",
            "-- lean_lib «DemoTest»\n",
            '-- a "quote\n/-\nlean_lib «DemoTest»\n-/\n',
            "x lean_lib «DemoTest»\n",
            "@[default_target lean_lib «DemoTest»\n",
            "lean_libs «DemoTest»\n",
            "lean_lib\n  «DemoTest» where\n",
            "lean_lib «DemoTests»\n",
            "/- lean_lib «DemoTest» -/\n",
            "/-\nlean_lib «DemoTest» where\n-/\n",
            "/- /- nested -/\nlean_lib «DemoTest» where\n-/\n",
            "/-- A docstring.\nlean_lib «DemoTest» where\n-/\nlean_lib «Demo»\n",
            "/- no end\nlean_lib «DemoTest» where\n",
        ):
            with self.subTest(lakefile=lakefile):
                self.assert_run(AUDIT, lakefile, (1, no_library()))

    def test_library_line_beside_comments_and_strings_is_read(self) -> None:
        for lakefile in (
            "/-\nlean_lib «OldTest» where\n-/\nlean_lib «DemoTest» where\n",
            "/- /- nested -/ -/\nlean_lib «DemoTest» where\n",
            "-- lean_lib «OldTest»\nlean_lib «DemoTest» -- the tests\n",
            'require x from git "https://example.org/-/x"\nlean_lib «DemoTest»\n',
            'def s := "a \\" /- b"\nlean_lib «DemoTest»\n',
            "  lean_lib «DemoTest»\n",
            "@[default_target] lean_lib «DemoTest» where\n",
            "@[default_target]lean_lib «DemoTest» where\n",
            "  @[default_target] @[other] lean_lib «DemoTest» where\n",
            "/- tests -/ lean_lib «DemoTest»\n",
        ):
            with self.subTest(lakefile=lakefile):
                self.assert_run(AUDIT, lakefile + LIBS, (0, OK))

    def test_quote_in_a_char_literal_starts_a_string_literal(self) -> None:
        lakefile = "def q := '\"'\n/-\nlean_lib «OldTest»\n-/\nlean_lib «DemoTest»\n"
        self.assert_run(AUDIT, lakefile, (1, no_library(2)))

    def test_lakefile_with_two_test_library_lines_fails(self) -> None:
        self.assert_run(AUDIT, "lean_lib «DemoTest» where\nlean_lib «OtherTest» where\n", (1, no_library(2)))

    def test_missing_lakefile_fails_before_the_log_is_read(self) -> None:
        self.assert_run(AUDIT, None, (1, "LAKEFILE: missing\n" + NO_NAMES))
        got = run(None, None)
        expected = (1, "LAKEFILE: missing\n" + NO_NAMES)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThreeNames(unittest.TestCase):
    def assert_both(self, lakefile: str, expected: tuple[int, str]) -> None:
        """Asserts that `run` gives `expected` with the lakefile text `lakefile`, on a log that holds the
        audit line and on a log file that does not exist."""
        for content in (AUDIT, None):
            with self.subTest(lakefile=lakefile, content=content):
                got = run(content, lakefile)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_lakefile_without_a_linter_library_line_fails_before_the_log_is_read(self) -> None:
        self.assert_both("lean_lib «Demo»\nlean_lib «DemoTest»\n", (1, no_named(0, "DemoLint")))

    def test_lakefile_with_two_linter_library_lines_fails_before_the_log_is_read(self) -> None:
        self.assert_both(LIBS + "lean_lib «DemoLint»\nlean_lib «DemoTest»\n", (1, no_named(2, "DemoLint")))

    def test_lakefile_without_a_library_line_of_the_name_fails_before_the_log_is_read(self) -> None:
        self.assert_both("lean_lib «DemoLint»\nlean_lib «DemoTest»\n", (1, no_named(0, "Demo")))

    def test_lakefile_with_two_library_lines_of_the_name_fails_before_the_log_is_read(self) -> None:
        self.assert_both("lean_lib «Demo»\n" + LIBS + "lean_lib «DemoTest»\n", (1, no_named(2, "Demo")))

    def test_test_library_name_test_alone_fails_before_the_log_is_read(self) -> None:
        expected = "LAKEFILE: the test library name `Test` leaves no library name without `Test`\n" + NO_NAMES
        self.assert_both("lean_lib «Lint»\nlean_lib «Test»\n", (1, expected))


class LinkedLean(unittest.TestCase):
    def test_lean_that_is_a_symlink_to_a_folder_is_one_line_and_the_lakefile_and_the_log_are_not_read(self) -> None:
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as other:
            root = Path(tmp)
            line = linked_lean(root, Path(other))
            log = root / "lake-build.log"
            log.write_text(AUDIT, encoding="utf-8")
            reading = mock.patch.object(cll.lakefile_names, "read", side_effect=AssertionError("a file was read"))
            with reading, contextlib.redirect_stdout(out):
                code = cll.main(["check_lake_log.py", str(log), str(root)])
        got = (code, out.getvalue())
        expected = (1, f"{line}\n{NO_NAMES}")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class GivenRoot(unittest.TestCase):
    def test_given_root_is_used_as_written_with_its_symbolic_links_not_resolved(self) -> None:
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp).resolve() / "real"
            (real / "lean").mkdir(parents=True)
            link = Path(tmp).resolve() / "link"
            link.symlink_to(real, target_is_directory=True)
            log = Path(tmp) / "lake-build.log"
            log.write_text(AUDIT, encoding="utf-8")
            with contextlib.redirect_stdout(out):
                code = cll.main(["check_lake_log.py", str(log), str(link)])
            got = (code, out.getvalue())
            expected = (1, f"{link / 'lean' / 'lakefile.lean'}: missing\n" + NO_NAMES)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ThisRepo(unittest.TestCase):
    def test_the_audit_line_of_this_repo_passes_with_the_default_root(self) -> None:
        names, failure = cll.lakefile_names.library_names(REPO)
        self.assertIsNotNone(names, f"expected the library names, observed the failure {failure!r}")
        name = names.test
        lower = name[0].lower() + name[1:]
        audit = f"info: {name}/Audit.lean:19:0: {lower} audit: 38 files, 37 imported {name} modules\n"
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "lake-build.log"
            log.write_text(audit, encoding="utf-8")
            with contextlib.redirect_stdout(out):
                code = cll.main(["check_lake_log.py", str(log)])
        got = (code, out.getvalue())
        self.assertEqual(got, (0, OK), f"expected {(0, OK)!r}, observed {got!r}")

    def test_the_library_of_this_repo_writes_the_audit_line_that_the_pattern_reads(self) -> None:
        names, failure = cll.lakefile_names.library_names(REPO)
        self.assertIsNotNone(names, f"expected the library names, observed the failure {failure!r}")
        name = names.test
        lower = name[0].lower() + name[1:]
        audit_file = REPO / "lean" / name / "Audit.lean"
        self.assertTrue(audit_file.is_file(), f"expected the file {audit_file}, observed no such file")
        message = f'logInfoAt stx m!"{lower} audit: {{files.size}} files, {{audited}} imported '
        texts = {p.name: p.read_text(encoding="utf-8") for p in sorted((REPO / "lean").glob("*.lean"))}
        holders = [file for file, text in texts.items() if message in text]
        self.assertEqual(len(holders), 1, f"expected one file of lean/ with {message!r}, observed {holders!r}")
        line = next(line for line in texts[holders[0]].split("\n") if message in line)
        template = line.split('m!"', 1)[1].rsplit('"', 1)[0]
        values = {"{files.size}": "38", "{audited}": "37"}
        written = f"info: {name}/Audit.lean:19:0: " + re.sub(r"\{[^}]*\}", lambda m: values.get(m[0], name), template)
        pattern = cll.audit_re(name).pattern
        matched = cll.audit_re(name).match(written) is not None
        self.assertTrue(matched, f"expected a match of {pattern!r} at the start of {written!r}, observed none")


class BuildLogs(unittest.TestCase):
    def assert_run(self, content: str, expected: tuple[int, str]) -> None:
        got = run(content)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_clean_build_passes(self) -> None:
        self.assert_run(CLEAN_BUILD, (0, OK))

    def test_build_with_one_linter_warning_reports_two_warning_lines(self) -> None:
        expected = (
            "LOG:2: warning: Demo/Independence/Composition.lean:15:9: "
            "Variable name `x` is not explicitly referenced.\n"
            "LOG:4: Hint: The binding can be removed (if unused) or named `_` (if used implicitly). "
            "Alternatively, prefix the name with `_` to silence this warning:\n" + failed(2, 1)
        )
        self.assert_run(WARNING_BUILD, (1, expected))

    def test_build_without_the_audit_line_fails(self) -> None:
        self.assert_run(NO_AUDIT_BUILD, (1, no_audit() + failed(0, 0)))

    def test_build_that_failed_on_an_audit_error_fails_with_its_two_error_lines_and_one_audit_line(self) -> None:
        expected = (
            "LOG:4: error: DemoTest/Audit.lean:18:0: demoTest audit: DemoTest.Audit does not import DemoTest.Lint\n"
            "LOG:8: error: build failed\n" + failed(0, 1, 2)
        )
        self.assert_run(FAILED_BUILD, (1, expected))

    def test_build_that_failed_and_was_cut_before_its_last_line_fails(self) -> None:
        cut = FAILED_BUILD.removesuffix("error: build failed\n")
        expected = (
            "LOG:4: error: DemoTest/Audit.lean:18:0: demoTest audit: DemoTest.Audit does not import DemoTest.Lint\n"
            + failed(0, 1, 1)
        )
        self.assert_run(cut, (1, expected))

    def test_build_that_replayed_the_audit_fails_with_the_replay_line_and_zero_audit_lines(self) -> None:
        self.assert_run(REPLAYED_BUILD, (1, replayed(6) + no_audit() + failed(0, 0)))


class StringLiteralName(unittest.TestCase):
    def test_library_name_in_a_string_literal_is_read(self) -> None:
        got = run(AUDIT, 'lean_lib "Demo"\nlean_lib "DemoLint"\nlean_lib "DemoTest" where\n')
        self.assertEqual(got, (0, OK), f"expected {(0, OK)!r}, observed {got!r}")


class SymbolicLink(unittest.TestCase):
    OTHER_AUDIT = "info: OtherTest/Audit.lean:19:0: otherTest audit: 3 files, 2 imported OtherTest modules\n"

    def run_link(self, content: str, folder: bool = False) -> tuple[int, str, str]:
        """The exit code, stdout and stderr of `<this interpreter> -I -B <link> <log>` with no REPO_ROOT
        argument, where the log holds `content` and `<link>` is `scripts/check_lake_log.py` of a temporary
        repo whose `lean/lakefile.lean` holds `OTHER_LAKEFILE`. The file `scripts/check_lake_log.py` is
        a symbolic link to the script under test; with `folder`, `scripts` is a symbolic link to the folder
        of that script. The log is outside the repo, and its path is replaced by `LOG` in stdout."""
        real = Path(cll.__file__).resolve()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            (root / "lean").mkdir(parents=True)
            (root / "lean" / "lakefile.lean").write_text(OTHER_LAKEFILE, encoding="utf-8")
            if folder:
                (root / "scripts").symlink_to(real.parent, target_is_directory=True)
            else:
                (root / "scripts").mkdir()
                (root / "scripts" / "check_lake_log.py").symlink_to(real)
            log = Path(tmp) / "lake-build.log"
            log.write_text(content, encoding="utf-8")
            done = subprocess.run(
                [sys.executable, "-I", "-B", str(root / "scripts" / "check_lake_log.py"), str(log)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                encoding="utf-8",
                check=False,
            )
        return done.returncode, done.stdout.replace(str(log), "LOG"), done.stderr

    def test_script_behind_a_symbolic_link_reads_the_lakefile_of_the_repo_of_the_link(self) -> None:
        got = self.run_link(self.OTHER_AUDIT)
        self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")

    def test_script_in_a_folder_behind_a_symbolic_link_reads_the_lakefile_of_the_repo_of_the_link(self) -> None:
        got = self.run_link(self.OTHER_AUDIT, folder=True)
        self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")

    def test_script_behind_a_symbolic_link_does_not_count_the_audit_line_of_the_repo_of_its_target(self) -> None:
        got = self.run_link(AUDIT)
        expected = (1, no_audit() + failed(0, 0), "")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class ParentSegment(unittest.TestCase):
    def test_script_path_with_a_parent_segment_reads_the_lakefile_of_the_repo_of_the_script(self) -> None:
        scripts = Path(cll.__file__).resolve().parent
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            (root / "lean").mkdir(parents=True)
            (root / "lean" / "lakefile.lean").write_text(OTHER_LAKEFILE, encoding="utf-8")
            (root / "scripts" / "sub").mkdir(parents=True)
            for name in ("check_lake_log.py", "lakefile_names.py"):
                (root / "scripts" / name).write_bytes((scripts / name).read_bytes())
            log = Path(tmp) / "lake-build.log"
            log.write_text(SymbolicLink.OTHER_AUDIT, encoding="utf-8")
            done = subprocess.run(
                [sys.executable, "-I", "-B", "../check_lake_log.py", str(log)],
                cwd=root / "scripts" / "sub",
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                encoding="utf-8",
                check=False,
            )
        got = (done.returncode, done.stdout, done.stderr)
        self.assertEqual(got, (0, OK, ""), f"expected {(0, OK, '')!r}, observed {got!r}")


class BrokenFlush(io.TextIOWrapper):
    """A text stream whose `flush` raises `BrokenPipeError` on its first call while the error handler is
    `backslashreplace`, and on no other call."""

    raised = False

    def flush(self) -> None:
        if self.errors == "backslashreplace" and not self.raised:
            self.raised = True
            raise BrokenPipeError(32, "Broken pipe")
        super().flush()


class FlushError(unittest.TestCase):
    def test_error_handler_of_stdout_is_restored_when_the_flush_raises(self) -> None:
        out = BrokenFlush(io.BytesIO(), encoding="ascii", errors="strict")
        try:
            run(AUDIT, stdout=out)
            raised = None
        except BrokenPipeError:
            raised = "BrokenPipeError"
        got = (raised, out.raised, out.errors)
        expected = ("BrokenPipeError", True, "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class CommentMarks(unittest.TestCase):
    def test_library_line_after_a_line_comment_mark_in_an_attribute_is_not_read(self) -> None:
        got = run(AUDIT, "@[x -- ] lean_lib «OldTest»\nlean_lib «DemoTest»\n" + LIBS)
        self.assertEqual(got, (0, OK), f"expected {(0, OK)!r}, observed {got!r}")

    def test_block_comment_between_lean_lib_and_the_name_is_not_read_as_the_name(self) -> None:
        got = run(AUDIT, "lean_lib /- «OldTest» -/ «DemoTest»\n" + LIBS)
        self.assertEqual(got, (0, OK), f"expected {(0, OK)!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
