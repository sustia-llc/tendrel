#!/usr/bin/env python3
"""Unit tests for regenerate_model, with stand-in binaries (no Charon, no Aeneas and no Lean needed)."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import tomllib
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model_files as mf  # noqa: E402
import regenerate_model as rm  # noqa: E402
from test_lakefile_names import ascii_stdout, linked_script, tree_bytes  # noqa: E402

M = "generated.sha256"
FUNS_PATH, TYPES_PATH = "lean/DemoGen/Funs.lean", "lean/DemoGen/Types.lean"
FUNS_EXTERNAL, TYPES_EXTERNAL = "lean/DemoGen/FunsExternal.lean", "lean/DemoGen/TypesExternal.lean"
LAKEFILE = "import Lake\nopen Lake DSL\n\nlean_lib «DemoGen»\n\nlean_lib «Demo»\n\nlean_lib «DemoLint»\n\nlean_lib «DemoTest»\n"
AENEAS_PIN = "5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91"
CHARON_PIN = "bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9"
AENEAS_SAYS = "aeneas 5a1b6eb7"
CHARON_SAYS = "0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)"
CONFIG = (
    "[aeneas]\n"
    f'commit = "{AENEAS_PIN}"\n\n'
    "[charon]\n"
    f'commit = "{CHARON_PIN}"\n'
    'preset = "aeneas"\n'
    'opaque = ["crate::prob::Prob::is_normalized"]\n'
    'start_from = ["crate::prob::sum", "crate::kernel::Kernel::copy"]\n'
)
FUNS = (
    "public import DemoGen.Types\npublic import DemoGen.FunsExternal\n\n"
    "/-- [demo::a::f]:\n    Source: 'src/a.rs', lines 1:0-3:1 -/\ndef a.f : Nat := 0\n\n"
    "/-- [demo::b::g]:\n    Source: 'src/b.rs', lines 5:4-5:20\n    Visibility: public -/\ndef b.g : Nat := 1\n"
)
TYPES = "public import DemoGen.TypesExternal\n\n/-- [demo::a::T]\n    Source: 'src/a.rs', lines 9:0-9:9 -/\nstructure a.T where\n"
FUNS_TEMPLATE = (
    '@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact"]\n'
    "axiom alloc.vec.Vec.try_reserve_exact\n  {T : Type _} : Nat\n\n"
    "@[trait_default]\naxiom prob.Prob.is_normalized.default : Nat\n"
)
TYPES_TEMPLATE = '@[rust_type "alloc::collections::TryReserveError"]\naxiom alloc.collections.TryReserveError : Type\n'
OUTPUTS = {
    "Funs.lean": FUNS,
    "Types.lean": TYPES,
    "FunsExternal_Template.lean": FUNS_TEMPLATE,
    "TypesExternal_Template.lean": TYPES_TEMPLATE,
}
EXTERNALS = {
    FUNS_EXTERNAL: (
        "noncomputable def alloc.vec.Vec.try_reserve_exact : Nat :=\n  Classical.arbitrary _\n\n"
        "def helper : Nat := 0\n\n@[trait_default]\ndef prob.Prob.is_normalized.default : Nat := 0\n"
    ),
    TYPES_EXTERNAL: "structure alloc.collections.TryReserveError where\n",
}
A_RS, B_RS = b"pub fn f() {}\n", b"pub fn g() {}\n"
OK_COUNTS = "4 manifest line(s), 3 entry name(s)"

CHARON = """\
#!{python} -I
import json
import os
import stat
import sys

args = sys.argv[1:]
if args == ["version"]:
    print({says!r})
    sys.stderr.write({version_stderr!r})
    sys.exit({version_code})
seen = {{}}
for folder, folders, files in os.walk("."):
    for name in folders + files:
        path = os.path.join(folder, name)
        mode = os.lstat(path).st_mode
        kind = "link " + os.readlink(path) if stat.S_ISLNK(mode) else "folder" if stat.S_ISDIR(mode) else oct(stat.S_IMODE(mode))
        seen[os.path.relpath(path, ".")] = kind
names = ("RUSTC_WRAPPER", "CARGO_TARGET_DIR", "CHARON_CACHE_DIR", "REGENERATE_MODEL_TEST")
with open({record!r}, "w", encoding="utf-8") as handle:
    json.dump({{"args": args, "cwd": os.getcwd(), "seen": seen, "env": {{name: os.environ.get(name) for name in names}}}}, handle)
sys.stderr.write({stderr!r})
if {code}:
    sys.exit({code})
with open(args[args.index("--dest-file") + 1], "w", encoding="utf-8") as handle:
    handle.write("llbc of the stand-in")
"""

AENEAS = """\
#!{python} -I
import json
import os
import shutil
import sys

args = sys.argv[1:]
if args == ["-version"]:
    print({says!r})
    sys.stderr.write({version_stderr!r})
    sys.exit({version_code})
with open(args[-1], encoding="utf-8") as handle:
    llbc = handle.read()
with open({record!r}, "w", encoding="utf-8") as handle:
    json.dump({{"args": args, "cwd": os.getcwd(), "llbc": llbc}}, handle)
sys.stderr.write({stderr!r})
if {code}:
    sys.exit({code})
target = os.path.join(args[args.index("-dest") + 1], args[args.index("-subdir") + 1])
os.makedirs(target)
for name in os.listdir({outputs!r}):
    shutil.copyfile(os.path.join({outputs!r}, name), os.path.join(target, name))
"""


def sha(data: bytes) -> str:
    """The sha256 hash of `data`, made with `hashlib` and not with the module under test."""
    return hashlib.sha256(data).hexdigest()


def listing(files: dict[str, bytes]) -> str:
    """The manifest text for `files`, a map from a path to its bytes, made without the module under test."""
    return "".join(f"{sha(files[path])}  {path}\n" for path in sorted(files))


MANIFEST = listing({FUNS_PATH: FUNS.encode(), TYPES_PATH: TYPES.encode(), "../src/a.rs": A_RS, "../src/b.rs": B_RS})


class Bench:
    """A crate folder `crate` with a model root `root` below a temporary folder `tmp`, the two stand-in
    binaries `charon` and `aeneas` in `tmp/bin`, the folder `outputs` of the files that the Aeneas stand-in
    writes, and the files `charon_record` and `aeneas_record` that the stand-ins write when they translate."""

    def __init__(self, tmp: Path) -> None:
        self.tmp = tmp
        self.crate = tmp / "crate"
        self.root = self.crate / "model"
        self.outputs = tmp / "outputs"
        self.charon = tmp / "bin" / "charon"
        self.aeneas = tmp / "bin" / "aeneas"
        self.charon_record = tmp / "charon.json"
        self.aeneas_record = tmp / "aeneas.json"
        for path, data in (
            ("Cargo.toml", b'[package]\nname = "demo"\n'),
            ("src/a.rs", A_RS),
            ("src/b.rs", B_RS),
            (".git/HEAD", b"ref\n"),
            ("target/debug/x", b"x\n"),
            ("lean/Lib.lean", b"-- lib\n"),
            ("lean/.lake/packages/x", b"x\n"),
            ("sub/.lake/y", b"y\n"),
            ("sub/target/keep", b"keep\n"),
            ("sub/.git/keep", b"keep\n"),
            ("sub/model/keep", b"keep\n"),
            ("tool.sh", b"#!/bin/sh\n"),
        ):
            (self.crate / path).parent.mkdir(parents=True, exist_ok=True)
            (self.crate / path).write_bytes(data)
            os.chmod(self.crate / path, 0o644)
        os.chmod(self.crate / "tool.sh", 0o755)
        os.chmod(self.crate / "Cargo.toml", 0o600)
        os.symlink("src/a.rs", self.crate / "link")
        os.symlink("nowhere", self.crate / "dangling")
        (self.root / "lean" / "DemoGen").mkdir(parents=True)
        (self.root / "lean" / ".lake").mkdir()
        (self.root / "lean" / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
        (self.root / "model.toml").write_text(CONFIG, encoding="utf-8")
        for path, text in EXTERNALS.items():
            (self.root / path).write_text(text, encoding="utf-8")
        self.outputs.mkdir()
        for name, text in OUTPUTS.items():
            (self.outputs / name).write_text(text, encoding="utf-8")
        self.charon.parent.mkdir()
        self.stand_in_charon()
        self.stand_in_aeneas()

    def stand_in(self, path: Path, text: str) -> None:
        """Writes the executable file `path` with the text `text`."""
        path.write_text(text, encoding="utf-8")
        os.chmod(path, 0o755)

    def stand_in_charon(self, says: str = CHARON_SAYS, code: int = 0, stderr: str = "", version_code: int = 0) -> None:
        """Writes the Charon stand-in: `version` prints `says` and exits with `version_code`, after
        `"no version\\n"` on stderr for another code than 0; `cargo` writes its record, writes `stderr` on
        stderr, and exits with `code`, or writes the file of `--dest-file` for the code 0."""
        text = CHARON.format(
            python=sys.executable,
            says=says,
            record=str(self.charon_record),
            code=code,
            stderr=stderr,
            version_code=version_code,
            version_stderr="no version\n" if version_code else "",
        )
        self.stand_in(self.charon, text)

    def stand_in_aeneas(self, says: str = AENEAS_SAYS, code: int = 0, stderr: str = "", version_code: int = 0) -> None:
        """Writes the Aeneas stand-in: `-version` prints `says` and exits with `version_code`, after
        `"no version\\n"` on stderr for another code than 0; each other command line writes its record,
        writes `stderr` on stderr, and exits with `code`, or copies the files of `outputs` into the folder
        of `-dest` and `-subdir` for the code 0."""
        text = AENEAS.format(
            python=sys.executable,
            says=says,
            record=str(self.aeneas_record),
            code=code,
            stderr=stderr,
            outputs=str(self.outputs),
            version_code=version_code,
            version_stderr="no version\n" if version_code else "",
        )
        self.stand_in(self.aeneas, text)

    def run(self, *flags: str, charon: str | None = None, aeneas: str | None = None) -> tuple[int, str, str]:
        """The exit code, stdout and stderr of the command with the flags `flags`, the two stand-ins, or the
        binaries `charon` and `aeneas`, and the root of the bench."""
        binaries = [str(self.charon) if charon is None else charon, str(self.aeneas) if aeneas is None else aeneas]
        return main_output(["regenerate_model.py", *flags, *binaries, str(self.root)])

    def record(self, path: Path) -> dict | None:
        """The record that a stand-in wrote at `path`, or `None` when it wrote none."""
        if not os.path.lexists(path):
            return None
        return json.loads(path.read_text(encoding="utf-8"))

    def write_tracked(self, funs: str = FUNS, types: str = TYPES, manifest: str = MANIFEST) -> None:
        """Writes the two generated files and the manifest of the root with the texts `funs`, `types` and
        `manifest`."""
        for path, text in ((FUNS_PATH, funs), (TYPES_PATH, types), (M, manifest)):
            (self.root / path).write_text(text, encoding="utf-8")


def main_output(argv: list[str]) -> tuple[int, str, str]:
    """The exit code, stdout and stderr of `rm.main(argv)`."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = rm.main(argv)
    return code, out.getvalue(), err.getvalue()


@contextlib.contextmanager
def bench() -> object:
    """A `Bench` in a temporary folder whose path has its symbolic links resolved."""
    with tempfile.TemporaryDirectory() as tmp:
        yield Bench(Path(tmp).resolve())


class Case(unittest.TestCase):
    def fails(self, made: Bench, lines: list[str], *flags: str, stderr: str = "", **binaries: str) -> None:
        """Asserts that the command on `made` with the flags `flags` prints `lines` and the count line of
        `len(lines)` failures, prints `stderr` on stderr, exits 1, and changes no path below the crate
        folder."""
        before = tree_bytes(made.crate)
        got = made.run(*flags, **binaries)
        after = tree_bytes(made.crate)
        out = "".join(f"{line}\n" for line in lines) + f"regenerate_model: failed ({len(lines)} failure(s))\n"
        self.assertEqual(got, (1, out, stderr), f"expected {(1, out, stderr)!r}, observed {got!r}")
        changed = sorted(path for path in set(before) | set(after) if before.get(path, b"-") != after.get(path, b"-"))
        self.assertEqual(changed, [], f"expected no changed path below the crate folder, observed {changed!r}")


class Write(Case):
    def test_write_adds_the_two_generated_files_and_then_the_manifest(self) -> None:
        with bench() as made:
            before = tree_bytes(made.crate)
            got = made.run()
            after = tree_bytes(made.crate)
            modes = [stat.S_IMODE(os.lstat(made.root / path).st_mode) for path in (FUNS_PATH, TYPES_PATH, M)]
            failures = mf.manifest_failures(made.root)
        out = (
            f"{FUNS_PATH}: added\n{TYPES_PATH}: added\n{M}: added\n"
            f"regenerate_model: ok (3 added, 0 updated, {OK_COUNTS})\n"
        )
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")
        added = {path: after[path] for path in after if path not in before}
        expected = {f"model/{FUNS_PATH}": FUNS.encode(), f"model/{TYPES_PATH}": TYPES.encode(), f"model/{M}": MANIFEST.encode()}
        self.assertEqual(added, expected, f"expected the new paths {expected!r}, observed {added!r}")
        changed = sorted(path for path in before if before[path] != after[path])
        self.assertEqual(changed, [], f"expected no other changed path, observed {changed!r}")
        self.assertEqual(modes, [0o644] * 3, f"expected the bits 0o644 three times, observed {[oct(mode) for mode in modes]}")
        self.assertEqual(failures, [], f"expected no line of manifest_failures, observed {failures!r}")

    def test_write_updates_a_path_with_other_bytes_and_leaves_a_path_with_those_bytes(self) -> None:
        with bench() as made:
            made.write_tracked(funs=FUNS + "-- old\n", manifest=MANIFEST.replace("a", "b", 1))
            os.chmod(made.root / FUNS_PATH, 0o600)
            inode = os.lstat(made.root / TYPES_PATH).st_ino
            got = made.run()
            after = {path: (made.root / path).read_text(encoding="utf-8") for path in (FUNS_PATH, TYPES_PATH, M)}
            kept = os.lstat(made.root / TYPES_PATH).st_ino == inode
            mode = stat.S_IMODE(os.lstat(made.root / FUNS_PATH).st_mode)
            left = sorted(path for path in tree_bytes(made.root) if ".regenerate_model-" in path)
        out = f"{FUNS_PATH}: updated\n{M}: updated\nregenerate_model: ok (0 added, 2 updated, {OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")
        expected = {FUNS_PATH: FUNS, TYPES_PATH: TYPES, M: MANIFEST}
        self.assertEqual(after, expected, f"expected {expected!r}, observed {after!r}")
        self.assertEqual((kept, mode, left), (True, 0o644, []), f"observed {(kept, oct(mode), left)!r}")

    def test_write_of_a_tree_that_fits_writes_no_path(self) -> None:
        with bench() as made:
            made.write_tracked()
            before = tree_bytes(made.crate)
            inodes = [os.lstat(made.root / path).st_ino for path in (FUNS_PATH, TYPES_PATH, M)]
            got = made.run()
            same = [os.lstat(made.root / path).st_ino for path in (FUNS_PATH, TYPES_PATH, M)] == inodes
            after = tree_bytes(made.crate)
        out = f"regenerate_model: ok (0 added, 0 updated, {OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")
        self.assertEqual((same, after == before), (True, True), f"observed {(same, after == before)!r}")

    def test_write_puts_no_template_below_the_root_and_removes_the_temporary_folder(self) -> None:
        with bench() as made:
            got = made.run()
            names = sorted(path for path in tree_bytes(made.root) if "Template" in path)
            charon, aeneas = made.record(made.charon_record), made.record(made.aeneas_record)
            folders = [charon["cwd"], aeneas["cwd"]]
            there = [os.path.lexists(folder) for folder in folders]
        self.assertEqual(got[0], 0, f"expected exit 0, observed {got!r}")
        self.assertEqual((names, there), ([], [False, False]), f"observed {(names, folders, there)!r}")

    def test_write_that_fails_on_a_path_prints_its_line_writes_no_later_path_and_exits_1(self) -> None:
        with bench() as made:
            real = rm.write_file

            def write_file(target: Path, data: bytes, mode: int) -> None:
                if target.name == "Types.lean":
                    raise PermissionError(13, "Permission denied", str(target))
                real(target, data, mode)

            with mock.patch.object(rm, "write_file", write_file):
                got = made.run()
            there = [os.path.lexists(made.root / path) for path in (FUNS_PATH, TYPES_PATH, M)]
        out = f"{FUNS_PATH}: added\n{TYPES_PATH}: not written: Permission denied\nregenerate_model: failed (1 failure(s))\n"
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
        self.assertEqual(there, [True, False, False], f"expected {[True, False, False]!r}, observed {there!r}")

    def test_write_file_makes_the_folder_and_removes_its_temporary_file_when_the_move_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "a" / "b" / "x.lean"
            rm.write_file(target, b"one\n", 0o644)
            got = (target.read_bytes(), stat.S_IMODE(os.lstat(target).st_mode), sorted(os.listdir(target.parent)))
            self.assertEqual(got, (b"one\n", 0o644, ["x.lean"]), f"observed {got!r}")
            seen: list[str] = []

            def replace(source: str, destination: object) -> None:
                seen.append(Path(source).name)
                raise PermissionError(13, "Permission denied", str(destination))

            with mock.patch.object(os, "replace", replace), self.assertRaises(PermissionError):
                rm.write_file(target, b"two\n", 0o644)
            got = (target.read_bytes(), sorted(os.listdir(target.parent)), [name.startswith(".regenerate_model-") for name in seen])
            self.assertEqual(got, (b"one\n", ["x.lean"], [True]), f"observed {got!r} for the temporary names {seen!r}")


class Check(Case):
    def test_check_of_a_root_with_no_generated_file_prints_three_missing_lines_and_writes_no_file(self) -> None:
        with bench() as made:
            before = tree_bytes(made.crate)
            got = made.run("--check")
            after = tree_bytes(made.crate)
        out = f"{FUNS_PATH}: missing\n{TYPES_PATH}: missing\n{M}: missing\nregenerate_model: 3 path(s) to write\n"
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
        self.assertEqual(after, before, "expected no changed path below the crate folder")

    def test_check_prints_differs_for_each_path_with_other_bytes_and_writes_no_file(self) -> None:
        for funs, types, manifest, lines in (
            (FUNS + "\n", TYPES, MANIFEST, [f"{FUNS_PATH}: differs"]),
            (FUNS, TYPES[:-1], MANIFEST, [f"{TYPES_PATH}: differs"]),
            (FUNS, TYPES, MANIFEST + "\n", [f"{M}: differs"]),
            (FUNS + "x", "x" + TYPES, "", [f"{FUNS_PATH}: differs", f"{TYPES_PATH}: differs", f"{M}: differs"]),
        ):
            with self.subTest(lines=lines), bench() as made:
                made.write_tracked(funs, types, manifest)
                before = tree_bytes(made.crate)
                got = made.run("--check")
                after = tree_bytes(made.crate)
                out = "".join(f"{line}\n" for line in lines) + f"regenerate_model: {len(lines)} path(s) to write\n"
                self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
                self.assertEqual(after, before, "expected no changed path below the crate folder")

    def test_check_of_a_missing_and_a_differing_path_prints_both_in_the_order_of_the_target_paths(self) -> None:
        with bench() as made:
            made.write_tracked(manifest=MANIFEST[:-1])
            (made.root / FUNS_PATH).unlink()
            got = made.run("--check")
        out = f"{FUNS_PATH}: missing\n{M}: differs\nregenerate_model: 2 path(s) to write\n"
        self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")

    def test_check_of_a_tree_that_fits_exits_0_with_the_two_counts(self) -> None:
        with bench() as made:
            made.write_tracked()
            before = tree_bytes(made.crate)
            got = made.run("--check")
            after = tree_bytes(made.crate)
        out = f"regenerate_model: ok ({OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")
        self.assertEqual(after, before, "expected no changed path below the crate folder")

    def test_check_after_a_write_exits_0(self) -> None:
        with bench() as made:
            wrote = made.run()
            got = made.run("--check")
        out = f"regenerate_model: ok ({OK_COUNTS})\n"
        self.assertEqual((wrote[0], got), (0, (0, out, "")), f"observed {(wrote, got)!r}")

    def test_check_with_a_changed_rust_file_passes_only_a_manifest_with_the_hash_of_its_bytes(self) -> None:
        with bench() as made:
            made.write_tracked()
            changed = B_RS + b"// more\n"
            (made.crate / "src" / "b.rs").write_bytes(changed)
            got = made.run("--check")
            out = f"{M}: differs\nregenerate_model: 1 path(s) to write\n"
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
            files = {FUNS_PATH: FUNS.encode(), TYPES_PATH: TYPES.encode(), "../src/a.rs": A_RS, "../src/b.rs": changed}
            made.write_tracked(manifest=listing(files))
            got = made.run("--check")
            out = f"regenerate_model: ok ({OK_COUNTS})\n"
            self.assertEqual(got, (0, out, ""), f"with its hash: expected {(0, out, '')!r}, observed {got!r}")


class Commands(Case):
    def test_charon_runs_in_a_copy_of_the_crate_without_git_target_lake_and_the_root(self) -> None:
        with bench() as made:
            got = made.run("--check")
            record = made.record(made.charon_record)
        self.assertEqual(got[0], 1, f"expected exit 1 of the check, observed {got!r}")
        seen = record["seen"]
        expected = {
            "Cargo.toml": "0o600",
            "dangling": "link nowhere",
            "lean": "folder",
            "lean/Lib.lean": "0o644",
            "link": "link src/a.rs",
            "src": "folder",
            "src/a.rs": "0o644",
            "src/b.rs": "0o644",
            "sub": "folder",
            "sub/.git": "folder",
            "sub/.git/keep": "0o644",
            "sub/model": "folder",
            "sub/model/keep": "0o644",
            "sub/target": "folder",
            "sub/target/keep": "0o644",
            "tool.sh": "0o755",
        }
        self.assertEqual(seen, expected, f"expected the copy {expected!r}, observed {seen!r}")
        folder = Path(record["cwd"])
        where = (folder.name, folder == made.crate, made.crate in folder.parents, made.root in folder.parents)
        self.assertEqual(where, ("crate", False, False, False), f"observed the folder {folder} of the Charon run")

    def test_charon_gets_the_arguments_of_model_toml_and_the_three_names_of_its_environment(self) -> None:
        with bench() as made, mock.patch.dict(os.environ, {"REGENERATE_MODEL_TEST": "kept", "RUSTC_WRAPPER": "sccache"}):
            made.run("--check")
            record = made.record(made.charon_record)
        tmp = str(Path(record["cwd"]).parent)
        arguments = [
            "cargo",
            "--preset=aeneas",
            "--opaque=crate::prob::Prob::is_normalized",
            "--start-from=crate::prob::sum",
            "--start-from=crate::kernel::Kernel::copy",
            "--dest-file",
            f"{tmp}/model.llbc",
        ]
        self.assertEqual(record["args"], arguments, f"expected {arguments!r}, observed {record['args']!r}")
        environment = {
            "RUSTC_WRAPPER": "",
            "CARGO_TARGET_DIR": f"{tmp}/target",
            "CHARON_CACHE_DIR": f"{tmp}/charon-cache",
            "REGENERATE_MODEL_TEST": "kept",
        }
        self.assertEqual(record["env"], environment, f"expected {environment!r}, observed {record['env']!r}")

    def test_charon_gets_no_opaque_and_no_start_argument_for_two_empty_lists(self) -> None:
        with bench() as made:
            text = CONFIG.replace('["crate::prob::Prob::is_normalized"]', "[]").replace(
                '["crate::prob::sum", "crate::kernel::Kernel::copy"]', "[]"
            )
            (made.root / "model.toml").write_text(text, encoding="utf-8")
            made.run("--check")
            record = made.record(made.charon_record)
        arguments = ["cargo", "--preset=aeneas", "--dest-file", f"{Path(record['cwd']).parent}/model.llbc"]
        self.assertEqual(record["args"], arguments, f"expected {arguments!r}, observed {record['args']!r}")

    def test_aeneas_gets_the_lean_arguments_with_the_gen_library_and_reads_the_file_of_charon(self) -> None:
        with bench() as made:
            made.run("--check")
            tmp = str(Path(made.record(made.charon_record)["cwd"]).parent)
            record = made.record(made.aeneas_record)
        arguments = ["-backend", "lean", "-split-files", "-no-progress-bar", "-dest", f"{tmp}/out", "-subdir", "DemoGen", f"{tmp}/model.llbc"]
        expected = {"args": arguments, "cwd": tmp, "llbc": "llbc of the stand-in"}
        self.assertEqual(record, expected, f"expected {expected!r}, observed {record!r}")

    def test_relative_binary_path_with_a_slash_is_made_absolute(self) -> None:
        with bench() as made:
            made.write_tracked()
            with contextlib.chdir(made.tmp):
                got = made.run("--check", charon="bin/charon", aeneas="./bin/aeneas")
        out = f"regenerate_model: ok ({OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")

    def test_binary_name_with_no_slash_is_found_by_the_path(self) -> None:
        with bench() as made:
            made.write_tracked()
            path = f"{made.charon.parent}{os.pathsep}{os.environ.get('PATH', '')}"
            with mock.patch.dict(os.environ, {"PATH": path}):
                got = made.run("--check", charon="charon", aeneas="aeneas")
        out = f"regenerate_model: ok ({OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")


class Pins(Case):
    def test_names_commit_holds_for_a_run_of_7_to_40_hex_digits_that_the_commit_starts_with(self) -> None:
        for output, expected in (
            (AENEAS_SAYS + "\n", True),
            (f"aeneas {AENEAS_PIN}\n", True),
            ("5a1b6eb\n", True),
            ("version (5a1b6eb7abc8), built today\n", True),
            ("line one\naeneas 5a1b6eb7\n", True),
            ("aeneas 5a1b6e\n", False),
            ("aeneas 5a1b6eb8\n", False),
            ("aeneas 5A1B6EB7\n", False),
            ("aeneas x5a1b6eb7\n", False),
            ("aeneas 5a1b6eb7z\n", False),
            ("aeneas 5a1b6eb7Z\n", False),
            ("aeneas 05a1b6eb7\n", False),
            (f"aeneas {AENEAS_PIN}0\n", False),
            ("aeneas a1b6eb7abc81\n", False),
            ("aeneas\n", False),
            ("", False),
        ):
            with self.subTest(output=output):
                got = rm.names_commit(output, AENEAS_PIN)
                self.assertEqual(got, expected, f"{output!r}: expected {expected}, observed {got}")
        got = (rm.names_commit(CHARON_SAYS + "\n", CHARON_PIN), rm.names_commit(CHARON_SAYS + "\n", AENEAS_PIN))
        self.assertEqual(got, (True, False), f"the Charon form: expected {(True, False)!r}, observed {got!r}")

    def test_run_that_a_minus_or_a_plus_follows_does_not_name_the_commit(self) -> None:
        for output, expected in (
            ("aeneas 5a1b6eb7-dirty\n", False),
            ("aeneas 5a1b6eb7+local\n", False),
            ("aeneas 5a1b6eb7abc8-1\n", False),
            (f"aeneas {AENEAS_PIN}-dirty\n", False),
            (f"aeneas {AENEAS_PIN}+\n", False),
            ("aeneas 5a1b6eb-\n", False),
            ("aeneas -5a1b6eb7\n", True),
            ("aeneas +5a1b6eb7 -dirty\n", True),
            ("aeneas 5a1b6eb7_dirty\n", True),
            ("aeneas 5a1b6eb7.dirty\n", True),
        ):
            with self.subTest(output=output):
                got = rm.names_commit(output, AENEAS_PIN)
                self.assertEqual(got, expected, f"{output!r}: expected {expected}, observed {got}")

    def test_version_lines_of_the_two_pinned_binaries_name_their_commits(self) -> None:
        """The two literals are the stdout of `aeneas -version` at the commit `5a1b6eb7…` and of
        `charon version` at the commit `bea3fcc2…`."""
        got = (
            rm.names_commit("aeneas 5a1b6eb7\n", "5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91"),
            rm.names_commit("0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)\n", "bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9"),
        )
        self.assertEqual(got, (True, True), f"expected {(True, True)!r}, observed {got!r}")

    def test_upper_case_run_is_no_run_and_names_no_commit_in_upper_case(self) -> None:
        got = (rm.RUN_RE.findall("aeneas 5A1B6EB7 5a1b6eb7\n"), rm.names_commit("aeneas 5A1B6EB7\n", AENEAS_PIN.upper()))
        expected = (["5a1b6eb7"], False)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_binary_that_prints_its_commit_with_a_dirty_mark_fails_the_pin_and_no_translation_runs(self) -> None:
        for says in ("aeneas 5a1b6eb7-dirty", "aeneas 5a1b6eb7+local"):
            with self.subTest(says=says), bench() as made:
                made.stand_in_aeneas(says=says)
                self.fails(made, [f"{made.aeneas} -version: prints `{says}`, which does not name the pinned commit {AENEAS_PIN}"], "--check")
                self.assertIsNone(made.record(made.charon_record), "expected no run of `charon cargo`")

    def test_output_that_does_not_name_its_pin_is_one_line_with_both_and_no_translation_runs(self) -> None:
        with bench() as made:
            made.stand_in_aeneas(says="aeneas e70d34ee")
            self.fails(made, [f"{made.aeneas} -version: prints `aeneas e70d34ee`, which does not name the pinned commit {AENEAS_PIN}"])
            self.assertIsNone(made.record(made.charon_record), "expected no run of `charon cargo`")
        with bench() as made:
            made.stand_in_charon(says="\n0.1.342 (0123456789abcdef0123456789abcdef01234567)\nmore")
            line = (
                f"{made.charon} version: prints `0.1.342 (0123456789abcdef0123456789abcdef01234567)`, "
                f"which does not name the pinned commit {CHARON_PIN}"
            )
            self.fails(made, [line])
            self.assertIsNone(made.record(made.charon_record), "expected no run of `charon cargo`")

    def test_both_pins_are_checked_aeneas_first(self) -> None:
        with bench() as made:
            made.stand_in_aeneas(says="")
            made.stand_in_charon(says=AENEAS_SAYS)
            self.fails(
                made,
                [
                    f"{made.aeneas} -version: prints ``, which does not name the pinned commit {AENEAS_PIN}",
                    f"{made.charon} version: prints `{AENEAS_SAYS}`, which does not name the pinned commit {CHARON_PIN}",
                ],
            )

    def test_pin_of_model_toml_is_the_commit_that_is_compared(self) -> None:
        with bench() as made:
            other = "5a1b6eb7" + "0" * 32
            (made.root / "model.toml").write_text(CONFIG.replace(AENEAS_PIN, other), encoding="utf-8")
            made.write_tracked()
            got = made.run("--check")
            self.assertEqual(got[0], 0, f"a pin that starts with the printed run: expected exit 0, observed {got!r}")
            other = "5a1b6eb8" + AENEAS_PIN[8:]
            (made.root / "model.toml").write_text(CONFIG.replace(AENEAS_PIN, other), encoding="utf-8")
            self.fails(made, [f"{made.aeneas} -version: prints `{AENEAS_SAYS}`, which does not name the pinned commit {other}"])

    def test_version_command_that_fails_is_one_line_with_the_exit_code_and_the_first_stderr_line(self) -> None:
        with bench() as made:
            made.stand_in_aeneas(version_code=3)
            self.fails(made, [f"{made.aeneas} -version failed: exit code 3: no version"], stderr="no version\n")
        with bench() as made:
            made.stand_in_charon(version_code=4)
            self.fails(made, [f"{made.charon} version failed: exit code 4: no version"], stderr="no version\n")

    def test_binary_that_does_not_start_is_one_line_with_the_error_text(self) -> None:
        with bench() as made:
            made.aeneas.unlink()
            os.chmod(made.charon, 0o644)
            self.fails(
                made,
                [f"{made.aeneas} -version failed: No such file or directory", f"{made.charon} version failed: Permission denied"],
            )


class Steps(Case):
    def test_entry_that_cannot_be_copied_is_one_line_and_charon_does_not_run(self) -> None:
        with bench() as made:
            real = shutil.copyfile

            def copyfile(source: str, target: str, **kw: object) -> object:
                if Path(source).name == "b.rs":
                    raise PermissionError(13, "Permission denied", source)
                return real(source, target, **kw)

            with mock.patch.object(shutil, "copyfile", copyfile):
                self.fails(made, [f"{made.crate / 'src' / 'b.rs'}: not copied: Permission denied"])
            self.assertIsNone(made.record(made.charon_record), "expected no run of `charon cargo`")

    def test_folder_that_cannot_be_listed_is_one_line_and_charon_does_not_run(self) -> None:
        with bench() as made:
            real = os.listdir
            before = tree_bytes(made.crate)

            def listdir(folder: str) -> list[str]:
                if folder == str(made.crate / "src"):
                    raise PermissionError(13, "Permission denied", folder)
                return real(folder)

            with mock.patch.object(os, "listdir", listdir):
                got = made.run()
            out = f"{made.crate / 'src'}: not copied: Permission denied\nregenerate_model: failed (1 failure(s))\n"
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
            self.assertEqual(tree_bytes(made.crate), before, "expected no changed path below the crate folder")
            self.assertIsNone(made.record(made.charon_record), "expected no run of `charon cargo`")

    def test_temporary_folder_that_cannot_be_made_is_one_line_and_charon_does_not_run(self) -> None:
        with bench() as made:
            before = tree_bytes(made.crate)

            def mkdtemp(**kw: object) -> str:
                raise OSError(28, "No space left on device")

            with mock.patch.object(tempfile, "mkdtemp", mkdtemp):
                got = made.run()
            out = "temporary folder: not made: No space left on device\nregenerate_model: failed (1 failure(s))\n"
            self.assertEqual(got, (1, out, ""), f"expected {(1, out, '')!r}, observed {got!r}")
            self.assertEqual(tree_bytes(made.crate), before, "expected no changed path below the crate folder")
            self.assertIsNone(made.record(made.charon_record), "expected no run of `charon cargo`")

    def test_charon_that_fails_is_one_line_with_the_exit_code_and_the_first_stderr_line_and_aeneas_does_not_run(self) -> None:
        with bench() as made:
            stderr = "\n   Compiling demo v0.1.0\nerror: could not compile `demo`\n"
            made.stand_in_charon(code=101, stderr=stderr)
            self.fails(made, [f"{made.charon} cargo failed: exit code 101:    Compiling demo v0.1.0"], stderr=stderr)
            self.assertIsNone(made.record(made.aeneas_record), "expected no run of the Aeneas translation")
            folder = made.record(made.charon_record)["cwd"]
            self.assertFalse(os.path.lexists(Path(folder).parent), f"expected the temporary folder of {folder} removed")
        with bench() as made:
            made.stand_in_charon(code=2)
            self.fails(made, [f"{made.charon} cargo failed: exit code 2"])

    def test_aeneas_that_fails_is_one_line_with_the_exit_code_and_the_first_stderr_line(self) -> None:
        with bench() as made:
            made.stand_in_aeneas(code=1, stderr="[Error] no such item\nmore\n")
            self.fails(made, [f"{made.aeneas} -backend lean failed: exit code 1: [Error] no such item"], stderr="[Error] no such item\nmore\n")

    def test_generated_file_that_aeneas_did_not_write_is_one_line(self) -> None:
        with bench() as made:
            (made.outputs / "Funs.lean").unlink()
            (made.outputs / "Types.lean").unlink()
            self.fails(
                made,
                [f"{made.aeneas} output DemoGen/Funs.lean: missing", f"{made.aeneas} output DemoGen/Types.lean: missing"],
            )

    def test_entry_of_a_template_with_no_declaration_is_one_line_and_a_declaration_with_no_entry_is_none(self) -> None:
        with bench() as made:
            text = EXTERNALS[FUNS_EXTERNAL].replace("prob.Prob.is_normalized.default", "prob.Prob.is_normalized")
            (made.root / FUNS_EXTERNAL).write_text(text.replace("noncomputable def", "theorem"), encoding="utf-8")
            (made.root / TYPES_EXTERNAL).write_text("-- structure alloc.collections.TryReserveError where\n", encoding="utf-8")
            self.fails(
                made,
                [
                    f"{FUNS_EXTERNAL}: no declaration of `alloc.vec.Vec.try_reserve_exact`, an entry of FunsExternal_Template.lean",
                    f"{FUNS_EXTERNAL}: no declaration of `prob.Prob.is_normalized.default`, an entry of FunsExternal_Template.lean",
                    f"{TYPES_EXTERNAL}: no declaration of `alloc.collections.TryReserveError`, an entry of TypesExternal_Template.lean",
                ],
            )

    def test_entry_names_of_one_template_are_compared_with_its_own_external_file(self) -> None:
        with bench() as made:
            both = EXTERNALS[FUNS_EXTERNAL] + EXTERNALS[TYPES_EXTERNAL]
            (made.root / FUNS_EXTERNAL).write_text(both, encoding="utf-8")
            (made.root / TYPES_EXTERNAL).write_text("def helper : Nat := 0\n", encoding="utf-8")
            self.fails(
                made,
                [f"{TYPES_EXTERNAL}: no declaration of `alloc.collections.TryReserveError`, an entry of TypesExternal_Template.lean"],
            )

    def test_template_with_no_external_file_is_one_line(self) -> None:
        for case, line in (
            ("missing", f"{TYPES_EXTERNAL}: missing"),
            ("symlink", f"{TYPES_EXTERNAL}: is a symlink"),
            ("folder", f"{TYPES_EXTERNAL}: is not a regular file"),
            ("bytes", f"{TYPES_EXTERNAL}: is not UTF-8"),
        ):
            with self.subTest(case=case), bench() as made:
                external = made.root / TYPES_EXTERNAL
                external.unlink()
                if case == "symlink":
                    (made.tmp / "TypesExternal.lean").write_text(EXTERNALS[TYPES_EXTERNAL], encoding="utf-8")
                    external.symlink_to(made.tmp / "TypesExternal.lean")
                elif case == "folder":
                    external.mkdir()
                elif case == "bytes":
                    external.write_bytes(b"structure alloc.collections.TryReserveError where\n\xff")
                self.fails(made, [line])

    def test_template_that_aeneas_did_not_write_needs_no_external_file(self) -> None:
        with bench() as made:
            (made.outputs / "TypesExternal_Template.lean").unlink()
            (made.root / TYPES_EXTERNAL).unlink()
            made.write_tracked()
            got = made.run("--check")
        out = "regenerate_model: ok (4 manifest line(s), 2 entry name(s))\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")

    def test_external_file_with_no_template_in_the_output_is_one_line(self) -> None:
        templates = ("FunsExternal_Template.lean", "TypesExternal_Template.lean")
        with bench() as made:
            for name in templates:
                (made.outputs / name).unlink()
            (made.root / FUNS_EXTERNAL).write_text("-- nothing\n", encoding="utf-8")
            lines = [
                f"{made.aeneas} output DemoGen/{name}: missing, and the root holds {path}"
                for name, path in zip(templates, (FUNS_EXTERNAL, TYPES_EXTERNAL))
            ]
            self.fails(made, lines)
            self.fails(made, lines, "--check")
        for kind in ("folder", "dangling symlink"):
            with self.subTest(kind=kind), bench() as made:
                (made.outputs / templates[1]).unlink()
                (made.root / TYPES_EXTERNAL).unlink()
                if kind == "folder":
                    (made.root / TYPES_EXTERNAL).mkdir()
                else:
                    os.symlink("nowhere", made.root / TYPES_EXTERNAL)
                self.fails(made, [f"{made.aeneas} output DemoGen/{templates[1]}: missing, and the root holds {TYPES_EXTERNAL}"])

    def test_entry_of_the_output_folder_with_another_name_is_one_line(self) -> None:
        known = "is none of Funs.lean, Types.lean, FunsExternal_Template.lean and TypesExternal_Template.lean"
        with bench() as made:
            os.rename(made.outputs / "FunsExternal_Template.lean", made.outputs / "FunsExternalTemplate.lean")
            (made.root / FUNS_EXTERNAL).write_text("-- nothing\n", encoding="utf-8")
            self.fails(
                made,
                [
                    f"{made.aeneas} output DemoGen/FunsExternal_Template.lean: missing, and the root holds {FUNS_EXTERNAL}",
                    f"{made.aeneas} output DemoGen/FunsExternalTemplate.lean: {known}",
                ],
            )
        with bench() as made:
            made.write_tracked()
            for name in ("Opaque.lean", "Funs.lean.bak", "A.txt"):
                (made.outputs / name).write_text("x\n", encoding="utf-8")
            lines = [f"{made.aeneas} output DemoGen/{name}: {known}" for name in ("A.txt", "Funs.lean.bak", "Opaque.lean")]
            self.fails(made, lines, "--check")

    def test_output_folder_that_cannot_be_listed_is_one_line_and_a_missing_one_is_none(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            got = rm.other_entries(out, "Demo", "aeneas output DemoGen")
            self.assertEqual(got, [], f"a missing folder: expected no line, observed {got!r}")
            (out / "DemoGen").write_text("x\n", encoding="utf-8")
            got = rm.other_entries(out, "Demo", "aeneas output DemoGen")
            expected = ["aeneas output DemoGen: not readable: Not a directory"]
            self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_target_path_below_a_symlinked_folder_is_one_line_and_no_file_is_written_through_it(self) -> None:
        for kind, line in (("symlink", "lean/DemoGen: is a symlink"), ("file", "lean/DemoGen: is not a folder")):
            for flags in ((), ("--check",)):
                with self.subTest(kind=kind, flags=flags), bench() as made:
                    for name in ("FunsExternal_Template.lean", "TypesExternal_Template.lean"):
                        (made.outputs / name).unlink()
                    shutil.rmtree(made.root / "lean" / "DemoGen")
                    outside = made.tmp / "outside"
                    outside.mkdir()
                    if kind == "symlink":
                        os.symlink(outside, made.root / "lean" / "DemoGen")
                    else:
                        (made.root / "lean" / "DemoGen").write_text("x\n", encoding="utf-8")
                    self.fails(made, [line], *flags)
                    left = sorted(os.listdir(outside))
                    self.assertEqual(left, [], f"expected no entry in the folder outside the crate, observed {left!r}")
                    self.assertIsNotNone(made.record(made.aeneas_record), "expected a run of the Aeneas translation")

    def test_external_file_behind_a_symlinked_folder_is_one_line_and_no_file_is_written_through_it(self) -> None:
        with bench() as made:
            outside = made.tmp / "outside"
            os.rename(made.root / "lean" / "DemoGen", outside)
            os.symlink(outside, made.root / "lean" / "DemoGen")
            before = tree_bytes(outside)
            self.fails(made, [f"{path}: is behind the symlink `lean/DemoGen`" for path in (FUNS_EXTERNAL, TYPES_EXTERNAL)])
            after = tree_bytes(outside)
        self.assertEqual(after, before, f"expected no change in the folder outside the crate, observed {sorted(after)!r}")

    def test_prefix_failures_give_one_line_per_prefix_and_none_below_a_prefix_with_a_line_or_a_missing_one(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "real" / "sub").mkdir(parents=True)
            (root / "file").write_text("x\n", encoding="utf-8")
            os.symlink(root / "real", root / "link")
            paths = ["real/sub/a", "link/sub/b", "link/c", "file/d/e", "gone/f/g", "top", "real/sub/file"]
            got = rm.prefix_failures(root, paths)
            expected = (["file: is not a folder", "link: is a symlink"], {"file", "link"})
            self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
            self.assertEqual(rm.prefixes("a/b/c"), ["a", "a/b"], f"observed {rm.prefixes('a/b/c')!r}")
            steps, failures = rm.plan(root, {"real/sub/a": b"a", "link/sub/b": b"b", "file/d/e": b"e", "gone/f/g": b"g", "top": b"t"})
            planned = ([("real/sub/a", "missing"), ("gone/f/g", "missing"), ("top", "missing")], expected[0])
            self.assertEqual((steps, failures), planned, f"expected {planned!r}, observed {(steps, failures)!r}")

    def test_template_with_no_axiom_command_or_not_utf8_is_one_line(self) -> None:
        for data, line in (
            (b"opaque alloc.collections.TryReserveError : Type\n", "no `axiom` command"),
            (b"", "no `axiom` command"),
            (b"axiom alloc.collections.TryReserveError : Type\n\xff", "is not UTF-8"),
        ):
            with self.subTest(data=data), bench() as made:
                (made.outputs / "TypesExternal_Template.lean").write_bytes(data)
                self.fails(made, [f"{made.aeneas} output DemoGen/TypesExternal_Template.lean: {line}"])

    def test_entry_name_of_two_axiom_commands_gives_one_line_and_counts_one_time(self) -> None:
        with bench() as made:
            (made.outputs / "TypesExternal_Template.lean").write_text(TYPES_TEMPLATE * 2 + "axiom gone : Type\n", encoding="utf-8")
            (made.root / TYPES_EXTERNAL).write_text("def other : Nat := 0\n", encoding="utf-8")
            self.fails(
                made,
                [
                    f"{TYPES_EXTERNAL}: no declaration of `alloc.collections.TryReserveError`, an entry of TypesExternal_Template.lean",
                    f"{TYPES_EXTERNAL}: no declaration of `gone`, an entry of TypesExternal_Template.lean",
                ],
            )
            (made.root / TYPES_EXTERNAL).write_text(EXTERNALS[TYPES_EXTERNAL] + "structure gone where\n", encoding="utf-8")
            made.write_tracked()
            got = made.run("--check")
        out = "regenerate_model: ok (4 manifest line(s), 4 entry name(s))\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")

    def test_rust_file_of_a_docstring_that_the_copy_lacks_is_one_line(self) -> None:
        with bench() as made:
            (made.outputs / "Types.lean").write_text(TYPES + "/-- Source: 'src/gone.rs', lines 1:0-1:1 -/\n", encoding="utf-8")
            (made.outputs / "Funs.lean").write_bytes(b"\xff")
            self.fails(made, [f"{FUNS_PATH}: is not UTF-8", "../src/gone.rs: missing"])

    def test_rust_file_is_hashed_in_the_copy(self) -> None:
        with bench() as made:
            made.write_tracked()
            real = rm.run_command

            def run_command(label: str, arguments: list[str], cwd: Path | None = None, env: object = None) -> tuple[str, str | None]:
                result = real(label, arguments, cwd, env)
                if label.endswith(" cargo"):
                    (made.crate / "src" / "a.rs").write_bytes(b"// changed after the copy\n")
                return result

            with mock.patch.object(rm, "run_command", run_command):
                got = made.run("--check")
        out = f"regenerate_model: ok ({OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")

    def test_target_path_that_is_a_symlink_or_no_regular_file_is_one_line(self) -> None:
        with bench() as made:
            (made.tmp / "Funs.lean").write_text(FUNS, encoding="utf-8")
            (made.root / FUNS_PATH).symlink_to(made.tmp / "Funs.lean")
            (made.root / TYPES_PATH).write_text(TYPES, encoding="utf-8")
            (made.root / M).mkdir()
            lines = [f"{FUNS_PATH}: is a symlink", f"{M}: is not a regular file"]
            self.fails(made, lines)
            self.fails(made, lines, "--check")
        with bench() as made:
            (made.root / M).symlink_to(made.tmp / "nowhere")
            self.fails(made, [f"{M}: is a symlink"])


KILLER = """\
#!{python} -I
import os
import signal
import subprocess
import sys
import time

if sys.argv[1:] == ["version"]:
    print({says!r})
    sys.exit(0)
late = os.environ["LATE"]
code = "; ".join(
    [
        "import os, sys, time",
        "time.sleep(0.6)",
        "os.makedirs(sys.argv[1], exist_ok=True)",
        "open(os.path.join(sys.argv[1], 'late'), 'w').close()",
        "open(sys.argv[2] + '-grandchild', 'w').close()",
    ]
)
subprocess.Popen([sys.executable, "-I", "-c", code, os.path.join(os.environ["CARGO_TARGET_DIR"], "debug"), late])
os.kill(os.getppid(), signal.{name})
time.sleep(0.5)
open(late + "-child", "w").close()
"""
CHILD = """\
import sys

sys.path.insert(0, sys.argv[1])
import regenerate_model as rm

sys.exit(rm.main(["regenerate_model.py", *sys.argv[2:]]))
"""
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT)


class Signals(Case):
    def test_signal_while_charon_runs_kills_it_and_its_child_removes_the_temporary_folder_and_ends_with_128_plus_its_number(
        self,
    ) -> None:
        """The Charon stand-in starts a child of its own, sends the signal to the process that runs the script,
        in a child process, and writes the file `late-child` outside the temporary folder half a second later
        when it still runs. Its child writes a file below the temporary folder and the file `late-grandchild`
        outside it when it still runs after 0.6 seconds."""
        for signum in SIGNALS:
            with self.subTest(signal=signum.name), bench() as made:
                scratch = made.tmp / "scratch"
                scratch.mkdir()
                made.stand_in(made.charon, KILLER.format(python=sys.executable, says=CHARON_SAYS, name=signum.name))
                before = tree_bytes(made.crate)
                arguments = [sys.executable, "-I", "-B", "-c", CHILD, str(Path(rm.__file__).resolve().parent)]
                done = subprocess.run(
                    [*arguments, str(made.charon), str(made.aeneas), str(made.root)],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    check=False,
                    env={**os.environ, "TMPDIR": str(scratch), "LATE": str(made.tmp / "late")},
                )
                time.sleep(1.5)
                left = sorted(str(path.relative_to(scratch)) for path in scratch.rglob("*"))
                late = [name for name in ("late-child", "late-grandchild") if os.path.lexists(made.tmp / name)]
                got = (done.returncode, done.stdout, left, late, tree_bytes(made.crate) == before)
                expected = (128 + signum, b"", [], [], True)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}, stderr {done.stderr!r}")

    def test_signal_in_this_process_raises_system_exit_after_the_folder_is_removed_and_the_handlers_are_set_again(self) -> None:
        for signum in SIGNALS:
            with self.subTest(signal=signum.name), bench() as made:
                marks = {number: (lambda number, frame: unhandled.append(number)) for number in SIGNALS}
                unhandled: list[int] = []
                folders: list[str] = []
                during: list[list[object]] = []
                real_command, real_mkdtemp = rm.run_command, tempfile.mkdtemp

                def mkdtemp(**kw: object) -> str:
                    folders.append(real_mkdtemp(**kw))
                    return folders[-1]

                def run_command(label: str, arguments: list[str], cwd: Path | None = None, env: object = None) -> tuple[str, str | None]:
                    if label.endswith(" cargo"):
                        during.append([signal.getsignal(number) for number in SIGNALS])
                        os.kill(os.getpid(), signum)
                    return real_command(label, arguments, cwd, env)

                before = {number: signal.signal(number, marks[number]) for number in SIGNALS}
                try:
                    with mock.patch.object(rm, "run_command", run_command), mock.patch.object(tempfile, "mkdtemp", mkdtemp):
                        try:
                            code: object = made.run()
                        except SystemExit as exit_:
                            code = f"SystemExit {exit_.code}"
                    after = [signal.getsignal(number) for number in SIGNALS]
                finally:
                    for number, handler in before.items():
                        signal.signal(number, handler)
                there = [os.path.lexists(folder) for folder in folders]
                got = (code, unhandled, during, there, after == [marks[number] for number in SIGNALS])
                expected = (f"SystemExit {128 + signum}", [], [[rm.terminate] * 3], [False], True)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
                self.assertIsNone(made.record(made.charon_record), "expected no run of the Charon translation after the signal")
                written = sorted(path for path in tree_bytes(made.root) if path in (FUNS_PATH, TYPES_PATH, M))
                self.assertEqual(written, [], f"expected no target path written, observed {written!r}")

    def test_signal_while_the_folder_is_removed_is_raised_after_the_removal_with_the_number_of_the_first_one(self) -> None:
        """`shutil.rmtree` sends two signals to this process, one after the other, before it removes the
        folder. The temporary folder of the run is made below the folder of the bench."""
        real_rmtree = shutil.rmtree
        for first, second in ((signal.SIGHUP, signal.SIGQUIT), (signal.SIGQUIT, signal.SIGTERM), (signal.SIGTERM, signal.SIGHUP)):
            with self.subTest(first=first.name), bench() as made:
                marks = {number: (lambda number, frame: unhandled.append(number)) for number in SIGNALS}
                unhandled: list[int] = []
                folders: list[str] = []

                def rmtree(path: str, *args: object, first: int = first, second: int = second, **kw: object) -> None:
                    folders.append(path)
                    os.kill(os.getpid(), first)
                    os.kill(os.getpid(), second)
                    real_rmtree(path, *args, **kw)

                before = {number: signal.signal(number, marks[number]) for number in SIGNALS}
                try:
                    with mock.patch.object(shutil, "rmtree", rmtree), mock.patch.object(tempfile, "tempdir", str(made.tmp)):
                        try:
                            code: object = made.run("--check")
                        except SystemExit as exit_:
                            code = f"SystemExit {exit_.code}"
                    after = [signal.getsignal(number) for number in SIGNALS]
                finally:
                    for number, handler in before.items():
                        signal.signal(number, handler)
                there = [os.path.lexists(folder) for folder in folders]
                got = (code, unhandled, there, after == [marks[number] for number in SIGNALS])
                expected = (f"SystemExit {128 + first}", [], [False], True)
                self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_handlers_of_before_the_call_are_set_again_after_a_run_and_after_a_folder_that_cannot_be_made(self) -> None:
        for case in ("run", "no folder"):
            with self.subTest(case=case), bench() as made:
                made.write_tracked()
                marks = {number: (lambda number, frame: None) for number in SIGNALS}
                before = {number: signal.signal(number, marks[number]) for number in SIGNALS}
                try:
                    if case == "run":
                        got = made.run("--check")[0]
                    else:
                        with mock.patch.object(tempfile, "mkdtemp", side_effect=OSError(28, "No space left on device")):
                            got = made.run("--check")[0]
                    after = [signal.getsignal(number) for number in SIGNALS]
                finally:
                    for number, handler in before.items():
                        signal.signal(number, handler)
                expected = (0 if case == "run" else 1, True)
                self.assertEqual((got, after == [marks[number] for number in SIGNALS]), expected, f"observed {(got, after)!r}")


LEAVER = """\
import subprocess
import sys

code = "; ".join(
    [
        "import signal, sys, time",
        "signal.signal(signal.SIGTERM, signal.SIG_IGN)",
        "print('ready', flush=True)",
        "time.sleep(0.5)",
        "open(sys.argv[1], 'w').close()",
    ]
)
child = subprocess.Popen(
    [sys.executable, "-I", "-c", code, sys.argv[1]],
    stdin=subprocess.DEVNULL,
    stdout=subprocess.PIPE,
    stderr=subprocess.DEVNULL,
)
child.stdout.readline()
print("done")
sys.exit(int(sys.argv[2]))
"""
SLEEPER = """\
import os
import signal
import time

os.kill(os.getppid(), signal.SIGTERM)
time.sleep(5)
"""


class RunCommand(Case):
    def test_child_that_a_command_leaves_at_its_end_with_the_code_0_or_3_is_killed_also_when_it_ignores_sigterm(self) -> None:
        """The command starts a child of its own that holds no pipe of the command, waits until that child
        ignores SIGTERM, prints a line and exits with the code. Its child writes the file `late` half a second
        later when it still runs."""
        for code, result in ((0, ("done\n", None)), (3, ("", "leaver failed: exit code 3"))):
            with self.subTest(code=code), tempfile.TemporaryDirectory() as tmp:
                late = Path(tmp) / "late"
                with contextlib.redirect_stderr(io.StringIO()):
                    got = rm.run_command("leaver", [sys.executable, "-I", "-c", LEAVER, str(late), str(code)])
                time.sleep(1.0)
                there = os.path.lexists(late)
                expected = (result, False)
                self.assertEqual((got, there), expected, f"expected {expected!r}, observed {(got, there)!r}")

    def test_command_that_runs_when_run_command_raises_is_killed_and_waited_for(self) -> None:
        """The command sends SIGTERM to this process and sleeps five seconds. The handler of this test raises
        `SystemExit`. `subprocess.Popen` keeps the process object of the command for this test."""
        started: list[subprocess.Popen[bytes]] = []
        real_popen = subprocess.Popen

        def popen(*args: object, **kw: object) -> subprocess.Popen[bytes]:
            started.append(real_popen(*args, **kw))
            return started[-1]

        def raising(number: int, frame: object) -> None:
            raise SystemExit(128 + number)

        before = signal.signal(signal.SIGTERM, raising)
        start = time.monotonic()
        try:
            with mock.patch.object(subprocess, "Popen", popen):
                try:
                    outcome: object = rm.run_command("sleeper", [sys.executable, "-I", "-c", SLEEPER])
                except SystemExit as exit_:
                    outcome = f"SystemExit {exit_.code}"
        finally:
            signal.signal(signal.SIGTERM, before)
            for process in started:
                process.stdout.close()
                process.stderr.close()
        got = (outcome, [process.returncode for process in started], time.monotonic() - start < 3)
        expected = (f"SystemExit {128 + signal.SIGTERM}", [-signal.SIGKILL], True)
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


class Config(Case):
    def test_parse_config_gives_the_five_values(self) -> None:
        got = rm.parse_config(CONFIG)
        values = rm.Config(
            AENEAS_PIN,
            CHARON_PIN,
            "aeneas",
            ["crate::prob::Prob::is_normalized"],
            ["crate::prob::sum", "crate::kernel::Kernel::copy"],
        )
        self.assertEqual(got, (values, []), f"expected {(values, [])!r}, observed {got!r}")

    def test_missing_key_is_one_line_each(self) -> None:
        for text, lines in (
            (
                "",
                [
                    "model.toml: no key `aeneas.commit`",
                    "model.toml: no key `charon.commit`",
                    "model.toml: no key `charon.preset`",
                    "model.toml: no key `charon.opaque`",
                    "model.toml: no key `charon.start_from`",
                ],
            ),
            (CONFIG.replace(f'commit = "{AENEAS_PIN}"\n', ""), ["model.toml: no key `aeneas.commit`"]),
            (CONFIG.replace(f'commit = "{CHARON_PIN}"\n', ""), ["model.toml: no key `charon.commit`"]),
            (CONFIG.replace('preset = "aeneas"\n', ""), ["model.toml: no key `charon.preset`"]),
            (CONFIG.replace('opaque = ["crate::prob::Prob::is_normalized"]\n', ""), ["model.toml: no key `charon.opaque`"]),
            (CONFIG.split("start_from")[0], ["model.toml: no key `charon.start_from`"]),
        ):
            with self.subTest(lines=lines):
                got = rm.parse_config(text)
                self.assertEqual(got, (None, lines), f"expected {(None, lines)!r}, observed {got!r}")

    def test_unknown_key_is_one_line_each_sorted_after_the_other_lines(self) -> None:
        text = 'zeta = 1\n\n[aeneas]\ncommit = "x"\nrev = "y"\n\n[charon]\n' + CONFIG.split("[charon]\n")[1] + 'extra = []\n\n[other]\nkey = 1\n'
        got = rm.parse_config(text)
        lines = [
            "model.toml: `aeneas.commit` is not 40 characters of 0-9a-f",
            "model.toml: unknown key `aeneas.rev`",
            "model.toml: unknown key `charon.extra`",
            "model.toml: unknown key `other`",
            "model.toml: unknown key `zeta`",
        ]
        self.assertEqual(got, (None, lines), f"expected {(None, lines)!r}, observed {got!r}")

    def test_value_of_another_shape_is_one_line(self) -> None:
        commit, text, items = "40 characters of 0-9a-f", "a string of one character or more, none below U+0020", "a list of such strings"
        for key, old, values, form in (
            ("aeneas.commit", f'"{AENEAS_PIN}"', ['"5a1b6eb7"', f'"{AENEAS_PIN.upper()}"', f'"{AENEAS_PIN}0"', f'"{AENEAS_PIN[:-1]}g"', "7", f'["{AENEAS_PIN}"]'], commit),
            ("charon.commit", f'"{CHARON_PIN}"', ['"bea3fcc2"', "true", f'" {CHARON_PIN}"'], commit),
            ("charon.preset", '"aeneas"', ['""', "1", '["aeneas"]', '"a\\tb"', '"a\\u0000"'], text),
            ("charon.opaque", '["crate::prob::Prob::is_normalized"]', ['"crate::a"', '[""]', '["a", 1]', '[["a"]]', '["a\\nb"]', "{ a = 1 }"], items),
            ("charon.start_from", '["crate::prob::sum", "crate::kernel::Kernel::copy"]', ['"crate::a"', '["a", ""]', "3"], items),
        ):
            for value in values:
                with self.subTest(key=key, value=value):
                    changed = CONFIG.replace(f"= {old}", f"= {value}")
                    self.assertNotEqual(changed, CONFIG, f"the test needs the value {old} in the fixture")
                    got = rm.parse_config(changed)
                    expected = (None, [f"model.toml: `{key}` is not {form}"])
                    self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")

    def test_table_name_with_another_value_is_one_line_and_no_line_of_its_keys(self) -> None:
        got = rm.parse_config('aeneas = "5a1b"\ncharon = []\n')
        lines = ["model.toml: `aeneas` is not a table", "model.toml: `charon` is not a table"]
        self.assertEqual(got, (None, lines), f"expected {(None, lines)!r}, observed {got!r}")

    def test_text_that_is_no_toml_is_one_line_with_the_message_of_the_parser(self) -> None:
        text = "[aeneas\n"
        with self.assertRaises(tomllib.TOMLDecodeError) as raised:
            tomllib.loads(text)
        got = rm.parse_config(text)
        expected = (None, [f"model.toml: not valid TOML: {raised.exception}"])
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")
        self.assertNotEqual(str(raised.exception), "", "expected a message of the parser")

    def test_model_toml_that_cannot_be_read_is_one_line_and_no_binary_runs(self) -> None:
        for case, line in (
            ("missing", "model.toml: missing"),
            ("symlink", "model.toml: is a symlink"),
            ("folder", "model.toml: is not a regular file"),
            ("bytes", "model.toml: is not UTF-8"),
            ("key", "model.toml: no key `charon.preset`"),
        ):
            with self.subTest(case=case), bench() as made:
                config = made.root / "model.toml"
                config.unlink()
                if case == "symlink":
                    (made.tmp / "model.toml").write_text(CONFIG, encoding="utf-8")
                    config.symlink_to(made.tmp / "model.toml")
                elif case == "folder":
                    config.mkdir()
                elif case == "bytes":
                    config.write_bytes(CONFIG.encode() + b"\xff")
                elif case == "key":
                    config.write_text(CONFIG.replace('preset = "aeneas"\n', ""), encoding="utf-8")
                made.stand_in_aeneas(version_code=9)
                self.fails(made, [line])

    def test_lakefile_that_does_not_fit_gives_its_line_before_the_lines_of_model_toml(self) -> None:
        with bench() as made:
            lakefile = made.root / "lean" / "lakefile.lean"
            lakefile.unlink()
            (made.root / "model.toml").unlink()
            made.stand_in_aeneas(version_code=9)
            self.fails(made, [f"{lakefile}: missing", "model.toml: missing"])
        with bench() as made:
            lakefile = made.root / "lean" / "lakefile.lean"
            lakefile.write_text("lean_lib «DemoTest»\n", encoding="utf-8")
            made.stand_in_aeneas(version_code=9)
            self.fails(made, [f"{lakefile}: 0 lean_lib line(s) with the name `Demo`, expected exactly 1"])


class CommandLine(Case):
    def test_wrong_arguments_exit_2_with_the_usage_line(self) -> None:
        usage = "Usage: regenerate_model.py [--check] CHARON AENEAS [REPO_ROOT]\n"
        for arguments in (
            [],
            ["charon"],
            ["charon", "aeneas", "root", "more"],
            ["--check"],
            ["--check", "charon"],
            ["--check", "charon", "aeneas", "root", "more"],
            ["--force", "charon", "aeneas"],
            ["--force", "charon", "aeneas", "root"],
            ["-c", "charon", "aeneas", "root"],
            ["charon", "--check", "root"],
            ["charon", "--check"],
            ["--check", "--check", "aeneas", "root"],
            ["--check", "charon", "-aeneas", "root"],
            ["", "aeneas", "root"],
            ["charon", "", "root"],
            ["--check", "charon", "", "root"],
        ):
            with self.subTest(arguments=arguments):
                got = main_output(["regenerate_model.py", *arguments])
                self.assertEqual(got, (2, "", usage), f"{arguments!r}: expected {(2, '', usage)!r}, observed {got!r}")

    def test_default_root_is_the_repo_of_the_script_path_with_links_not_resolved(self) -> None:
        with bench() as made:
            made.write_tracked()
            root, scripts = linked_script(made.tmp, Path(rm.__file__).resolve())
            for name in ("lean", M, "model.toml"):
                os.rename(made.root / name, root / name)
            os.rename(made.crate / "src", made.tmp / "src")
            for script in scripts:
                with self.subTest(script=script), mock.patch.object(rm, "__file__", script):
                    got = main_output(["regenerate_model.py", "--check", str(made.charon), str(made.aeneas)])
                    out = f"regenerate_model: ok ({OK_COUNTS})\n"
                    self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")

    def test_given_root_has_its_symbolic_links_resolved(self) -> None:
        with bench() as made:
            made.write_tracked()
            link = made.tmp / "link"
            link.symlink_to(made.root, target_is_directory=True)
            got = main_output(["regenerate_model.py", "--check", str(made.charon), str(made.aeneas), str(link)])
            record = made.record(made.charon_record)
        out = f"regenerate_model: ok ({OK_COUNTS})\n"
        self.assertEqual(got, (0, out, ""), f"expected {(0, out, '')!r}, observed {got!r}")
        self.assertIn("src/a.rs", record["seen"], f"expected the crate of the resolved root in the copy, observed {record['seen']!r}")

    def test_character_that_stdout_cannot_encode_is_printed_as_an_escape(self) -> None:
        raw, out = ascii_stdout()
        with bench() as made:
            (made.outputs / "TypesExternal_Template.lean").write_text("axiom é.T : Type\n", encoding="utf-8")
            with contextlib.redirect_stdout(out):
                code = rm.main(["regenerate_model.py", str(made.charon), str(made.aeneas), str(made.root)])
        out.flush()
        got = (code, raw.getvalue(), out.errors)
        line = f"{TYPES_EXTERNAL}: no declaration of `\\xe9.T`, an entry of TypesExternal_Template.lean\n"
        expected = (1, line.encode("ascii") + b"regenerate_model: failed (1 failure(s))\n", "strict")
        self.assertEqual(got, expected, f"expected {expected!r}, observed {got!r}")


if __name__ == "__main__":
    unittest.main()
