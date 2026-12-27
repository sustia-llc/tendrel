#!/usr/bin/env python3
"""Run Charon and Aeneas on a copy of the crate of a model root, and write the two generated files and the
manifest `generated.sha256` of the root; with `--check`, print the paths that such a write changes.

REPO_ROOT is a model root `<R>`, the crate folder is the parent folder of `<R>`, and `<L>` is the name `lib` of
`lakefile_names.library_names(<R>)`. A printed path of the root is relative to `<R>`, with `/`. The paths,
the manifest form, the source paths, the entry names and the declared names are those of `model_files.py`.
`<CHARON>` and `<AENEAS>` are the two arguments; an argument that holds `/` is made absolute, and one that
holds none is found by the `PATH`.

`<R>/model.toml` is a TOML text with two tables and five keys:

- `aeneas.commit` and `charon.commit`: 40 characters of `0-9a-f`.
- `charon.preset`: a string of one character or more, none below U+0020.
- `charon.opaque` and `charon.start_from`: lists of such strings. A list may be empty.

An output names a commit when it holds a run of 7 to 40 characters of `0-9a-f`, with no character of
`0-9A-Za-z` before it and no character of `0-9A-Za-z`, no `-` and no `+` after it, and the commit starts with
that run.

A path is behind a symlink as in `model_files.py`: a prefix of one or more of its segments, the path itself
left out, is a symlink, and its line ``<path>: is behind the symlink `<prefix>` `` names the shortest such
prefix. For a path of the output, `<prefix>` stands after `<AENEAS> output `.

A command fails when it does not start or exits with another code than 0. Its line is
`<command> failed: <reason>`, where `<reason>` is the error text when it does not start, and else
`exit code <c>`, followed by `: ` and the first line of its stderr that is not blank, when there is one. The
stderr of a command that exits with another code than 0 is written to stderr.

Failure lines, each that applies, in this order. After a step with a line, no later step runs.

1. The failure line of `lakefile_names.library_names(<R>)`. Then the lines of `model.toml`: one of
   `model.toml: missing`, `: is a symlink`, `: is not a regular file`, `: not readable: <strerror>`,
   `: is not UTF-8` and `: not valid TOML: <message>`. Else, per table `aeneas` and `charon`, in this order,
   ``model.toml: `<table>` is not a table``; or per key of the table, in the order above, the first that
   applies of ``model.toml: no key `<table>.<key>` `` and
   ``model.toml: `<table>.<key>` is not <form>``, where `<form>` is `40 characters of 0-9a-f`,
   `a string of one character or more, none below U+0020` or `a list of such strings`. Then
   ``model.toml: unknown key `<name>` `` per other key of the text and per other key of the two tables, as
   `<table>.<key>`, sorted by code point.
2. The pins. The line of the command `<AENEAS> -version`, or
   ``<AENEAS> -version: prints `<line>`, which does not name the pinned commit <aeneas.commit>`` when its
   stdout does not name `aeneas.commit`, with the first line of its stdout that is not blank. Then the same
   for the command `<CHARON> version` and `charon.commit`.
3. The copy. A temporary folder `<tmp>` gets the folder `<tmp>/crate`, a copy of the crate folder without
   its entries `.git`, `target` and `<R>`, and without each entry named `.lake` of a folder of the copy. A
   folder is copied with its entries, a regular file with its bytes and permission bits, and a symlink as a
   symlink with the same target; an entry of another kind is left out.
   `<path>: not copied: <strerror>` for the first entry that cannot be copied, or
   `temporary folder: not made: <strerror>`.
4. The command `<CHARON> cargo`, run in `<tmp>/crate`:
   `<CHARON> cargo --preset=<charon.preset> --opaque=<item>… --start-from=<item>… --dest-file <tmp>/model.llbc`,
   with one `--opaque=` argument per item of `charon.opaque` and one `--start-from=` argument per item of
   `charon.start_from`, in list order. It gets the environment of this script with `RUSTC_WRAPPER` set to
   the empty string, `CARGO_TARGET_DIR` set to `<tmp>/target` and `CHARON_CACHE_DIR` set to
   `<tmp>/charon-cache`.
5. The command `<AENEAS> -backend lean`, run in `<tmp>`:
   `<AENEAS> -backend lean -split-files -no-progress-bar -dest <tmp>/out -subdir <L>Gen <tmp>/model.llbc`.
6. The output, read from `<tmp>/out/<L>Gen`. Per generated file, `Funs.lean` first, the first that applies
   of `<AENEAS> output <L>Gen/<name>: is behind the symlink …`, `: missing`, `: is a symlink`,
   `: is not a regular file` and `: not readable: <strerror>`. Then, per template,
   `FunsExternal_Template.lean` first:
   - for a template that is missing,
     `<AENEAS> output <L>Gen/<template>: missing, and the root holds <path>` when a file, a folder or a
     symlink has the path `<path>` of its external file in `<R>`, or that path cannot be examined; a
     template that is missing has no other line;
   - the first that applies of `<AENEAS> output <L>Gen/<template>: is behind the symlink …`,
     `: is a symlink`, `: is not a regular file`, `: not readable: <strerror>`, `: is not UTF-8` and
     ``: no `axiom` command`` when the text has no entry name;
   - for the external file of the template, read from `<R>`, the first that applies of
     `<path>: is behind the symlink …`, `<path>: missing`, `<path>: is a symlink`,
     `<path>: is not a regular file`, `<path>: not readable: <strerror>` and `<path>: is not UTF-8`; and
     else, per entry name of the template that is no declared name of the external file, each one time, in
     the order of the template, ``<path>: no declaration of `<name>`, an entry of <template>``.
   Then, per entry of the folder `<tmp>/out/<L>Gen` whose name is not that of a generated file or of a
   template, sorted by name,
   `<AENEAS> output <L>Gen/<name>: is none of Funs.lean, Types.lean, FunsExternal_Template.lean and TypesExternal_Template.lean`;
   or `<AENEAS> output <L>Gen: not readable: <strerror>` for a folder that is not missing and cannot be
   listed. Then the failure lines of `model_files.manifest_hashes` for the crate folder `<tmp>/crate` and
   the two generated files of the output.
7. The target paths are the two generated files, `Funs.lean` first, and then `generated.sha256`. Per
   folder prefix of a target path, each prefix one time, sorted by code point, the first that applies of
   `<prefix>: is a symlink`, `<prefix>: is not a folder` and `<prefix>: not readable: <strerror>`. A folder
   prefix of a path is one or more of its leading segments, the path itself left out. A prefix that is
   missing gives no line, and a prefix below a prefix that has a line or is missing gives no line. Then,
   per target path below no prefix with a line, the first that applies of `<path>: is a symlink`,
   `<path>: is not a regular file` and `<path>: not readable: <strerror>`.

With one failure line or more it prints them and `regenerate_model: failed (<k> failure(s))`, writes no
file below `<R>` and exits 1. `<tmp>` is removed before the script ends. When the process receives SIGTERM,
SIGHUP or SIGQUIT between the making of `<tmp>` and its removal, the command that runs is killed with each
process of its process group, `<tmp>` is removed, and the script ends with the exit status 128 + the signal
number and no file written below `<R>`. Each command is the leader of a new session.
The handler that each of the three signals had is then set again.

A target path gets the bytes of its file of the output, and `generated.sha256` gets the text of
`model_files.manifest_text` for the hashes of `manifest_hashes`. The plan, in the order of the target
paths: `<path>: missing` for a target path that `<R>` lacks, and `<path>: differs` for one whose bytes in
`<R>` are not those bytes.

`--check` prints one line per path of the plan and writes no file below `<R>`. It ends with
`regenerate_model: ok (<n> manifest line(s), <k> entry name(s))` and exit 0 on an empty plan, with the
number of lines of the manifest text and the number of entry names of the templates, and with
`regenerate_model: <k> path(s) to write` and exit 1 otherwise.

Without `--check` it carries out the plan in that order and prints `<path>: added` or `<path>: updated`
after each path. A file gets its bytes and the permission bits `0o644`, through a temporary file whose name
starts with `.regenerate_model-` in the folder of its target and `os.replace`; a missing folder of a target
is made. It ends with
`regenerate_model: ok (<a> added, <u> updated, <n> manifest line(s), <k> entry name(s))` and exit 0. On a
path that it cannot write it prints `<path>: not written: <strerror>` and
`regenerate_model: failed (1 failure(s))`, removes the temporary file, writes no later path and exits 1. No
template is written below `<R>`.

Below `<R>` it reads `lean/lakefile.lean`, `model.toml`, the two external files and the target paths, and it
reads the crate folder for the copy.

Exit 2, printing the usage line on stderr, when the arguments after the script name are not an optional
`--check` first, then CHARON and AENEAS, which are not empty and do not start with `-`, and then an optional
REPO_ROOT. REPO_ROOT has its symbolic links resolved. It defaults to the parent of the folder of the
absolute path of this script, `.` and `..` segments removed, symbolic links not resolved. While the script
runs, a character that stdout cannot encode is printed as a backslash escape. The modules `lakefile_names`
and `model_files` are files of the folder of this script, symbolic links resolved.

Usage: regenerate_model.py [--check] CHARON AENEAS [REPO_ROOT]
"""

from __future__ import annotations

import contextlib
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Mapping
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lakefile_names  # noqa: E402
import model_files  # noqa: E402

USAGE = "Usage: regenerate_model.py [--check] CHARON AENEAS [REPO_ROOT]"
NAME = "regenerate_model"
CHECK = "--check"
CONFIG = "model.toml"
COMMIT, TEXT, ITEMS = "40 characters of 0-9a-f", "a string of one character or more, none below U+0020", "a list of such strings"
KEYS = {"aeneas": {"commit": COMMIT}, "charon": {"commit": COMMIT, "preset": TEXT, "opaque": ITEMS, "start_from": ITEMS}}
COMMIT_RE = re.compile(r"[0-9a-f]{40}")
RUN_RE = re.compile(r"(?<![0-9A-Za-z])[0-9a-f]{7,40}(?![0-9A-Za-z+-])")
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT)
SKIPPED = (".git", "target")
LAKE = ".lake"
PREFIX = ".regenerate_model-"
MODE = 0o644


class Config(NamedTuple):
    """The values of `model.toml`: the pinned commit `aeneas` of Aeneas and `charon` of Charon, and the
    preset `preset`, the opaque items `opaque` and the start items `start_from` of the Charon command."""

    aeneas: str
    charon: str
    preset: str
    opaque: list[str]
    start_from: list[str]


class Output(NamedTuple):
    """What a run gives: the map `files` from each target path to its bytes, in the order of the target
    paths, and the number `entries` of entry names of the templates."""

    files: dict[str, bytes]
    entries: int


def is_text(value: object) -> bool:
    """Whether `value` is a string of one character or more, none below U+0020."""
    return isinstance(value, str) and bool(value) and min(value) >= " "


def has_form(value: object, form: str) -> bool:
    """Whether `value` has the form `form`, one of `COMMIT`, `TEXT` and `ITEMS`."""
    if form == COMMIT:
        return isinstance(value, str) and COMMIT_RE.fullmatch(value) is not None
    if form == TEXT:
        return is_text(value)
    return isinstance(value, list) and all(is_text(item) for item in value)


def parse_config(text: str) -> tuple[Config | None, list[str]]:
    """The values of the `model.toml` text `text` and no line; or `None` and the failure lines of 1 of the
    module docstring that follow the `is not UTF-8` line."""
    try:
        table = tomllib.loads(text)
    except tomllib.TOMLDecodeError as exc:
        return None, [f"{CONFIG}: not valid TOML: {exc}"]
    failures: list[str] = []
    unknown = [name for name in table if name not in KEYS]
    for name, keys in KEYS.items():
        inner = table.get(name, {})
        if not isinstance(inner, dict):
            failures.append(f"{CONFIG}: `{name}` is not a table")
            continue
        unknown.extend(f"{name}.{key}" for key in inner if key not in keys)
        for key, form in keys.items():
            if key not in inner:
                failures.append(f"{CONFIG}: no key `{name}.{key}`")
            elif not has_form(inner[key], form):
                failures.append(f"{CONFIG}: `{name}.{key}` is not {form}")
    failures.extend(f"{CONFIG}: unknown key `{name}`" for name in sorted(unknown))
    if failures:
        return None, failures
    charon = table["charon"]
    return Config(table["aeneas"]["commit"], charon["commit"], charon["preset"], charon["opaque"], charon["start_from"]), []


def read_config(root: Path) -> tuple[Config | None, list[str]]:
    """The values of `root/model.toml` and no line; or `None` and the failure lines of `model.toml` of 1 of
    the module docstring."""
    data, failure = model_files.read_plain(root, CONFIG)
    if data is None:
        return None, [failure]
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return None, [f"{CONFIG}: is not UTF-8"]
    return parse_config(text)


def run_command(
    label: str, arguments: list[str], cwd: Path | None = None, env: Mapping[str, str] | None = None
) -> tuple[str, str | None]:
    """The stdout of the command `arguments`, decoded as UTF-8 with undecodable bytes replaced, and `None`;
    or the empty string and the failure line `<label> failed: <reason>` of the module docstring. The
    command runs in the folder `cwd` with the environment `env`, or in the folder and with the environment
    of this process for `None`, and with no stdin. The stderr of a command that exits with another code
    than 0 is written to `sys.stderr`, decoded as UTF-8 with undecodable bytes replaced. The command is the
    leader of a new session. When the command has ended, and when this function raises while the command
    runs, each process of the process group of the command gets SIGKILL, and the command is waited for."""
    try:
        process = subprocess.Popen(
            arguments,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=cwd,
            env=env,
            start_new_session=True,
        )
    except OSError as exc:
        return "", f"{label} failed: {exc.strerror or exc}"
    try:
        out, err = process.communicate()
    finally:
        with contextlib.suppress(OSError):
            os.killpg(process.pid, signal.SIGKILL)
        process.wait()
    if process.returncode != 0:
        stderr = err.decode("utf-8", errors="replace")
        sys.stderr.write(stderr)
        said = [line for line in stderr.split("\n") if line.strip()]
        return "", f"{label} failed: exit code {process.returncode}" + (f": {said[0]}" if said else "")
    return out.decode("utf-8", errors="replace"), None


def names_commit(output: str, commit: str) -> bool:
    """Whether `output` names the commit `commit`: it holds a run of 7 to 40 characters of `0-9a-f`, with no
    character of `0-9A-Za-z` before it and no character of `0-9A-Za-z`, no `-` and no `+` after it, and
    `commit` starts with that run."""
    return any(commit.startswith(run) for run in RUN_RE.findall(output))


def pin_failure(label: str, arguments: list[str], commit: str) -> str | None:
    """The failure line of the pin `commit` for the command `arguments` with the label `label`, or `None`:
    the line of `run_command`, or the `does not name the pinned commit` line of the module docstring when
    the stdout of the command does not name `commit` (`names_commit`)."""
    output, failure = run_command(label, arguments)
    if failure is not None:
        return failure
    if names_commit(output, commit):
        return None
    said = [line for line in output.split("\n") if line.strip()]
    return f"{label}: prints `{said[0] if said else ''}`, which does not name the pinned commit {commit}"


def terminate(signum: int, frame: object) -> None:
    """The handler of each signal of `SIGNALS` during `survey`: raises `SystemExit` with status 128 +
    `signum`."""
    raise SystemExit(128 + signum)


def copy_folder(source: str, target: str, left_out: tuple[str, ...]) -> str | None:
    """Makes the folder `target` a copy of the folder `source` without its entries named in `left_out` and
    without each entry named `.lake` of `source` and of a folder below it, and returns `None`; or returns
    the line `<path>: not copied: <strerror>` of the first entry that cannot be copied, entries in name
    order, or of `source` when it cannot be listed. A folder is copied with its entries, a regular file with
    its bytes and permission bits, and a symlink as a symlink with the same target. An entry of another kind
    is left out."""
    try:
        os.mkdir(target)
        names = sorted(os.listdir(source))
    except OSError as exc:
        return f"{source}: not copied: {exc.strerror or exc}"
    for name in names:
        if name == LAKE or name in left_out:
            continue
        old, new = os.path.join(source, name), os.path.join(target, name)
        try:
            mode = os.lstat(old).st_mode
            if stat.S_ISLNK(mode):
                os.symlink(os.readlink(old), new)
            elif stat.S_ISREG(mode):
                shutil.copyfile(old, new, follow_symlinks=False)
                os.chmod(new, stat.S_IMODE(mode))
        except OSError as exc:
            return f"{old}: not copied: {exc.strerror or exc}"
        if stat.S_ISDIR(mode):
            failure = copy_folder(old, new, ())
            if failure is not None:
                return failure
    return None


def charon_arguments(charon: str, config: Config, llbc: Path) -> list[str]:
    """The argument list of the command `<CHARON> cargo` of the module docstring for the binary `charon`, the
    values `config` and the file `llbc`."""
    return [
        charon,
        "cargo",
        f"--preset={config.preset}",
        *(f"--opaque={item}" for item in config.opaque),
        *(f"--start-from={item}" for item in config.start_from),
        "--dest-file",
        str(llbc),
    ]


def aeneas_arguments(aeneas: str, lib: str, out: Path, llbc: Path) -> list[str]:
    """The argument list of the command `<AENEAS> -backend lean` of the module docstring for the binary
    `aeneas`, the library name `lib`, the folder `out` and the file `llbc`."""
    subdir = f"{lib}Gen"
    return [aeneas, "-backend", "lean", "-split-files", "-no-progress-bar", "-dest", str(out), "-subdir", subdir, str(llbc)]


def entry_failures(root: Path, lib: str, out: Path, label: str) -> tuple[list[str], int]:
    """The failure lines of the templates of 6 of the module docstring, for the root `root`, the library name
    `lib`, the output folder `out` and the label `label` of an output path, which is
    `<AENEAS> output <L>Gen`; and the number of entry names of the templates that have no line of their
    own."""
    failures: list[str] = []
    count = 0
    for template, path in model_files.external_paths(lib).items():
        shown = f"{label}/{template}"
        data, failure = model_files.read_plain(out, f"{lib}Gen/{template}", shown)
        if data is None:
            if failure != f"{shown}: missing":
                failures.append(failure)
            elif lakefile_names.examined(root.joinpath(*path.split("/")), follow=False) != (None, None):
                failures.append(f"{shown}: missing, and the root holds {path}")
            continue
        try:
            entries = list(dict.fromkeys(model_files.entry_names(data.decode("utf-8"))))
        except UnicodeDecodeError:
            failures.append(f"{shown}: is not UTF-8")
            continue
        if not entries:
            failures.append(f"{shown}: no `axiom` command")
            continue
        count += len(entries)
        data, failure = model_files.read_plain(root, path)
        if data is None:
            failures.append(failure)
            continue
        try:
            declared = set(model_files.declared_names(data.decode("utf-8")))
        except UnicodeDecodeError:
            failures.append(f"{path}: is not UTF-8")
            continue
        failures.extend(
            f"{path}: no declaration of `{name}`, an entry of {template}" for name in entries if name not in declared
        )
    return failures, count


def other_entries(out: Path, lib: str, label: str) -> list[str]:
    """Per entry of the folder `out/<lib>Gen` whose name is not that of a generated file or of a template,
    sorted by name, the line `<label>/<name>: is none of …` of 6 of the module docstring; or the one line
    `<label>: not readable: <strerror>` for a folder that cannot be listed. A folder that is missing gives
    no line. `label` is `<AENEAS> output <L>Gen`."""
    known = (*model_files.GENERATED, *model_files.EXTERNAL)
    try:
        names = sorted(os.listdir(out / f"{lib}Gen"))
    except FileNotFoundError:
        return []
    except OSError as exc:
        return [f"{label}: not readable: {exc.strerror or exc}"]
    return [f"{label}/{name}: is none of {', '.join(known[:-1])} and {known[-1]}" for name in names if name not in known]


def generate(root: Path, lib: str, config: Config, charon: str, aeneas: str, tmp: Path) -> tuple[Output | None, list[str]]:
    """The output of steps 3 to 6 of the module docstring for the root `root`, the library name `lib`, the
    values `config`, the two binaries and the temporary folder `tmp`, and no line; or `None` and the failure
    lines of the first of those steps that has one."""
    crate, llbc, out = tmp / "crate", tmp / "model.llbc", tmp / "out"
    failure = copy_folder(str(root.parent), str(crate), (*SKIPPED, root.name))
    if failure is not None:
        return None, [failure]
    environment = {
        **os.environ,
        "RUSTC_WRAPPER": "",
        "CARGO_TARGET_DIR": str(tmp / "target"),
        "CHARON_CACHE_DIR": str(tmp / "charon-cache"),
    }
    _, failure = run_command(f"{charon} cargo", charon_arguments(charon, config, llbc), crate, environment)
    if failure is not None:
        return None, [failure]
    _, failure = run_command(f"{aeneas} -backend lean", aeneas_arguments(aeneas, lib, out, llbc), tmp)
    if failure is not None:
        return None, [failure]
    label = f"{aeneas} output {lib}Gen"
    failures: list[str] = []
    generated: dict[str, bytes] = {}
    for name, path in zip(model_files.GENERATED, model_files.generated_paths(lib)):
        data, failure = model_files.read_plain(out, f"{lib}Gen/{name}", f"{label}/{name}")
        if data is None:
            failures.append(failure)
        else:
            generated[path] = data
    more, count = entry_failures(root, lib, out, label)
    failures.extend(more)
    failures.extend(other_entries(out, lib, label))
    hashes, more = model_files.manifest_hashes(crate, generated)
    failures.extend(more)
    if failures:
        return None, failures
    manifest = model_files.manifest_text(hashes).encode("utf-8")
    return Output({**generated, model_files.MANIFEST: manifest}, count), []


def prefixes(path: str) -> list[str]:
    """The folder prefixes of the path `path`, from the shortest: each run of one or more of its leading
    segments, joined by `/`, the path itself left out."""
    parts = path.split("/")
    return ["/".join(parts[:end]) for end in range(1, len(parts))]


def prefix_failures(root: Path, paths: list[str]) -> tuple[list[str], set[str]]:
    """The failure lines of the folder prefixes (`prefixes`) of the paths `paths` in the root `root`, and the
    set of the prefixes that have a line. Per prefix, each one time, sorted by code point, the first that
    applies: `root/<prefix>` is a symlink; it is no folder; `os.lstat` gives an `OSError` other than that of
    a missing path. A prefix that is missing gives no line, and a prefix below a prefix that has a line or
    is missing gives no line and no call of `os.lstat`. No file is opened."""
    lines: list[str] = []
    barred: set[str] = set()
    closed: set[str] = set()
    for prefix in sorted({prefix for path in paths for prefix in prefixes(path)}):
        if prefix.rpartition("/")[0] in closed:
            closed.add(prefix)
            continue
        try:
            mode = os.lstat(root.joinpath(*prefix.split("/"))).st_mode
        except FileNotFoundError:
            closed.add(prefix)
            continue
        except OSError as exc:
            lines.append(f"{prefix}: not readable: {exc.strerror or exc}")
        else:
            if stat.S_ISLNK(mode):
                lines.append(f"{prefix}: is a symlink")
            elif not stat.S_ISDIR(mode):
                lines.append(f"{prefix}: is not a folder")
            else:
                continue
        barred.add(prefix)
        closed.add(prefix)
    return lines, barred


def plan(root: Path, files: Mapping[str, bytes]) -> tuple[list[tuple[str, str]], list[str]]:
    """The plan and the failure lines of 7 of the module docstring for the root `root` and the map `files`
    from each target path to its bytes: the lines of `prefix_failures`, and then the line of each path
    below no prefix with such a line. The plan holds, in the order of `files`, the pair of a path and
    `missing` for a path that `root` lacks, and the pair of a path and `differs` for a path whose file in
    `root` has other bytes; it holds no path below a prefix with a line."""
    steps: list[tuple[str, str]] = []
    failures, barred = prefix_failures(root, list(files))
    for path, data in files.items():
        if barred.intersection(prefixes(path)):
            continue
        target = root.joinpath(*path.split("/"))
        mode, error = lakefile_names.examined(target, follow=False)
        if error is None and mode is None:
            steps.append((path, "missing"))
            continue
        tracked, failure = model_files.read_plain(root, path)
        if tracked is None:
            failures.append(failure)
        elif tracked != data:
            steps.append((path, "differs"))
    return steps, failures


def survey(root: Path, charon: str, aeneas: str) -> tuple[Output | None, list[tuple[str, str]], list[str]]:
    """The output of a run for the root `root` and the two binaries, its plan, and the failure lines of the
    module docstring. With a failure line, the output is `None` and the plan is empty. The temporary folder
    of the run is removed before this function returns or raises. From before the folder is made until it
    is removed, each signal of `SIGNALS` raises `SystemExit` with the status 128 + its number (`terminate`),
    which kills the command that runs and each process of its process group (`run_command`). One that
    arrives while the folder is removed
    raises it after the removal. Then the handler that each signal had before the call is set again."""
    names, failure = lakefile_names.library_names(root)
    config, failures = read_config(root)
    if names is None:
        failures.insert(0, failure)
    if failures or names is None or config is None:
        return None, [], failures
    for label, arguments, commit in (
        (f"{aeneas} -version", [aeneas, "-version"], config.aeneas),
        (f"{charon} version", [charon, "version"], config.charon),
    ):
        failure = pin_failure(label, arguments, commit)
        if failure is not None:
            failures.append(failure)
    if failures:
        return None, [], failures
    tmp: str | None = None
    late: list[int] = []
    previous = {signum: signal.signal(signum, terminate) for signum in SIGNALS}
    try:
        try:
            tmp = tempfile.mkdtemp(prefix=f"{NAME}-")
        except OSError as exc:
            return None, [], [f"temporary folder: not made: {exc.strerror or exc}"]
        output, failures = generate(root, names.lib, config, charon, aeneas, Path(tmp))
    finally:
        for signum in SIGNALS:
            signal.signal(signum, lambda number, frame: late.append(number))
        if tmp is not None:
            shutil.rmtree(tmp, ignore_errors=True)
        for signum, handler in previous.items():
            signal.signal(signum, handler)
        if late:
            raise SystemExit(128 + late[0])
    if output is None:
        return None, [], failures
    steps, failures = plan(root, output.files)
    return (None, [], failures) if failures else (output, steps, [])


def write_file(target: Path, data: bytes, mode: int) -> None:
    """Gives the file at `target` the bytes `data` and the permission bits `mode`: it makes the folder of
    `target` when that is missing, writes a temporary file whose name starts with `PREFIX` in that folder,
    and moves it to `target` with `os.replace`. When a step raises, the temporary file is removed and the
    exception is raised again."""
    os.makedirs(target.parent, exist_ok=True)
    handle, name = tempfile.mkstemp(prefix=PREFIX, dir=target.parent)
    try:
        with os.fdopen(handle, "wb") as stream:
            stream.write(data)
            os.fchmod(stream.fileno(), mode)
        os.replace(name, target)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(name)
        raise


def carry_out(root: Path, output: Output, steps: list[tuple[str, str]], counts: str) -> int:
    """Carries out the plan `steps` in the root `root` with the bytes of `output`, in order, and returns the
    exit code. Per step it writes the path with `write_file` and prints the path and `added` or `updated`.
    After the last step it prints the ok line with the number of steps per word and the text `counts`, and
    returns 0. On the first `OSError` it prints the `not written` line of that path and the line of one
    failure, does no later step and returns 1."""
    done = {"missing": 0, "differs": 0}
    for path, state in steps:
        try:
            write_file(root.joinpath(*path.split("/")), output.files[path], MODE)
        except OSError as exc:
            print(f"{path}: not written: {exc.strerror or exc}")
            print(f"{NAME}: failed (1 failure(s))")
            return 1
        print(f"{path}: {'added' if state == 'missing' else 'updated'}")
        done[state] += 1
    print(f"{NAME}: ok ({done['missing']} added, {done['differs']} updated, {counts})")
    return 0


def command(*args: str | Path) -> int:
    """Prints the lines of the module docstring for the arguments `args`, which are an optional `--check`,
    CHARON, AENEAS and the model root, and returns the exit code."""
    *given, charon, aeneas, root = args
    root = Path(root)
    charon, aeneas = (os.path.abspath(binary) if "/" in str(binary) else str(binary) for binary in (charon, aeneas))
    output, steps, failures = survey(root, charon, aeneas)
    for line in failures:
        print(line)
    if failures or output is None:
        print(f"{NAME}: failed ({len(failures)} failure(s))")
        return 1
    lines = output.files[model_files.MANIFEST].count(b"\n")
    counts = f"{lines} manifest line(s), {output.entries} entry name(s)"
    if not given:
        return carry_out(root, output, steps, counts)
    for path, state in steps:
        print(f"{path}: {state}")
    if steps:
        print(f"{NAME}: {len(steps)} path(s) to write")
        return 1
    print(f"{NAME}: ok ({counts})")
    return 0


def main(argv: list[str]) -> int:
    """The exit code for the argument list `argv`, the script name first. A first argument that starts with
    `-` is a flag. A flag other than `--check`, and a CHARON or an AENEAS that is empty or starts with `-`,
    print `USAGE` on stderr and give 2. Each other argument list goes to `lakefile_names.run_script` with
    the flag, CHARON and AENEAS as the fixed arguments."""
    flag = argv[1] if len(argv) > 1 and argv[1].startswith("-") else None
    fixed = 2 if flag is None else 3
    binaries = argv[fixed - 1 : fixed + 1]
    if (flag is not None and flag != CHECK) or any(not binary or binary.startswith("-") for binary in binaries):
        print(USAGE, file=sys.stderr)
        return 2
    return lakefile_names.run_script(argv, __file__, USAGE, fixed, command, resolve=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
