"""Read the library names `<L>`, `<L>Lint` and `<T>` of a Lake configuration file.

A library line is a line that, with its comments replaced by spaces, holds
optional white space, zero or more attributes `@[…]`, `lean_lib`, white space,
and a name written `«<name>»`, `"<name>"` with no `"` and no escape in
`<name>`, or as a run of characters with no white space. A `"` with no later
`"` on the line starts a run of characters. A comment is a `--` line comment
or a `/- … -/` block comment, which nests; a `"…"` string literal with `\\`
as its escape character holds no comment. A char literal and a raw string
literal are read as code, so a `"` in one of them starts a string literal.

`<T>`, the test library name, is the name of the one library line whose name
ends in `Test`, and it is a letter followed by letters, digits or `_`. `<L>`
is `<T>` without `Test` and is not empty. One library line has the name `<L>`
and one has the name `<L>Lint`.

`library_names(root)` gives the three names of `root/lean/lakefile.lean`. It
gives one failure line that names the lakefile when the file cannot be read or
does not fit, and one failure line that names `root/lean`, with no file read,
when `root/lean` is a symlink to a folder, and when `root/lean` or the target
of that symlink cannot be examined: `<root>/lean: not readable: <reason>`.

`examined(path)` gives the mode of a path from one call of `os.stat` or of
`os.lstat`. A path is not there when the call raises `FileNotFoundError`,
`NotADirectoryError` or `ValueError`, and it cannot be examined when the call
raises an `OSError` of another class. `file_there`, `folder_there`,
`path_there` and `link_there` give whether a path is a file, is a folder,
exists or is a symlink, and the class of the `OSError` of a path that cannot
be examined.

`run_script` runs the command line of a script that takes an optional
REPO_ROOT as its last argument.
"""

from __future__ import annotations

import os
import re
import stat
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

SUFFIX = "Test"
LINT = "Lint"
LIB_RE = re.compile(r'\s*(?:@\[[^\]]*\]\s*)*lean_lib\s+(?:«(?P<quoted>[^»]*)»|"(?P<string>[^"]*)"|(?P<bare>\S+))')
NAME_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
SYMLINKED = "is a symlink to a folder, which the walk of lean/ does not follow"


@dataclass(frozen=True)
class Names:
    """The library name `lib`, the linter library name `lint` and the test library name `test` of a lakefile."""

    lib: str
    lint: str
    test: str


def examined(path: str | os.PathLike[str], follow: bool = True) -> tuple[int | None, OSError | None]:
    """The mode of `path` and `None`; or `None` and `None` for a path that is not there; or `None` and the
    error for a path that cannot be examined. The mode is `st_mode` of one call of `os.stat(path)`, or of
    `os.lstat(path)` when `follow` does not hold. A path is not there when that call raises
    `FileNotFoundError`, `NotADirectoryError` or `ValueError`. The error is each other `OSError` that the call
    raises, that of a symlink in a loop included."""
    try:
        return (os.stat(path) if follow else os.lstat(path)).st_mode, None
    except (FileNotFoundError, NotADirectoryError, ValueError):
        return None, None
    except OSError as error:
        return None, error


def answered(
    path: str | os.PathLike[str], kind: Callable[[int], bool], follow: bool = True
) -> tuple[bool, str | None]:
    """Whether `kind` holds for the mode of `path` (`examined` with `follow`), and `None`; or `False` and the
    class name of the error for a path that cannot be examined. A path that is not there gives `False` and
    `None`."""
    mode, error = examined(path, follow)
    if error is not None:
        return False, type(error).__name__
    return mode is not None and kind(mode), None


def file_there(path: str | os.PathLike[str]) -> tuple[bool, str | None]:
    """Whether `path`, its symbolic links followed, is a regular file, as `answered` gives it."""
    return answered(path, stat.S_ISREG)


def folder_there(path: str | os.PathLike[str]) -> tuple[bool, str | None]:
    """Whether `path`, its symbolic links followed, is a folder, as `answered` gives it."""
    return answered(path, stat.S_ISDIR)


def path_there(path: str | os.PathLike[str]) -> tuple[bool, str | None]:
    """Whether `path`, its symbolic links followed, exists, as `answered` gives it."""
    return answered(path, lambda mode: True)


def link_there(path: str | os.PathLike[str]) -> tuple[bool, str | None]:
    """Whether `path` itself is a symbolic link, as `answered` gives it without `follow`."""
    return answered(path, stat.S_ISLNK, follow=False)


def read(path: str) -> tuple[str | None, str | None]:
    """The text of the file at `path`, decoded as UTF-8 with undecodable bytes replaced, and `None`; or `None`
    and the failure line when the file is missing or not readable."""
    try:
        with open(path, "rb") as handle:
            return handle.read().decode("utf-8", errors="replace"), None
    except FileNotFoundError:
        return None, f"{path}: missing"
    except OSError as exc:
        return None, f"{path}: not readable: {exc.strerror or exc}"


def strip_comments(src: str) -> str:
    """`src` with each character of a `--` line comment and of a `/- … -/` block comment replaced by a space,
    newlines kept. Block comments nest. A `"…"` string literal, with `\\` as its escape character, is kept
    and holds no comment. A `"` outside a comment and a string literal starts a string literal, also inside
    a char literal or a raw string literal. A block comment with no end runs to the end of `src`."""
    out: list[str] = []
    i, depth, in_string = 0, 0, False
    while i < len(src):
        two = src[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
            elif two == "-/":
                depth -= 1
            if two in ("/-", "-/"):
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        elif in_string:
            if src[i] == "\\":
                out.append(two)
                i += 2
            else:
                in_string = src[i] != '"'
                out.append(src[i])
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            end = src.find("\n", i)
            end = len(src) if end == -1 else end
            out.append(" " * (end - i))
            i = end
        else:
            in_string = src[i] == '"'
            out.append(src[i])
            i += 1
    return "".join(out)


def library_lines(text: str) -> list[tuple[int, str]]:
    """The (line number, name) pairs of the library lines of the lakefile text `text`, in order. A library line
    is a line of `strip_comments(text)` that holds optional white space, zero or more attributes `@[…]`,
    `lean_lib`, white space, and a name: the text between `«` and `»`, or else the text between `"` and the
    next `"` of the line, or else the text up to the next white space. Line numbers start at 1."""
    found: list[tuple[int, str]] = []
    for lineno, line in enumerate(strip_comments(text).split("\n"), start=1):
        match = LIB_RE.match(line)
        if match:
            found.append((lineno, next(name for name in match.group("quoted", "string", "bare") if name is not None)))
    return found


def pick_test_library(lakefile: str, lines: list[tuple[int, str]]) -> tuple[str | None, str | None]:
    """The test library name among the library lines `lines` and `None`; or `None` and the failure line, which
    starts with `lakefile`. The test library name is the name of the one pair of `lines` whose name ends in
    `Test`. It is a failure when the number of such pairs is not 1, and when the name is not a letter followed
    by letters, digits or `_`."""
    found = [(lineno, name) for lineno, name in lines if name.endswith(SUFFIX)]
    if len(found) != 1:
        return (
            None,
            f"{lakefile}: {len(found)} lean_lib line(s) with a name that ends in `{SUFFIX}`, expected exactly 1",
        )
    lineno, name = found[0]
    if not NAME_RE.fullmatch(name):
        return None, f"{lakefile}:{lineno}: library name `{name}` is not a letter followed by letters, digits or `_`"
    return name, None


def library_names(root: Path) -> tuple[Names | None, str | None]:
    """The names of the Lake configuration file `root/lean/lakefile.lean` and `None`; or `None` and the first
    failure line. `test` is the test library name `<T>`, `lib` is `<T>` without `Test`, and `lint` is `lib`
    followed by `Lint`. The failures, in order: `root/lean` is a symlink to a folder, a line that starts with
    the path `root/lean` and ends with `SYMLINKED`, and then the file is not opened; `root/lean`, or the
    target of `root/lean` when it is a symlink, cannot be examined (`examined`), the line
    `<root/lean>: not readable: <reason>` with the `strerror` of the error, and then the file is not opened;
    the failure of `read` on
    the file; the failure of `pick_test_library` on its library lines (`library_lines`); `lib` is empty; the
    number of library lines with the name `lib` is not 1; the number of library lines with the name `lint` is
    not 1. Each failure after the first two starts with the path of the file. The file is opened at most one
    time."""
    lean = root / "lean"
    mode, error = examined(lean, follow=False)
    if mode is not None and stat.S_ISLNK(mode):
        mode, error = examined(lean)
        if mode is not None and stat.S_ISDIR(mode):
            return None, f"{lean}: {SYMLINKED}"
    if error is not None:
        return None, f"{lean}: not readable: {error.strerror or error}"
    lakefile = str(lean / "lakefile.lean")
    text, failure = read(lakefile)
    if text is None:
        return None, failure
    lines = library_lines(text)
    test, failure = pick_test_library(lakefile, lines)
    if test is None:
        return None, failure
    lib = test.removesuffix(SUFFIX)
    if not lib:
        return None, f"{lakefile}: the test library name `{test}` leaves no library name without `{SUFFIX}`"
    names = [name for _, name in lines]
    for name in (lib, lib + LINT):
        if names.count(name) != 1:
            return None, f"{lakefile}: {names.count(name)} lean_lib line(s) with the name `{name}`, expected exactly 1"
    return Names(lib, lib + LINT, test), None


def run_script(
    argv: list[str], script: str, usage: str, fixed: int, report: Callable[..., int], resolve: bool = False
) -> int:
    """The exit code of a script whose command line is `fixed` arguments and then an optional REPO_ROOT. `argv`
    is the argument list with the script name first, and `script` is the path of the script file. When the
    number of arguments after the script name is neither `fixed` nor `fixed + 1`, it prints `usage` on stderr
    and returns 2. Otherwise it returns `report(<the fixed arguments>, root)`. `root` is the REPO_ROOT argument
    as a `Path`, and with `resolve` the path that `os.path.realpath` gives for it. With no REPO_ROOT argument,
    `root` is the parent of the folder of the absolute path of `script`, `.` and `..` segments removed,
    symbolic links not resolved. While `report` runs, the error handler of `sys.stdout` is `backslashreplace`
    when that stream has a `reconfigure` method. After `report`, the stream is flushed and gets the error
    handler that it had, also when `report` or the flush raises."""
    if len(argv) not in (fixed + 1, fixed + 2):
        print(usage, file=sys.stderr)
        return 2
    if len(argv) == fixed + 1:
        root = Path(os.path.abspath(script)).parent.parent
    else:
        root = Path(os.path.realpath(argv[-1])) if resolve else Path(argv[-1])
    args = argv[1 : fixed + 1]
    stdout = sys.stdout
    reconfigure = getattr(stdout, "reconfigure", None)
    if reconfigure is None:
        return report(*args, root)
    errors = stdout.errors
    reconfigure(errors="backslashreplace")
    try:
        return report(*args, root)
    finally:
        try:
            stdout.flush()
        finally:
            reconfigure(errors=errors)
