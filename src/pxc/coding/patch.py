"""The V4A patch format of OpenAI's `apply_patch` tool (as in Codex), parsed and applied to files held in memory.

    *** Begin Patch
    *** Add File: new.py              every following line starts with "+"
    +def f():
    +    return 1
    *** Update File: old.py
    *** Move to: renamed.py           optional, right after the Update header
    @@ def decide(obs, tools):        a hunk; the text after "@@" (optional) names an enclosing line to find first
         context line                 " " context, "-" removed, "+" added; no line numbers: hunks are found by content
    -    old line
    +    new line
    *** End of File                   optional: the hunk ends at the end of the file
    *** Delete File: gone.py
    *** End Patch

Like Codex's applier, lines are matched exactly first, then ignoring trailing whitespace, then ignoring surrounding
whitespace, then with typographic punctuation normalised. Unlike it, a hunk whose lines occur more than once after
the previous hunk is refused (ambiguous) instead of applied at the first match, and a patch is applied all or nothing.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import Literal

BEGIN, END = "*** Begin Patch", "*** End Patch"
ADD, DELETE, UPDATE, MOVE, EOF = "*** Add File: ", "*** Delete File: ", "*** Update File: ", "*** Move to: ", "*** End of File"


class PatchError(ValueError):
    """The patch is malformed or does not fit the files; nothing was changed."""


@dataclass
class Hunk:
    scopes: list[str] = field(default_factory=list)  # "@@ <text>" lines: found in order before the hunk's lines
    old: list[str] = field(default_factory=list)  # context and removed lines, in file order
    new: list[str] = field(default_factory=list)  # context and added lines
    end_of_file: bool = False

    @property
    def has_lines(self) -> bool:
        return bool(self.old or self.new)


type OpKind = Literal["add", "delete", "update"]


@dataclass
class FileOp:
    kind: OpKind
    path: str
    lines: list[str] = field(default_factory=list)  # an added file's contents
    move_to: str | None = None
    hunks: list[Hunk] = field(default_factory=list)


def parse_patch(text: str) -> list[FileOp]:
    lines = _unwrap(text).splitlines()
    if not lines or lines[0].strip() != BEGIN:
        raise PatchError(f"a patch must start with '{BEGIN}'")
    if lines[-1].strip() != END:
        raise PatchError(f"a patch must end with '{END}'")
    ops: list[FileOp] = []
    i, body = 0, lines[1:-1]
    while i < len(body):
        line = body[i]
        if line.startswith(ADD):
            op = FileOp("add", _path(line[len(ADD):]))
            i += 1
            while i < len(body) and not body[i].startswith("*** "):
                if not body[i].startswith("+"):
                    raise PatchError(f"line {i + 2}: every line of an added file must start with '+': {body[i]!r}")
                op.lines.append(body[i][1:])
                i += 1
        elif line.startswith(DELETE):
            op = FileOp("delete", _path(line[len(DELETE):]))
            i += 1
        elif line.startswith(UPDATE):
            op = FileOp("update", _path(line[len(UPDATE):]))
            i += 1
            if i < len(body) and body[i].startswith(MOVE):
                op.move_to = _path(body[i][len(MOVE):])
                i += 1
            i = _parse_hunks(body, i, op)
        elif not line.strip():
            i += 1
            continue
        else:
            raise PatchError(f"line {i + 2}: expected '{ADD}', '{DELETE}' or '{UPDATE}<path>', got {line!r}")
        ops.append(op)
    if not ops:
        raise PatchError("the patch changes no file")
    return ops


def _parse_hunks(body: list[str], i: int, op: FileOp) -> int:
    hunk: Hunk | None = None
    while i < len(body) and not (body[i].startswith("*** ") and body[i].strip() != EOF):
        line = body[i]
        if line.startswith("@@"):
            if hunk is None or hunk.has_lines or hunk.end_of_file:
                hunk = Hunk()
                op.hunks.append(hunk)
            scope = line[2:].strip()
            if scope:
                hunk.scopes.append(scope)  # several "@@" lines in a row narrow down step by step
        elif line.strip() == EOF:
            if hunk is None or not hunk.has_lines:
                raise PatchError(f"line {i + 2}: '{EOF}' must close a hunk")
            hunk.end_of_file = True
        else:
            if hunk is None:
                if op.hunks:
                    raise PatchError(f"line {i + 2}: a hunk must start with '@@'")
                hunk = Hunk()  # the first hunk may omit its "@@" line (as Codex allows)
                op.hunks.append(hunk)
            elif hunk.end_of_file:
                raise PatchError(f"line {i + 2}: nothing may follow '{EOF}' in a hunk")
            mark, rest = (line[0], line[1:]) if line else (" ", "")
            if mark == " ":
                hunk.old.append(rest)
                hunk.new.append(rest)
            elif mark == "-":
                hunk.old.append(rest)
            elif mark == "+":
                hunk.new.append(rest)
            else:
                raise PatchError(f"line {i + 2}: in an update, every line must start with ' ' (context), '-' (remove) "
                                 f"or '+' (add): {line!r}")
        i += 1
    if not op.hunks and op.move_to is None:
        raise PatchError(f"'{UPDATE}{op.path}' has no hunks")
    for n, h in enumerate(op.hunks, 1):
        if not h.has_lines:
            raise PatchError(f"{op.path}: hunk {n} has no lines")
    return i


def _unwrap(text: str) -> str:
    """Accept a patch wrapped in a shell heredoc (<<'EOF' ... EOF), as models sometimes send it."""
    text = (text or "").strip()
    lines = text.splitlines()
    if len(lines) >= 2 and lines[0].strip() in ("<<EOF", "<<'EOF'", '<<"EOF"') and lines[-1].strip().endswith("EOF"):
        return "\n".join(lines[1:-1]).strip()
    return text


def _path(raw: str) -> str:
    path = raw.strip()
    if not path:
        raise PatchError("a file operation needs a path")
    if path.startswith("/"):
        raise PatchError(f"paths must be relative, not absolute: {path!r}")
    return path


# ----------------------------------------------------------------------------------------------------------------------
# Applying
# ----------------------------------------------------------------------------------------------------------------------

_PUNCTUATION = str.maketrans({"‐": "-", "‑": "-", "‒": "-", "–": "-", "—": "-", "−": "-",
                              "‘": "'", "’": "'", "“": '"', "”": '"', " ": " ", " ": " "})
LEVELS: list[Callable[[str], str]] = [lambda s: s, str.rstrip, str.strip, lambda s: s.strip().translate(_PUNCTUATION)]


def apply_patch(text: str, files: Mapping[str, str]) -> tuple[dict[str, str], list[str]]:
    """The files after the patch, and what changed ("A path", "M path", "M old -> new", "D path"). Raises PatchError
    (and changes nothing) if the patch is malformed or any hunk does not fit."""
    out = dict(files)
    changed: list[str] = []
    for op in parse_patch(text):
        if op.kind == "add":
            out[op.path] = "\n".join(op.lines) + "\n" if op.lines else ""
            changed.append(f"A {op.path}")
            continue
        if op.path not in out:
            raise PatchError(f"{op.path}: no such file (it can be added with '{ADD}{op.path}')")
        if op.kind == "delete":
            del out[op.path]
            changed.append(f"D {op.path}")
            continue
        content = apply_hunks(out[op.path], op.hunks, op.path)
        if op.move_to and op.move_to != op.path:
            del out[op.path]
            out[op.move_to] = content
            changed.append(f"M {op.path} -> {op.move_to}")
        else:
            out[op.path] = content
            changed.append(f"M {op.path}")
    return out, changed


def apply_hunks(content: str, hunks: list[Hunk], path: str) -> str:
    lines = content.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    cursor = 0
    edits: list[tuple[int, int, list[str]]] = []  # (start, how many lines removed, lines put there)
    for n, h in enumerate(hunks, 1):
        for scope in h.scopes:
            at = _find_scope(lines, scope, cursor)
            if at is None:
                raise PatchError(f"{path}: hunk {n}: no line matching '@@ {scope}' (after line {cursor})")
            cursor = at + 1
        if not h.old:  # only additions: right after the scope line, or at the end of the file
            edits.append((cursor if h.scopes else len(lines), 0, h.new))
            continue
        old, new = h.old, h.new
        at = _find(lines, old, cursor, h.end_of_file, path, n)
        if at is None and old[-1] == "":  # a trailing blank context line the file does not have (as Codex retries)
            old, new = old[:-1], new[:-1] if new and new[-1] == "" else new
            at = _find(lines, old, cursor, h.end_of_file, path, n) if old else None
        if at is None:
            raise PatchError(f"{path}: hunk {n}: these lines are not in the file" + (f" (after line {cursor})" if cursor else "")
                             + ":\n" + "\n".join(old[:12]) + ("\n..." if len(old) > 12 else ""))
        edits.append((at, len(old), new))
        cursor = at + len(old)
    for start, removed, new in sorted(edits, key=lambda e: e[0], reverse=True):
        lines[start:start + removed] = new
    return "\n".join(lines) + "\n" if lines else ""


def _find(lines: list[str], old: list[str], cursor: int, end_of_file: bool, path: str, n: int) -> int | None:
    """Where `old` occurs, at or after `cursor`, at the first level of leniency where it occurs at all. At the end
    of the file for an End of File hunk; otherwise it must occur once."""
    last = len(lines) - len(old)
    for norm in LEVELS:
        want = [norm(s) for s in old]
        hits = [i for i in range(cursor, last + 1) if [norm(s) for s in lines[i:i + len(old)]] == want]
        if not hits:
            continue
        if end_of_file:
            if last in hits:
                return last
            continue
        if len(hits) > 1:
            raise PatchError(f"{path}: hunk {n}: its lines occur {len(hits)} times (at lines "
                             f"{', '.join(str(h + 1) for h in hits[:6])}); add context lines or an '@@ <enclosing line>' "
                             "to say which")
        return hits[0]
    return None


def _find_scope(lines: list[str], scope: str, cursor: int) -> int | None:
    """The first line at or after `cursor` that is the scope line (leniently), or starts with it."""
    for norm in LEVELS:
        for i in range(cursor, len(lines)):
            if norm(lines[i]) == norm(scope):
                return i
    want = scope.strip()
    return next((i for i in range(cursor, len(lines)) if lines[i].strip().startswith(want)), None)
