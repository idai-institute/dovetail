"""The coder's terminal: the agent's workspace on disk, and the tools that read, search, check and edit it.

pxc: vendored from the thesis (lab/simlab/agency/coding/tools.py; see VENDORED.md). `ToolSpec`, `_schema`, the edit
tools (APPLY_PATCH with Codex's freeform grammar, EDIT, WRITE, text_editor_spec), `edit_tools`, `edit_help`,
`ToolError` and `_path` are copied unchanged. Rewritten for Lean (marked `pxc:`): this docstring, the constants, the
shared tools' descriptions (SHARED) and `Workspace`, which the thesis held in memory and which is now disk-backed:

- mine/      writable, .lean files only. It is the symlink the agents area makes to the party's own folder in the
             Dovetail tree, <dovetail>/Dovetail/Exchange/{Requests|Candidates}/<agent>/, so mine/X.lean is the module
             Dovetail.Exchange.<Area>.<agent>.X. Every write is resolved (symlinks included) and must stay inside it.
- dovetail/  read-only: the Dovetail library (docs and sources), for read_file and search, with size limits.
- context/   read-only: problem.md (the task), the Dovetail authoring guide, spec text, earlier diagnostics; held in
             memory, plus any files in the workspace's own context/ folder.

Reading, searching and checking are the same tools for every coding model; editing uses the tool the model was
trained on (registry.py): apply_patch (V4A), Claude Code's Edit/Write, or Anthropic's text editor. The appliers are
the thesis's pure functions over a dict of files (patch.py, edits.py): the files an edit names are read from disk, the
edit is applied in memory, and the files it changed are checked (all of them) and only then written.
"""

from __future__ import annotations

import os
import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from pxc.core.lean_api import Area, module_prefix

from .codex import snapshot_data as codex_snapshot
from .edits import EditError, numbered, str_replace, text_editor
from .patch import PatchError, apply_patch, parse_patch
from .registry import EditFormat

CONTEXT = "context/"
MINE, DOVETAIL = "mine/", "dovetail/"  # pxc: the writable folder and the read-only library
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")  # pxc: one component of a Lean module name (a file or folder)
READ_LINES = 250  # at most this many lines per read
SEARCH_HITS = 50
OUTPUT_CHARS = 12_000  # any tool output is cut here
VIEW_CHARS = 10_000  # the text editor's max_characters
READ_BYTES = 1_000_000  # pxc: larger files are neither read nor searched
LIST_ENTRIES = 200  # pxc: at most this many files per listing of a folder
TEXT_SUFFIXES = (".lean", ".md", ".txt", ".toml", ".json", ".py", ".typ", ".yml", ".yaml")  # pxc: read and searched
SKIP_DIRS = frozenset({".lake", ".git", "build", "__pycache__", ".pytest_cache", "node_modules"})  # pxc


@dataclass(frozen=True)
class ToolSpec:
    name: str
    description: str
    parameters: dict  # JSON schema of the arguments (function calling)
    native: dict | None = None  # a provider's own declaration, if it has one (Anthropic's schema-less text editor)
    freeform: dict | None = None  # a freeform (custom) tool's input grammar, for models trained on it (see registry)
    freeform_description: str = ""  # the description it is declared with when freeform

    def openai(self) -> dict:
        return {"type": "function", "function": {"name": self.name, "description": self.description,
                                                 "parameters": self.parameters}}

    def anthropic(self) -> dict:
        return self.native or {"name": self.name, "description": self.description, "input_schema": self.parameters}


def _schema(properties: dict, required: tuple[str, ...] = ()) -> dict:
    return {"type": "object", "properties": properties, "required": list(required), "additionalProperties": False}


# pxc: the shared tools, described for the Lean workspace (the thesis described an agent's Python rules)
SHARED = [
    ToolSpec("list_files", "List files with their number of lines: by default your files under mine/ (writable) and "
                           "context/ (read-only); give a folder to list it, e.g. dovetail/docs or dovetail/Dovetail.",
             _schema({"path": {"type": "string", "description": "a folder to list (default: mine/ and context/)"}})),
    ToolSpec("read_file", f"Read a file with line numbers (as `cat -n`). At most {READ_LINES} lines at a time: give a "
                          "range for long files (most of dovetail/).",
             _schema({"path": {"type": "string", "description": "e.g. mine/N0123456789abR1.lean, context/problem.md "
                                                                "or dovetail/docs/DSL_REFERENCE.md"},
                      "start_line": {"type": "integer", "description": "first line to show (1-based; default 1)"},
                      "end_line": {"type": "integer", "description": "last line to show (inclusive)"}}, ("path",))),
    ToolSpec("search", f"Search the workspace like `rg -n`: every line matching a Python regular expression, as "
                       f"path:line: text (at most {SEARCH_HITS}). Use it to find the definitions, lemmas and examples "
                       "you need instead of reading whole files.",
             _schema({"pattern": {"type": "string", "description": "a Python regular expression"},
                      "path": {"type": "string", "description": "only this file, or files under this folder "
                                                                "(e.g. dovetail/Dovetail or context/); default: "
                                                                "everywhere"},
                      "ignore_case": {"type": "boolean"}}, ("pattern",))),
    ToolSpec("run_check", "Check your files under mine/ as they will be checked: the rules (no sorry, admit, axiom or "
                          "native_decide), then Lean compiles every module you changed (then the self-check, when "
                          "there is one). Says ok, or the errors.",
             _schema({})),
]

# Codex's freeform apply_patch, exactly as Codex declares it for the models its metadata marks `freeform`: a custom
# tool whose raw text input must match Codex's Lark grammar, with Codex's one-line description. Both are scraped from
# the installed Codex into codex_models.json (codex.py).
APPLY_PATCH_LARK = codex_snapshot()["apply_patch_freeform"]["grammar"]
APPLY_PATCH_FREEFORM_DESCRIPTION = codex_snapshot()["apply_patch_freeform"]["description"]

# Codex's description of its JSON apply_patch tool (openai/codex, Apache-2.0), with paths made relative.
APPLY_PATCH = ToolSpec("apply_patch", """Use the `apply_patch` tool to edit files.
Your patch language is a stripped-down, file-oriented diff format designed to be easy to parse and safe to apply. You can think of it as a high-level envelope:

*** Begin Patch
[ one or more file sections ]
*** End Patch

Within that envelope, you get a sequence of file operations.
You MUST include a header to specify the action you are taking.
Each operation starts with one of three headers:

*** Add File: <path> - create a new file. Every following line is a + line (the initial contents).
*** Delete File: <path> - remove an existing file. Nothing follows.
*** Update File: <path> - patch an existing file in place (optionally with a rename).

May be immediately followed by *** Move to: <new path> if you want to rename the file.
Then one or more "hunks", each introduced by @@ (optionally followed by a hunk header).
Within a hunk each line starts with:

For instructions on [context_before] and [context_after]:
- By default, show 3 lines of code immediately above and 3 lines immediately below each change. If a change is within 3 lines of a previous change, do NOT duplicate the first change's [context_after] lines in the second change's [context_before] lines.
- If 3 lines of context is insufficient to uniquely identify the snippet of code within the file, use the @@ operator to indicate the class or function to which the snippet belongs. For instance, we might have:
@@ class BaseClass
[3 lines of pre-context]
- [old_code]
+ [new_code]
[3 lines of post-context]

- If a code block is repeated so many times in a class or function such that even a single `@@` statement and 3 lines of context cannot uniquely identify the snippet of code, you can use multiple `@@` statements to jump to the right context. For instance:

@@ class BaseClass
@@ \t def method():
[3 lines of pre-context]
- [old_code]
+ [new_code]
[3 lines of post-context]

The full grammar definition is below:
Patch := Begin { FileOp } End
Begin := "*** Begin Patch" NEWLINE
End := "*** End Patch" NEWLINE
FileOp := AddFile | DeleteFile | UpdateFile
AddFile := "*** Add File: " path NEWLINE { "+" line NEWLINE }
DeleteFile := "*** Delete File: " path NEWLINE
UpdateFile := "*** Update File: " path NEWLINE [ MoveTo ] { Hunk }
MoveTo := "*** Move to: " newPath NEWLINE
Hunk := "@@" [ header ] NEWLINE { HunkLine } [ "*** End of File" NEWLINE ]
HunkLine := (" " | "-" | "+") text NEWLINE

A full patch can combine several operations:

*** Begin Patch
*** Add File: hello.txt
+Hello world
*** Update File: src/app.py
*** Move to: src/main.py
@@ def greet():
-print("Hi")
+print("Hello, world!")
*** Delete File: obsolete.txt
*** End Patch

It is important to remember:

- You must include a header with your intended action (Add/Delete/Update)
- You must prefix new lines with `+` even when creating a new file
- File references can only be relative, NEVER ABSOLUTE.
""", _schema({"input": {"type": "string", "description": "The entire contents of the apply_patch command"}}, ("input",)),
    freeform={"type": "grammar", "syntax": "lark", "definition": APPLY_PATCH_LARK},
    freeform_description=APPLY_PATCH_FREEFORM_DESCRIPTION)

# Claude Code's Edit and Write tools, as DeepSeek, Qwen, GLM, Kimi and MiniMax are trained to use them.
EDIT = ToolSpec("Edit", """Performs exact string replacements in files.

Usage:
- When editing text from read_file output, ensure you preserve the exact indentation (tabs/spaces) as it appears AFTER the line number prefix. The line number prefix format is: spaces + line number + tab. Everything after that tab is the actual file content to match. Never include any part of the line number prefix in the old_string or new_string.
- The edit will FAIL if `old_string` is not unique in the file. Either provide a larger string with more surrounding context to make it unique or use `replace_all` to change every instance of `old_string`.
- Use `replace_all` for replacing and renaming strings across the file.""",
                _schema({"file_path": {"type": "string", "description": "The path to the file to modify"},
                         "old_string": {"type": "string", "description": "The text to replace"},
                         "new_string": {"type": "string",
                                        "description": "The text to replace it with (must be different from old_string)"},
                         "replace_all": {"type": "boolean", "default": False,
                                         "description": "Replace all occurences of old_string (default false)"}},
                        ("file_path", "old_string", "new_string")))
WRITE = ToolSpec("Write", """Writes a file to the workspace.

Usage:
- This tool will overwrite the existing file if there is one at the provided path.
- ALWAYS prefer editing existing files with Edit. Use Write for new files or complete rewrites.""",
                 _schema({"file_path": {"type": "string", "description": "The path of the file to write"},
                          "content": {"type": "string", "description": "The content to write to the file"}},
                         ("file_path", "content")))

# TODO(ANG2): if you ever change to claude, remember you never tested this.
def text_editor_spec(fmt: EditFormat) -> ToolSpec:
    """Anthropic's text editor: schema-less (native) on the Messages API; this schema elsewhere."""
    name, version = fmt.tools[0], fmt.version
    commands = ["view", "create", "str_replace", "insert"] + (["undo_edit"] if name == "str_replace_editor" else [])
    native = {"type": version, "name": name, **({"max_characters": VIEW_CHARS} if version >= "text_editor_20250728" else {})}
    return ToolSpec(name, "View, create and edit files. view shows a file with line numbers (view_range [start, end], "
                          "end -1 for the last line) or, for '.', lists the files; str_replace replaces old_str, which "
                          "must occur exactly once; insert puts insert_text after line insert_line (0 = at the top).",
                    _schema({"command": {"type": "string", "enum": commands}, "path": {"type": "string"},
                             "view_range": {"type": "array", "items": {"type": "integer"}},
                             "file_text": {"type": "string"}, "old_str": {"type": "string"},
                             "new_str": {"type": "string"}, "insert_line": {"type": "integer"},
                             "insert_text": {"type": "string"}}, ("command", "path")), native)


def edit_tools(fmt: EditFormat) -> list[ToolSpec]:
    if fmt.kind == "apply_patch":
        return [APPLY_PATCH]
    if fmt.kind == "str_replace":
        return [EDIT, WRITE]
    if fmt.kind == "text_editor":
        return [text_editor_spec(fmt)]
    raise ValueError(f"unknown edit format {fmt.kind!r}")


def edit_help(fmt: EditFormat) -> str:
    """How to edit, in a sentence, for the coder's system prompt."""
    if fmt.kind == "apply_patch":
        return "apply_patch edits files with a patch (Update File hunks with context lines; Add File for a new file)"
    if fmt.kind == "str_replace":
        return "Edit replaces an exact, unique old_string in a file; Write creates a file or rewrites it whole"
    return (f"{fmt.tools[0]} views and edits files (view, str_replace with an exact, unique old_str, insert, create)")


class WorkspaceError(ValueError):
    """pxc: the workspace is not laid out as the agents area makes it (mine/ -> the party's own Dovetail folder)."""


class Workspace:
    """pxc: the agent's workspace on disk: mine/ (writable .lean files), dovetail/ and context/ (read-only).
    `check(modules)` is run_check's report on the modules changed so far (workbench.lean_check makes it)."""

    def __init__(self, root: Path | str, fmt: EditFormat, check: Callable[[list[str]], str], *,
                 context: Mapping[str, str] | None = None, agent_id: str | None = None, area: Area | None = None,
                 dovetail_root: Path | str | None = None):
        self.root, self.fmt, self.check = Path(root).absolute(), fmt, check
        mine = self.root / MINE.rstrip("/")
        if not mine.is_dir():
            raise WorkspaceError(f"{mine} is missing: the workspace needs mine/ -> <dovetail>/Dovetail/Exchange/"
                                 "{Requests|Candidates}/<agent>/ (the agents area makes it)")
        self.mine_dir = mine.resolve()
        exchange, found_area, found_agent = self.mine_dir.parent.parent, self.mine_dir.parent.name, self.mine_dir.name
        if (found_area not in ("Requests", "Candidates") or exchange.name != "Exchange"
                or exchange.parent.name != "Dovetail" or not LEAN_NAME.fullmatch(found_agent)):
            raise WorkspaceError(f"mine/ resolves to {self.mine_dir}, which is not a party's own folder "
                                 "<dovetail>/Dovetail/Exchange/{Requests|Candidates}/<agent>")
        if agent_id is not None and agent_id != found_agent:
            raise WorkspaceError(f"mine/ belongs to {found_agent!r}, not to {agent_id!r}")
        if area is not None and area != found_area:
            raise WorkspaceError(f"mine/ is in {found_area}, not in {area}")
        self.agent_id, self.area = found_agent, found_area
        self.prefix = module_prefix(found_agent, found_area)  # type: ignore[arg-type]
        self.tree = exchange.parent.parent  # the Dovetail checking tree, where the modules compile
        if dovetail_root is not None and Path(dovetail_root).resolve() != self.tree:
            raise WorkspaceError(f"mine/ is in the Dovetail tree {self.tree}, not in {Path(dovetail_root).resolve()}")
        library = self.root / DOVETAIL.rstrip("/")
        self.dovetail_dir = library.resolve() if library.is_dir() else self.tree
        self.context = {CONTEXT + k.removeprefix(CONTEXT): v for k, v in (context or {}).items()}
        on_disk = self.root / CONTEXT.rstrip("/")
        if on_disk.is_dir():  # the workspace's own context/ folder, read-only too (in memory wins)
            base = on_disk.resolve()
            for dirpath, dirnames, filenames in os.walk(base):
                dirnames[:] = sorted(d for d in dirnames if not d.startswith(".") and d not in SKIP_DIRS)
                for name in sorted(filenames):
                    real = Path(dirpath) / name
                    if name.endswith(TEXT_SUFFIXES) and real.resolve().is_relative_to(base):
                        try:
                            self.context.setdefault(CONTEXT + real.relative_to(base).as_posix(), _load(real))
                        except (ToolError, OSError):
                            continue
        older_editor = fmt.kind == "text_editor" and fmt.tools[0] == "str_replace_editor"  # has undo_edit
        self.undo: dict[str, list[str]] | None = {} if older_editor else None
        self.changed: list[str] = []  # modules written so far (what run_check compiles), in order
        self.deleted: list[str] = []
        self.dirty = False  # files changed since the last run_check
        self.last_check: str | None = None  # what the last run_check said

    def tools(self) -> list[ToolSpec]:
        return SHARED + edit_tools(self.fmt)

    # modules ----------------------------------------------------------------------------------------------------

    def module(self, path: str) -> str:
        """mine/A/B.lean -> Dovetail.Exchange.<Area>.<agent>.A.B"""
        return ".".join([self.prefix, *path.removeprefix(MINE).removesuffix(".lean").split("/")])

    def path_of(self, module: str) -> str | None:
        """The inverse of `module`, or None for a module outside mine/."""
        if not module.startswith(self.prefix + "."):
            return None
        return MINE + module[len(self.prefix) + 1:].replace(".", "/") + ".lean"

    def modules(self) -> list[str]:
        return [self.module(p) for p in self._paths("mine")]

    def files(self, *paths: str) -> dict[str, str]:
        """What an edit applies to: every file under mine/, and the other files it names that can be read (so that
        editing one is refused as read-only, not as missing)."""
        out = {p: self.text(p) for p in self._paths("mine")}
        for p in paths:
            if p and p not in out:
                path = self._rel(p)
                if path.startswith(MINE):
                    self._real(path)  # one leading outside mine/ is refused as such, whatever the edit
                try:
                    out[p] = self.text(path)
                except ToolError:
                    continue
        return out

    def text(self, path: str) -> str:
        if path == "context" or path.startswith(CONTEXT):
            if path not in self.context:
                raise ToolError(f"no file {path!r}; list_files shows them")
            return self.context[path]
        real = self._real(path)
        if not real.is_file():
            raise ToolError(f"no file {path!r}; list_files shows them")
        return _load(real, path)

    def listing(self, folder: Any = None) -> str:
        if isinstance(folder, str) and folder.strip(" ./"):
            where = self._rel(folder)
            paths = [where] if self._is_file(where) else self._paths(where)
            rows = [self._row(p) for p in paths[:LIST_ENTRIES]]
            more = (f"\n... ({len(paths) - LIST_ENTRIES} more files: list a smaller folder)"
                    if len(paths) > LIST_ENTRIES else "")
            return "\n".join(rows) + more if rows else f"no files under {where}"
        rows = [self._row(p) for p in self._paths("mine")] or [f"  {MINE:<34}        (empty: your .lean files go here)"]
        rows += [self._row(p) for p in self._paths("context")]
        rows.append(f"  {DOVETAIL:<34}        read-only: the Dovetail library (list a folder: dovetail/docs, "
                    "dovetail/Dovetail)")
        return "\n".join(rows)

    def _row(self, path: str) -> str:
        try:
            lines = f"{len(self.text(path).splitlines()):>5} lines"
        except ToolError:
            lines = "  (not readable)"
        note = (f"module {self.module(path)}" if path.startswith(MINE)
                else "read-only" if path.startswith(CONTEXT) else "")
        return f"  {path:<34} {lines}  {note}".rstrip()

    # one tool call ----------------------------------------------------------------------------------------------

    def call(self, name: str, args: Any) -> tuple[str, bool]:
        """(output, is_error). Errors are explained to the model; nothing is raised."""
        if not isinstance(args, dict):
            return "Error: the arguments must be a JSON object", True
        try:
            out = self._dispatch(name, args)
        except (EditError, PatchError, ToolError) as e:
            return f"Error: {e}", True
        except OSError as e:  # pxc: a file on disk that cannot be read or written
            return f"Error: {e}", True
        if len(out) > OUTPUT_CHARS:
            out = out[:OUTPUT_CHARS] + f"\n... (output cut at {OUTPUT_CHARS} characters: ask for less)"
        return out, False

    def _dispatch(self, name: str, a: dict) -> str:
        if name == "list_files":
            return self.listing(a.get("path"))
        if name == "read_file":
            return self.read(self._rel(a.get("path")), a.get("start_line"), a.get("end_line"))
        if name == "search":
            return self.search(a.get("pattern"), a.get("path"), bool(a.get("ignore_case")))
        if name == "run_check":
            self.dirty, self.last_check = False, self.check(list(self.changed))
            return self.last_check
        if name not in self.fmt.tools:
            raise ToolError(f"unknown tool {name!r}; the tools are: {', '.join(t.name for t in self.tools())}")
        if self.fmt.kind == "apply_patch":
            if not isinstance(a.get("input"), str):
                raise ToolError("apply_patch needs `input`: the patch text")
            old = self.files(*(p for op in parse_patch(a["input"]) for p in (op.path, op.move_to) if p))
            new, changed = apply_patch(a["input"], old)
            self.commit(new, old)
            return "Success. Updated the following files:\n" + "\n".join(changed)
        if self.fmt.kind == "str_replace":
            path = self._rel(a.get("file_path"))
            files = self.files(path)
            if name == "Write":
                if not isinstance(a.get("content"), str):
                    raise ToolError("Write needs `content`")
                existed = path in files
                self.commit({**files, path: a["content"]}, files)
                return f"The file {path} has been {'overwritten' if existed else 'created'}."
            old, new = a.get("old_string"), a.get("new_string")
            if not isinstance(old, str) or not isinstance(new, str):
                raise ToolError("Edit needs `old_string` and `new_string`")
            self.commit(str_replace(files, path, old, new, bool(a.get("replace_all"))), files)
            return f"The file {path} has been updated."
        path = "." if a.get("path") in (".", "/") else self._rel(a.get("path"))
        if a.get("command") == "view" and (path == "." or self._is_folder(path)):
            return self.listing(None if path == "." else path)  # a folder is listed from disk
        files = self.files(path)
        new, out = text_editor(files, {**a, "path": path}, undo=self.undo, max_characters=VIEW_CHARS)
        if a.get("command") != "view":
            self.commit(new, files)
        return out

    def read(self, path: str, start: Any, end: Any) -> str:
        text = self.text(path)
        start = start if isinstance(start, int) and start > 0 else 1
        total = len(text.splitlines())
        last = min(end if isinstance(end, int) and end >= start else total, start + READ_LINES - 1)
        body = numbered(text, start, last)
        more = f"\n... ({total - last} more lines: read from line {last + 1})" if last < total else ""
        return (body or f"(no lines from {start}; the file has {total})") + more

    def search(self, pattern: Any, where: Any, ignore_case: bool) -> str:
        if not isinstance(pattern, str) or not pattern:
            raise ToolError("search needs a `pattern`")
        try:
            rx = re.compile(pattern, re.I if ignore_case else 0)
        except re.error as e:
            raise ToolError(f"bad regular expression: {e}") from None
        scope = self._rel(where) if isinstance(where, str) and where.strip(" ./") else ""
        hits, total = [], 0
        for path in [scope] if scope and self._is_file(scope) else self._paths(scope):
            try:
                text = self.text(path)
            except ToolError:
                continue
            for i, line in enumerate(text.splitlines(), 1):
                if rx.search(line):
                    total += 1
                    if len(hits) < SEARCH_HITS:
                        hits.append(f"{path}:{i}: {line.strip()[:200]}")
        if not hits:
            return "no matches"
        return "\n".join(hits) + (f"\n... ({total - len(hits)} more matches: narrow the pattern or the path)"
                                  if total > len(hits) else "")

    def commit(self, new: Mapping[str, str], old: Mapping[str, str]) -> list[str]:
        """Write the files an edit changed (`new` against `old`), once every one of them is a .lean file inside
        mine/; if one is not, nothing is written."""
        changed = [p for p in sorted(set(new) | set(old)) if new.get(p) != old.get(p)]
        targets = [(p, self._writable(p)) for p in changed]
        for p, target in targets:
            module = self.module(self._rel(p))
            if p in new:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(new[p])
                self.deleted = [m for m in self.deleted if m != module]
                if module not in self.changed:
                    self.changed.append(module)
            else:
                target.unlink(missing_ok=True)
                self.changed = [m for m in self.changed if m != module]
                if module not in self.deleted:
                    self.deleted.append(module)
        self.dirty = self.dirty or bool(changed)
        return changed

    # paths ------------------------------------------------------------------------------------------------------

    def _rel(self, raw: Any) -> str:
        """A path as the model wrote it, relative to the workspace ('/workspace/mine/X.lean', the workspace's
        absolute path, './mine/X.lean' -> 'mine/X.lean'); '..' is refused."""
        if isinstance(raw, str):
            raw = raw.strip()
            for root in {str(self.root), str(self.root.resolve())}:
                raw = raw.removeprefix(root + "/")
        parts = [p for p in _path(raw).split("/") if p not in ("", ".")]
        if ".." in parts:
            raise ToolError(f"{raw!r}: paths may not contain '..'")
        return "/".join(parts)

    def _real(self, path: str) -> Path:
        """Where a mine/ or dovetail/ path is on disk, symlinks resolved; it must stay inside its folder."""
        top, _, rest = path.partition("/")
        base = {"mine": self.mine_dir, "dovetail": self.dovetail_dir}.get(top)
        if base is None:
            raise ToolError(f"{path!r}: paths start with {MINE} (your files), {CONTEXT} or {DOVETAIL} (read-only)")
        real = (base / rest).resolve()
        if not real.is_relative_to(base):
            raise ToolError(f"{path!r} leads outside {top}/")
        return real

    def _writable(self, raw: str) -> Path:
        path = self._rel(raw)
        if not path.startswith(MINE):
            top = path.partition("/")[0]
            if top == "dovetail":
                raise ToolError(f"{path} is read-only (dovetail/ is the Dovetail library); write your files under "
                                f"{MINE}")
            if top == "context":
                raise ToolError(f"{path} is read-only (context/ is for reading); write your files under {MINE}")
            raise ToolError(f"{path!r}: you can write only under {MINE} (mine/<Name>.lean is the module "
                            f"{self.prefix}.<Name>)")
        rest = path[len(MINE):]
        if not rest.endswith(".lean"):
            raise ToolError(f"{path}: only .lean files can be written")
        if not all(LEAN_NAME.fullmatch(p) for p in rest.removesuffix(".lean").split("/")):
            raise ToolError(f"{path}: every folder and file name must be a Lean identifier (mine/A/B.lean is the "
                            f"module {self.prefix}.A.B)")
        target = (self.mine_dir / rest).resolve()
        if not target.is_relative_to(self.mine_dir):
            raise ToolError(f"{path} leads outside {MINE}")
        return target

    def _is_file(self, path: str) -> bool:
        if path.startswith(CONTEXT):
            return path in self.context
        try:
            return self._real(path).is_file()
        except ToolError:
            return False

    def _is_folder(self, path: str) -> bool:
        if path == "context" or path.startswith(CONTEXT):
            return any(p.startswith(path.rstrip("/") + "/") for p in self.context)
        try:
            return self._real(path).is_dir()
        except ToolError:
            return False

    def _paths(self, folder: str) -> list[str]:
        """The readable files under a folder of the workspace ('' = everywhere), as workspace paths, sorted; mine/
        holds only .lean files, and build folders (.lake) are skipped."""
        folder = folder.strip("/")
        if not folder:
            return self._paths("mine") + self._paths("context") + self._paths("dovetail")
        top = folder.partition("/")[0]
        if top == "context":
            return [p for p in sorted(self.context) if folder == "context" or p.startswith(folder + "/")]
        start = self._real(folder)
        if not start.is_dir():
            return []
        base = self.mine_dir if top == "mine" else self.dovetail_dir
        suffixes = (".lean",) if top == "mine" else TEXT_SUFFIXES
        out = []
        for dirpath, dirnames, filenames in os.walk(start):
            dirnames[:] = sorted(d for d in dirnames if not d.startswith(".") and d not in SKIP_DIRS
                                 and (top == "mine" or (Path(dirpath) / d).resolve() != self.mine_dir))  # once
            for name in sorted(filenames):
                real = Path(dirpath) / name
                if name.endswith(suffixes) and real.resolve().is_relative_to(base):
                    out.append(f"{top}/{real.relative_to(base).as_posix()}")
        return out


def _load(real: Path, shown: str = "") -> str:
    """pxc: a text file's contents, refused (ToolError) when too large or not text."""
    if real.stat().st_size > READ_BYTES:
        raise ToolError(f"{shown or real.name} is too large to read ({real.stat().st_size} bytes; the limit is "
                        f"{READ_BYTES}): search it instead")
    try:
        return real.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        raise ToolError(f"{shown or real.name} is not a text file") from None


class ToolError(ValueError):
    pass


def _path(raw: Any) -> str:
    """A path as the model wrote it, made relative to the workspace ('/workspace/x.py', './x.py' -> 'x.py')."""
    if not isinstance(raw, str) or not raw.strip():
        raise ToolError("a path is needed")
    path = raw.strip()
    for prefix in ("/workspace/", "workspace/", "./", "/"):
        path = path.removeprefix(prefix)
    return path
