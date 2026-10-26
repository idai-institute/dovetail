"""Exact-string edits, as two families of coding models were trained to make them.

- `str_replace`: Claude Code's Edit tool (file_path, old_string, new_string, replace_all), which DeepSeek, Qwen, GLM,
  Kimi and MiniMax also train for: old_string must occur exactly once unless replace_all, and must differ from
  new_string; an empty old_string creates a file.
- `text_editor`: Anthropic's text editor tool (`str_replace_based_edit_tool`, text_editor_20250728): view (with an
  optional [start, end] line range, -1 meaning the last line), create, str_replace (exactly one occurrence), insert
  (after a line, 0 = at the top). Claude 4.5+ keeps trailing newlines in string parameters, so matching is exact.

Both work on a dict of files and return the new dict; errors raise EditError with a message meant for the model.
"""

from __future__ import annotations

from collections.abc import Mapping


class EditError(ValueError):
    """The edit cannot be made; nothing was changed. The message is shown to the model."""


def numbered(text: str, start: int = 1, end: int | None = None) -> str:
    """Lines `start`..`end` (1-based, inclusive) as `cat -n` shows them: right-aligned number, a tab, the line."""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    end = len(lines) if end is None or end < 0 else min(end, len(lines))
    return "\n".join(f"{i:6}\t{lines[i - 1]}" for i in range(max(1, start), end + 1))


def str_replace(files: Mapping[str, str], path: str, old: str, new: str, replace_all: bool = False) -> dict[str, str]:
    """Claude Code's Edit: replace `old` by `new` in `path` (every occurrence with replace_all)."""
    out = dict(files)
    if old == new:
        raise EditError("old_string and new_string are the same: nothing to change")
    if old == "":
        if out.get(path):
            raise EditError(f"{path} already exists and is not empty: give the old_string to replace")
        out[path] = new
        return out
    if path not in out:
        raise EditError(f"{path} does not exist")
    count = out[path].count(old)
    if count == 0:
        raise EditError(f"old_string was not found in {path} (it must match exactly, including indentation)")
    if count > 1 and not replace_all:
        raise EditError(f"old_string occurs {count} times in {path}: give more surrounding context to make it unique, "
                        "or set replace_all to replace every occurrence")
    out[path] = out[path].replace(old, new)
    return out


def text_editor(files: Mapping[str, str], args: Mapping, *, undo: dict[str, list[str]] | None = None,
                max_characters: int | None = None) -> tuple[dict[str, str], str]:
    """One command of Anthropic's text editor; (files after it, output for the model). `undo` (path -> earlier
    contents) enables the undo_edit command of the older tool versions."""
    out = dict(files)
    command, path = args.get("command"), args.get("path")
    if not isinstance(path, str) or not path:
        raise EditError("missing 'path'")
    if command == "view":
        if path in (".", "/", ""):
            return out, "\n".join(sorted(out))
        if path not in out:
            raise EditError(f"the path {path} does not exist")
        start, end = 1, None
        rng = args.get("view_range")
        if rng is not None:
            if not (isinstance(rng, list) and len(rng) == 2 and all(isinstance(x, int) for x in rng)):
                raise EditError("view_range must be [start_line, end_line] (end -1 for the end of the file)")
            start, end = rng
            if start < 1 or (end != -1 and end < start):
                raise EditError(f"invalid view_range {rng}: lines are numbered from 1 and end must be >= start, or -1")
        text = numbered(out[path], start, end)
        if max_characters and len(text) > max_characters:
            text = text[:max_characters] + "\n... (truncated: view a smaller range)"
        return out, text
    if command == "create":
        text = args.get("file_text")
        if not isinstance(text, str):
            raise EditError("create needs 'file_text'")
        _keep(undo, out, path)
        out[path] = text
        return out, f"File created: {path}"
    if path not in out:
        raise EditError(f"the path {path} does not exist")
    if command == "str_replace":
        old, new = args.get("old_str"), args.get("new_str", "")
        if not isinstance(old, str) or not isinstance(new, str):
            raise EditError("str_replace needs 'old_str' (and 'new_str')")
        count = out[path].count(old) if old else 0
        if count == 0:
            raise EditError(f"No match found for replacement in {path}: old_str must match exactly, whitespace included")
        if count > 1:
            raise EditError(f"Found {count} matches for replacement text in {path}: give more context to make old_str "
                            "unique")
        _keep(undo, out, path)
        out[path] = out[path].replace(old, new, 1)
        return out, "Successfully replaced text at exactly one location."
    if command == "insert":
        line, text = args.get("insert_line"), args.get("insert_text", args.get("new_str"))
        lines = out[path].split("\n")
        trailing = lines[-1] == ""
        if trailing:
            lines.pop()
        if not isinstance(line, int) or not 0 <= line <= len(lines):
            raise EditError(f"insert_line must be between 0 and {len(lines)} (the number of lines)")
        if not isinstance(text, str):
            raise EditError("insert needs 'insert_text'")
        _keep(undo, out, path)
        new_lines = text.split("\n")
        if new_lines and new_lines[-1] == "":
            new_lines.pop()
        lines[line:line] = new_lines
        out[path] = "\n".join(lines) + ("\n" if trailing or not lines else "")
        return out, f"Text inserted after line {line} of {path}."
    if command == "undo_edit" and undo is not None:
        if not undo.get(path):
            raise EditError(f"no edit of {path} to undo")
        out[path] = undo[path].pop()
        return out, f"Last edit of {path} undone."
    raise EditError(f"unknown command {command!r} (view, create, str_replace, insert"
                    + (", undo_edit)" if undo is not None else ")"))


def _keep(undo: dict[str, list[str]] | None, files: Mapping[str, str], path: str) -> None:
    if undo is not None and path in files:
        undo.setdefault(path, []).append(files[path])
