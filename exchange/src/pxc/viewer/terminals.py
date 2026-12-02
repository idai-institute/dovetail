"""Bounded, read-only presentation of ordinary Codex conversations."""
from __future__ import annotations

import json


def sessions(root):
    result = []
    for actor in ("alice", "bob", "carol"):
        base = root / "terminals" / actor / "codex" / "sessions"
        if not base.is_dir() or base.is_symlink():
            continue
        paths = sorted(base.rglob("*.jsonl"), key=lambda path: path.stat().st_mtime, reverse=True)
        for path in paths[:10]:
            if path.is_symlink() or base.resolve() not in path.resolve().parents:
                continue
            result.append({"actor": actor, "path": str(path.relative_to(root)), "modified": path.stat().st_mtime,
                           "bytes": path.stat().st_size, "name": path.stem})
    return result


def transcript(root, path):
    selected = next((entry for entry in sessions(root) if entry["path"] == path), None)
    if selected is None:
        raise FileNotFoundError("Choose a recorded terminal session.")
    target = root / path
    maximum = 2_097_152
    with target.open("rb") as handle:
        if selected["bytes"] > maximum:
            handle.seek(selected["bytes"] - maximum)
            handle.readline()
        lines = handle.read(maximum).splitlines()
    result = []
    for line in lines:
        try:
            record = json.loads(line)
        except (ValueError, UnicodeDecodeError):
            continue
        if record.get("type") != "response_item":
            continue
        payload = record.get("payload", {})
        kind = payload.get("type")
        if kind == "message" and payload.get("role") in {"user", "assistant"}:
            text = "\n".join(item.get("text", "") for item in payload.get("content", []) if isinstance(item, dict))
            event = {"kind": payload["role"], "text": text}
        elif kind in {"function_call", "custom_tool_call"}:
            event = {"kind": "tool", "name": payload.get("name"), "call_id": payload.get("call_id"),
                     "text": payload.get("arguments", payload.get("input", ""))}
        elif kind in {"function_call_output", "custom_tool_call_output"}:
            event = {"kind": "result", "call_id": payload.get("call_id"), "text": payload.get("output", "")}
        else:
            continue
        result.append({**event, "at": record.get("timestamp")})
    return {"actor": selected["actor"], "events": result[-200:], "truncated": selected["bytes"] > maximum or len(result) > 200}
