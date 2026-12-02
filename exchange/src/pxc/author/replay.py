"""Replay a recorded author session: each model run returns the recorded turns, in order, while the tools, Lean and
the library run for real. For demos that must not vary or spend.

A recording is what `GET /author/api/sessions/{id}/runs` returns (`pxc author export`). `pxc author serve --replay
FILE` hands its runs out in order, one per model run (draft, each reply, implement), so a replayed session takes the
same steps as the recorded one: the same number of messages, then agree and implement. The requester's words may
differ; the author's answers will not. The recorded Lean names the recorded entry's namespace; each turn is rewritten
to the namespace of the session being replayed, so a new entry id can be used (the recorded one may already be in the
library).
"""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from pxc.coding.clients import Coder, Reply, ToolCall
from pxc.coding.registry import coder_spec
from pxc.coding.support import CostTracker
from pxc.coding.tools import ToolSpec

NAMESPACE = re.compile(r"namespace (Dovetail\.Library\.[A-Za-z0-9_']+)")


class ReplayError(RuntimeError):
    """The recording cannot serve this run: it has no run or no turn left, or it is not a recording."""


class Recording:
    """A recorded session's model runs, handed out in order by `coder()`."""

    def __init__(self, data: dict[str, Any], source: str = "recording"):
        runs = data.get("runs") if isinstance(data, dict) else None
        if not runs:
            raise ReplayError(f"{source}: no runs (expected the JSON of GET /author/api/sessions/<id>/runs)")
        found = NAMESPACE.search(runs[0].get("prompt", {}).get("system", ""))
        if found is None:
            raise ReplayError(f"{source}: the first run's prompt names no Dovetail.Library namespace")
        self.session_id = data.get("session_id", "?")
        self.runs, self.namespace, self.source = runs, found.group(1), source
        self.used = 0

    @classmethod
    def load(cls, path: str | Path) -> Recording:
        return cls(json.loads(Path(path).read_text()), str(path))

    def coder(self, _tracker: CostTracker) -> ReplayCoder:
        if self.used >= len(self.runs):
            raise ReplayError(f"{self.source}: all {len(self.runs)} recorded runs were replayed; restart the author "
                              "to replay the session again")
        run = self.runs[self.used]
        self.used += 1
        return ReplayCoder(run, self.namespace, f"{self.source} run {self.used}/{len(self.runs)}")

    def describe(self) -> str:
        return f"replay of {self.session_id} ({len(self.runs)} runs, recorded with {self.runs[0].get('backend')})"


class ReplayCoder(Coder):
    """One recorded run: its turns in order, with the recorded namespace rewritten to the current session's."""

    def __init__(self, run: dict[str, Any], recorded_namespace: str, where: str):
        backend = run.get("backend") or run.get("coder") or ""
        super().__init__(f"replay:{backend}", coder_spec(backend))
        self.turns, self.recorded, self.where = list(run.get("transcript", [])), recorded_namespace, where
        # keep: whole names only, so another entry whose namespace merely starts with the recorded one is not rewritten.
        self.pattern = re.compile(re.escape(recorded_namespace) + r"(?![A-Za-z0-9_'])")

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        if not self.turns:
            raise ReplayError(f"{self.where}: no recorded turn left (the replayed session took a different path)")
        found = NAMESPACE.search(system)
        current = found.group(1) if found else self.recorded

        def swap(text: str) -> str:
            return self.pattern.sub(lambda _: current, text)

        recorded = self.turns.pop(0)
        calls = [ToolCall(call["id"], call["name"], swap(call["arguments"])) for call in recorded.get("calls", [])]
        return Reply(swap(recorded.get("text") or ""), calls, offline=True)
