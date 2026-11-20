"""Lean authoring in the owner's coding harness (`pxc.coding`, the workbench), for X6-P and X7
(eval/sats/PREDICTIONS_X6.md).

One episode = one workbench session: the coder lists, reads and searches a read-only copy of the Dovetail library
(other parties' folders removed), edits its own module through the edit tool its family was trained on (Codex
`apply_patch` for OpenAI models, the Anthropic text editor for Claude), and runs `run_check` (rules, Lean, then the
experiment's self-check, normally J1). It stops by answering without a tool call or at `max_turns`.

Models are reached through AxonHub: `axonhub:<model>` (Responses API) and `axonhub-anthropic:<model>` (Messages API).
Every turn's tokens go to <out>/calls.jsonl, so the SATS ledger and its 15 Mtok cap count them.
"""
from __future__ import annotations

import json
import shutil
import time
from pathlib import Path
from typing import Callable

from pxc.coding.clients import make_coder
from pxc.coding.support import Cache, CostTracker
from pxc.coding.tools import Workspace
from pxc.coding.workbench import add_context, coder_prompt, lean_check, run_workbench
from pxc.core.lean_api import module_path
from pxc.lean import LeanToolkit

from . import ledger

CODER = {"gpt-6.1-sol": "axonhub:gpt-6.1-sol", "claude-fable-5": "axonhub-anthropic:claude-fable-5",
         "claude-opus-5": "axonhub-anthropic:claude-opus-5",  # round 3
         "claude-sonnet-5-5": "axonhub-anthropic:claude-sonnet-5-5"}
HIDDEN = ("Candidates", "Requests", "Batch")  # other parties' folders: not in the coder's library view


def usage_tokens(u: dict) -> int:
    """Input (cached or not) plus output, for both APIs."""
    if not u:
        return 0
    return int(u.get("input_tokens", 0) + u.get("output_tokens", 0) + u.get("cache_read_input_tokens", 0)
               + u.get("cache_creation_input_tokens", 0)) or int(u.get("total_tokens", 0))


def library_view(kit: LeanToolkit, dest: Path, hide_auction: tuple[str, ...] = ()) -> Path:
    """A read-only copy of the Dovetail tree's sources and docs, without other parties' Exchange folders, and
    without the Exchange/Auction files named in `hide_auction` (X7b: what E1-big's authors never saw)."""
    if dest.is_dir():
        return dest
    src = kit.workspace
    tmp = dest.with_suffix(".tmp")
    shutil.rmtree(tmp, ignore_errors=True)
    shutil.copytree(src / "docs", tmp / "docs")
    shutil.copytree(src / "Dovetail", tmp / "Dovetail",
                    ignore=lambda d, names: [n for n in names if Path(d).name == "Exchange" and n in HIDDEN]
                    + [n for n in names if Path(d).name == "Auction" and n.removesuffix(".lean") in hide_auction]
                    + [n for n in names if n.startswith(".")])
    for name in ("README.md", "Dovetail.lean"):
        if (src / name).is_file():
            shutil.copy(src / name, tmp / name)
    tmp.rename(dest)
    return dest


def make_workspace(kit: LeanToolkit, root: Path, agent: str, view: Path) -> Path:
    """<root>/mine -> <tree>/Dovetail/Exchange/Candidates/<agent>/ (fresh), <root>/dovetail -> the library view."""
    mine = kit.workspace / "Dovetail" / "Exchange" / "Candidates" / agent
    if mine.exists():
        shutil.rmtree(mine)
    mine.mkdir(parents=True)
    root.mkdir(parents=True, exist_ok=True)
    for link, target in (("mine", mine), ("dovetail", view)):
        p = root / link
        if p.is_symlink() or p.exists():
            p.unlink()
        p.symlink_to(Path(target).resolve())  # absolute: a relative target silently fell back to the full tree
    return root


def episode(*, model: str, tag: str, out: Path, kit: LeanToolkit, agent: str, target: str, task: str,
            context: dict[str, str], spec_module: str, self_check: Callable[[list[str]], object],
            max_turns: int = 40, experiment: str = "x6", hide_auction: tuple[str, ...] = ()) -> dict:
    """Run one workbench session; return the record (tokens, turns, last check, the target file's text)."""
    view = library_view(kit, out / ("dovetail_view" + ("_" + "_".join(hide_auction) if hide_auction else "")),
                        hide_auction)
    root = make_workspace(kit, out / "ws" / tag, agent, view)
    tracker = CostTracker(1e9)  # the SATS ledger is the cap; checked before each turn below
    cache = Cache(f"coder-{tag}", out / "coder-cache")  # per episode: reps never replay each other
    coder = make_coder(CODER[model], tracker, allow_unverified=True, cache=cache)
    coder.timeout_s = 900  # a long-context thinking turn can exceed the default 300 s (R2b-9)
    ws = Workspace(root, coder.spec.format, lambda modules: "", agent_id=agent, area="Candidates")
    assert ws.dovetail_dir == view.resolve(), f"library view not in use: {ws.dovetail_dir}"
    ws.check = lean_check(ws, kit, self_check, [target])
    add_context(ws, task, targets=[target], spec_module=spec_module, extra=context)
    system, user = coder_prompt(ws, task)
    record: dict = {"tag": tag, "model": model, "coder": CODER[model]}
    calls = out / "calls.jsonl"
    t0 = time.monotonic()
    count = [0]

    class Guard:  # charge each turn to the ledger as it happens, and stop at the cap
        def __init__(self, inner):
            self.inner = inner

        def __getattr__(self, name):
            return getattr(self.inner, name)

        def turn(self, *a, **k):
            if not ledger.can_spend(60_000):
                raise SystemExit("token cap reached")
            reply = self.inner.turn(*a, **k)
            count[0] += 1
            with calls.open("a") as f:
                f.write(json.dumps({"experiment": experiment, "tag": tag, "role": "author", "turn": count[0],
                                    "tokens": 0 if reply.cached else usage_tokens(reply.usage or {}),
                                    "cached": reply.cached, "calls": [c.name for c in reply.calls],
                                    "text": (reply.text or "")[:2000]}) + "\n")
            return reply

    run_workbench(Guard(coder), ws, system, user, record, max_turns=max_turns)
    path = ws.path_of(target)
    text = ws.text(path) if path and ws._is_file(path) else ""
    if not text:
        ws.last_check = f"FAILED: the coder never wrote {path}"
    elif ws.dirty or ws.last_check is None:
        ws.last_check, ws.dirty = ws.check(list(ws.changed) or [target]), False
    tok = sum(usage_tokens(t.get("usage") or {}) for t in record["transcript"])
    rec = {"tag": tag, "model": model, "turns": record.get("turns"), "stopped": record.get("stopped"),
           "response": (record.get("response") or "")[:1500], "last_check": (ws.last_check or "")[:3000],
           "tokens": tok, "seconds": round(time.monotonic() - t0), "target": target, "file_chars": len(text),
           "tool_calls": sum(len(t["calls"]) for t in record["transcript"]),
           "check_calls": sum(c["name"] == "run_check" for t in record["transcript"] for c in t["calls"])}
    (out / "transcripts").mkdir(exist_ok=True)
    (out / "transcripts" / f"{tag}.json").write_text(json.dumps(record, indent=1, default=str))
    (out / "code").mkdir(exist_ok=True)
    if text:
        (out / "code" / f"{tag}.lean").write_text(text)
    rec["text"] = text
    return rec


def module_file(kit: LeanToolkit, module: str) -> Path:
    return kit.workspace / module_path(module)
