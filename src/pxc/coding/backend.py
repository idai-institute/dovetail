"""`workbench`: the thesis coder harness as an `AgentBackend`, for the lean_author role.

Any HTTP coding model writes the party's Lean files in the edit format its family was trained on (registry.py):
Codex's apply_patch for OpenAI models, Anthropic's text editor for Claude, Claude Code's Edit/Write for DeepSeek,
Qwen, GLM, Kimi and MiniMax. Configure it in an agent's TOML:

    [backends.lean_author]
    kind = "workbench"
    model = "openai:gpt-6-luna"            # provider:model (see `pxc coder models`)
    options = { max_turns = 16, max_usd = 2.0 }

Options: `allow_unverified` (a coder whose edit format has not been checked end to end is refused, as when the
backend is made, unless this is true: the thesis's --unverified-coder), `max_turns` (16), `max_usd` (2.0: the budget
of one turn, checked before each uncached request), `effort` (OpenAI reasoning effort, default "low"), `cache`
(true: answers are kept per exact request under <state>/coder-cache/, so a rerun replays for free), `lean` ("fake"
uses pxc.core.fakes.FakeLeanToolkit, for demos without Lean), `transcripts_dir`.

A turn's `TurnRequest.extra` may carry: `lean` (a LeanToolkit; otherwise pxc.lean's is made on first use),
`self_check` (a callable run after the modules compile: () or (modules) -> bool | str | (ok, text) | receipt),
`target_module` / `modules` (what to write), `spec_module` (the sealed spec to import), `context` ({name: text}
under context/, e.g. spec text), `diagnostics` (earlier errors), `agent_id`, `area`, `dovetail_root` (checked against
where mine/ leads), `transcripts_dir`.

Each turn's transcript is kept as JSON in <state>/transcripts/<session_id>.json (state = the workspace's parent),
with the providers' native items, so passing its session id back as `resume_session_id` replays the earlier turns
exactly and continues with the new prompt as a user message.
"""

from __future__ import annotations

import asyncio
import dataclasses
import json
import re
import time
import uuid
from pathlib import Path
from typing import Any

from pxc.core.backend import TurnRequest, TurnResult, register_backend
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import BackendConfig
from pxc.core.lean_api import LeanToolkit

from .clients import DEFAULT_CODER, Coder, check_coder, make_coder
from .registry import CoderSpec, UnknownCoder, UnverifiedCoder
from .support import Cache, CostTracker, RunAborted
from .tools import Workspace, WorkspaceError
from .workbench import DEFAULT_TURNS, SelfCheck, add_context, coder_prompt, followup_message, lean_check, run_workbench

DEFAULT_MAX_USD = 2.0
SESSION_ID = re.compile(r"wb-[0-9a-f]{12}")


class NoCache(Cache):
    """Every request goes to the provider (options.cache = false)."""

    def __init__(self) -> None:  # no file
        self.data = {}

    def get(self, key: str) -> dict | None:
        return None

    def put(self, key: str, value: dict) -> None:
        return None


@register_backend("workbench")
class WorkbenchBackend:
    """An AgentBackend over the workbench loop. `coder`, `lean` and `self_check` may be given directly (tests, or a
    host that builds them itself); otherwise the coder is made from `config.model` and the toolkit on first use."""

    name = "workbench"

    def __init__(self, config: BackendConfig, *, coder: Coder | None = None, lean: LeanToolkit | None = None,
                 self_check: SelfCheck | None = None, clock: Clock | None = None):
        self.config, self.options, self.clock = config, dict(config.options), clock or SystemClock()
        self.allow_unverified = bool(self.options.get("allow_unverified", False))
        self.max_turns = int(self.options.get("max_turns", DEFAULT_TURNS))
        self.max_usd = float(self.options.get("max_usd", DEFAULT_MAX_USD))
        self._coder, self._lean, self._self_check = coder, lean, self_check
        self._lean_by_tree: dict[Path, LeanToolkit | None] = {}
        self.model = coder.name if coder is not None else (config.model or DEFAULT_CODER)
        if coder is None:  # refused now, before anything runs or any key is looked up
            self.spec = refuse_or_spec(self.model, self.allow_unverified)
        else:
            self.spec = coder.spec

    async def run_turn(self, request: TurnRequest) -> TurnResult:
        return await asyncio.to_thread(self.run_turn_sync, request)

    def run_turn_sync(self, request: TurnRequest) -> TurnResult:
        started, started_at = time.monotonic(), self._now()
        extra = request.extra
        model = self.model  # a request's own model counts only as provider:model (not, say, the negotiator's)
        if self._coder is None and request.model and ":" in request.model:
            model = request.model
        folder = Path(self.options.get("transcripts_dir") or extra.get("transcripts_dir")
                      or Path(request.workspace).absolute().parent / "transcripts")
        session, note = self._resumed(folder, request.resume_session_id, model)
        session_id = session["session_id"] if session else f"wb-{uuid.uuid4().hex[:12]}"
        path = folder / f"{session_id}.json"
        tracker = getattr(self._coder, "tracker", None) or CostTracker(self.max_usd)  # a given live coder has its own
        run: dict[str, Any] = {"task": request.prompt, "started_at": started_at, **({"note": note} if note else {})}
        ws: Workspace | None = None
        error: str | None = None
        described: dict = {"coder": model}
        try:
            coder = self._coder_for(model, request, tracker)
            described = coder.spec.describe()
            ws = Workspace(request.workspace, coder.spec.format, lambda modules: "", agent_id=extra.get("agent_id"),
                           area=extra.get("area"), dovetail_root=extra.get("dovetail_root"))
            targets = [m for m in [extra.get("target_module"), *(extra.get("modules") or [])] if m]
            ws.check = lean_check(ws, self._lean_for(request, ws), extra.get("self_check") or self._self_check,
                                  targets)
            add_context(ws, request.prompt, targets=targets, spec_module=extra.get("spec_module"),
                        extra=extra.get("context"),
                        diagnostics=extra.get("diagnostics") or (session or {}).get("last_check"))
            if session:
                system, user, history = session["prompt"]["system"], session["prompt"]["user"], session["history"]
                history.append({"user": followup_message(ws, request.prompt)})
            else:
                system, user = coder_prompt(ws, request.prompt)
                history = []
                session = {"session_id": session_id, "session_key": request.session_key, "role": request.role,
                           "model": model, "workspace": str(ws.root), "prompt": {"system": system, "user": user},
                           "history": history, "runs": []}
            run_workbench(coder, ws, system, user, run, max_turns=self.max_turns, history=history,
                          deadline=started + request.timeout_s)
            if ws.dirty:  # files changed after the last run_check (or it never ran): checked once more
                ws.last_check, ws.dirty = ws.check(list(ws.changed)), False
                run["final_check"] = ws.last_check
        except RunAborted as e:  # the budget, or a provider that kept failing
            error = f"{type(e).__name__}: {e}"
        except (WorkspaceError, UnknownCoder, UnverifiedCoder) as e:
            error = str(e)
        except Exception as e:  # a missing key, a provider's malformed answer, ...: reported to the caller
            error = f"{type(e).__name__}: {e}"
        run.pop("prompt", None)  # kept once, at the session's top level
        changed = [ws.path_of(m) for m in ws.changed] if ws else []
        check = ws.last_check if ws else None
        check_ok = None if check is None else check.startswith("ok")
        run.update({"changed": changed, "deleted": [ws.path_of(m) for m in ws.deleted] if ws else [],
                    "check": check, "cost": tracker.summary(), "finished_at": self._now(), "error": error})
        if session is not None:
            session["runs"].append(run)
            session["last_check"] = check
            folder.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(session, indent=1, ensure_ascii=False, default=str) + "\n")
        stopped = run.get("stopped")
        ok = error is None and not stopped and (not changed or check_ok is True)
        summary = (f"[workbench {model}] " + (f"changed {', '.join(changed)}" if changed else "no file changed")
                   + (f"; check: {check.splitlines()[0]}" if check else "") + (f"; stopped: {stopped}" if stopped else "")
                   + (f"; error: {error}" if error else ""))
        answer = run.get("response") or ""
        return TurnResult(ok=ok, session_id=session_id if session is not None else None,
                          final_text=f"{answer}\n\n{summary}" if answer else summary,
                          transcript_path=str(path) if session is not None else None,
                          usage={"turns": run.get("turns", 0), "changed": changed, "check_ok": check_ok,
                                 "coder": described, "cost": tracker.summary()},
                          error=error or (f"stopped: {stopped}" if stopped else None)
                          or (None if ok else "the files do not pass the check"))

    # pieces -----------------------------------------------------------------------------------------------------

    def _now(self) -> str:
        return self.clock.now().isoformat(timespec="seconds")

    def _coder_for(self, model: str, request: TurnRequest, tracker: CostTracker) -> Coder:
        if self._coder is not None:
            return self._coder
        if model != self.model:  # a request's own model: refused like the configured one was
            refuse_or_spec(model, self.allow_unverified)
        cache_dir = Path(request.workspace).absolute().parent / "coder-cache"
        cache = Cache(f"coder-{model.partition(':')[0]}", cache_dir) if self.options.get("cache", True) else NoCache()
        coder = make_coder(model, tracker, allow_unverified=self.allow_unverified, cache=cache)
        effort, provider = self.options.get("effort"), getattr(coder, "provider", None)
        if effort and provider is not None and "reasoning" in provider.extra:  # OpenAI's reasoning effort
            coder.provider = dataclasses.replace(provider, extra={**provider.extra, "reasoning": {"effort": effort}})  # type: ignore[attr-defined]
        return coder

    def _lean_for(self, request: TurnRequest, ws: Workspace) -> LeanToolkit | None:
        if request.extra.get("lean") is not None:
            return request.extra["lean"]
        if self._lean is not None:
            return self._lean
        if ws.tree not in self._lean_by_tree:
            self._lean_by_tree[ws.tree] = default_toolkit(ws.tree, self.options.get("lean"))
        return self._lean_by_tree[ws.tree]

    @staticmethod
    def _resumed(folder: Path, session_id: str | None, model: str) -> tuple[dict | None, str]:
        """The session to continue, or (None, why not) when there is none to resume."""
        if not session_id:
            return None, ""
        path = folder / f"{session_id}.json"
        if not SESSION_ID.fullmatch(session_id) or not path.is_file():
            return None, f"no workbench session {session_id!r} to resume: started a new one"
        try:
            session = json.loads(path.read_text())
            session["prompt"]["system"], session["prompt"]["user"], session["history"]  # noqa: B018
        except (OSError, ValueError, KeyError, TypeError) as e:
            return None, f"workbench session {session_id} cannot be read ({type(e).__name__}): started a new one"
        if session.get("model") != model:
            return None, f"session {session_id} was with {session.get('model')}, not {model}: started a new one"
        return session, ""


def refuse_or_spec(model: str, allow_unverified: bool) -> CoderSpec:
    """The coder's registry spec, or UnknownCoder / UnverifiedCoder / ValueError, with how to override here."""
    try:
        return check_coder(model, allow_unverified=allow_unverified)[0]
    except UnverifiedCoder as e:
        raise UnverifiedCoder(f"{e} In pxc: set options.allow_unverified = true on the workbench backend for a run "
                              "made to check it.") from None


def default_toolkit(tree: Path, kind: Any = None) -> LeanToolkit | None:
    """The Lean toolkit for a Dovetail tree: FakeLeanToolkit if options.lean = "fake", else pxc.lean's (None if
    that area is not installed; run_check then says so)."""
    if kind == "fake":
        from pxc.core.fakes import FakeLeanToolkit

        return FakeLeanToolkit(tree)
    try:
        from pxc.lean.toolkit import LeanToolkit as RealToolkit  # type: ignore[import-not-found]
    except ImportError:
        return None
    for args in ((tree,), ()):
        try:
            return RealToolkit(*args)
        except TypeError:
            continue
    return None
