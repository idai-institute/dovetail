"""Scripted backend: deterministic gateway tool calls from JSON scripts (tests and no-API demos).

Script format:

    {"steps": [
        {"tool": "get_negotiation", "args": {"neg_id": "${neg_id}"}, "save": "neg"},
        {"tool": "propose", "args": {"neg_id": "${neg_id}", "package": "${pkg.package}"},
         "optional": false, "expect_error": false}
     ],
     "final": "proposed round ${neg.round}"}

`${name}` and `${a.b.0.c}` are substituted from `TurnRequest.extra`, the request fields
(`session_key`, `role`, `workspace`, `prompt`) and earlier results saved with `"save"` (`last` is
always the previous result). A string that is exactly `${x}` keeps the value's JSON type.
A failing step stops the script (turn fails) unless it is `optional` or `expect_error`.

Script selection (first file that exists), with trigger = `extra["event_kind"]` (`kickoff` for
client kickoffs) and dir = `options["scripts"]` (relative to the agent config's directory):
    extra["script"], options["script"],
    <dir>/<agent_id>/<trigger>.json, <dir>/<party_role>/<trigger>.json,
    <dir>/<party_role>-<trigger>.json, <dir>/<trigger>.json
Before each `<trigger>.json` the file `<trigger>.<k>.json` is tried, where k counts this trigger's
turns in this session (1, 2, ...), so a scenario can react differently to e.g. its second proposal;
then `<trigger>.g<n>.json`, where n counts this trigger's turns across all of the agent's sessions, so
a scenario can react differently to a second negotiation (each negotiation is its own session).
No script found -> an ok turn that does nothing (the event did not need an action).

The gateway is reached through the first `TurnRequest.mcp_servers` entry (stdio or http), or a
target injected in the constructor (an in-process `MCPServer` in tests); with
`$PXC_GATEWAY_IN_PROCESS=1` the stdio gateway is built in-process (`pxc.gateway.__main__.in_process_server`).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from mcp.client.stdio import StdioServerParameters
from mcp.server.mcpserver import MCPServer

from pxc.core.backend import TurnRequest, TurnResult, register_backend
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import PROJECT_ROOT, BackendConfig
from pxc.core.mcp_client import McpClient
from pxc.gateway.__main__ import in_process_server

from ..common import request_state_dir, transcript_path

VAR = re.compile(r"\$\{([^}]+)\}")
_MISSING = object()


class ScriptError(RuntimeError):
    pass


def lookup(variables: Mapping[str, Any], dotted: str) -> Any:
    value: Any = variables
    for part in dotted.split("."):
        if isinstance(value, Mapping) and part in value:
            value = value[part]
        elif isinstance(value, list) and part.lstrip("-").isdigit() and -len(value) <= int(part) < len(value):
            value = value[int(part)]
        else:
            return _MISSING
    return value


def substitute(value: Any, variables: Mapping[str, Any]) -> Any:
    if isinstance(value, str):
        whole = VAR.fullmatch(value)
        if whole:
            found = lookup(variables, whole.group(1).strip())
            if found is _MISSING:
                raise ScriptError(f"unknown variable ${{{whole.group(1)}}}")
            return found

        def replace(match: re.Match[str]) -> str:
            found = lookup(variables, match.group(1).strip())
            if found is _MISSING:
                raise ScriptError(f"unknown variable ${{{match.group(1)}}}")
            return found if isinstance(found, str) else json.dumps(found)

        return VAR.sub(replace, value)
    if isinstance(value, list):
        return [substitute(v, variables) for v in value]
    if isinstance(value, dict):
        return {substitute(k, variables) if isinstance(k, str) else k: substitute(v, variables)
                for k, v in value.items()}
    return value


@register_backend("scripted")
class ScriptedBackend:
    name = "scripted"

    def __init__(self, config: BackendConfig, target: str | StdioServerParameters | MCPServer | None = None,
                 clock: Clock | None = None):
        self.config, self.options = config, dict(config.options)
        self.target = target
        self.clock = clock or SystemClock()

    def _base_dir(self, request: TurnRequest) -> Path:
        return Path(request.extra.get("config_dir") or PROJECT_ROOT)

    def occurrence(self, request: TurnRequest) -> int:
        """1-based count of turns for (session, trigger), persisted next to the transcripts. Also counts
        the trigger across all sessions (`global_occurrence`)."""
        path = request_state_dir(request) / "scripted_counts.json"
        counts = json.loads(path.read_text()) if path.is_file() else {}
        trigger = request.extra.get('event_kind') or 'default'
        key = f"{request.session_key}:{trigger}"
        counts[key] = counts.get(key, 0) + 1
        counts[f"*:{trigger}"] = counts.get(f"*:{trigger}", 0) + 1
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(counts, sort_keys=True))
        return counts[key]

    def global_occurrence(self, request: TurnRequest) -> int | None:
        """How many turns on this trigger the agent took in any session (after `occurrence` counted this one)."""
        path = request_state_dir(request) / "scripted_counts.json"
        counts = json.loads(path.read_text()) if path.is_file() else {}
        return counts.get(f"*:{request.extra.get('event_kind') or 'default'}")

    def find_script(self, request: TurnRequest, occurrence: int | None = None,
                    overall: int | None = None) -> Path | None:
        base = self._base_dir(request)
        explicit = request.extra.get("script") or self.options.get("script")
        candidates: list[Path] = [Path(explicit)] if explicit else []
        if self.options.get("scripts"):
            root = Path(self.options["scripts"])
            root = root if root.is_absolute() else base / root
            trigger = str(request.extra.get("event_kind") or "default")
            agent, role = request.extra.get("agent_id"), request.extra.get("party_role")
            if agent:
                candidates.append(root / str(agent) / f"{trigger}.json")
            if role:
                candidates += [root / str(role) / f"{trigger}.json", root / f"{role}-{trigger}.json"]
            candidates.append(root / f"{trigger}.json")
        if occurrence is not None or overall is not None:
            candidates = [c for path in candidates
                          for c in ([path.with_name(f"{path.stem}.{occurrence}.json")] if occurrence else [])
                          + ([path.with_name(f"{path.stem}.g{overall}.json")] if overall else []) + [path]]
        for path in candidates:
            path = path if path.is_absolute() else base / path
            if path.is_file():
                return path
        return None

    def _client(self, request: TurnRequest) -> McpClient:
        if self.target is not None:
            return McpClient(self.target)
        if not request.mcp_servers:
            raise ScriptError("no MCP server in the request")
        spec = request.mcp_servers[0]
        if (server := in_process_server(spec)) is not None:
            return McpClient(server)
        if spec.transport == "stdio":
            assert spec.command
            env = dict(os.environ)
            env.update(spec.env)
            return McpClient(StdioServerParameters(command=spec.command, args=list(spec.args), env=env,
                                                   cwd=str(Path(request.workspace).resolve())))
        token = os.environ.get(spec.bearer_token_env_var or "") or None
        assert spec.url
        return McpClient(spec.url, token=token, headers=spec.headers)

    async def run_turn(self, request: TurnRequest) -> TurnResult:
        session_id = request.resume_session_id or \
            "scripted-" + hashlib.sha256(request.session_key.encode()).hexdigest()[:12]
        path = transcript_path(request_state_dir(request), request.session_key, self.name, clock=self.clock)
        occurrence = self.occurrence(request)
        script_path = self.find_script(request, occurrence, self.global_occurrence(request))
        log: list[dict[str, Any]] = []

        def record(entry: dict[str, Any]) -> None:
            log.append(entry)
            with path.open("a") as handle:
                handle.write(json.dumps(entry, default=str) + "\n")

        record({"pxc": "turn", "backend": self.name, "script": str(script_path) if script_path else None,
                "resume": request.resume_session_id, "prompt": request.prompt})
        if script_path is None:
            return TurnResult(ok=True, session_id=session_id, transcript_path=str(path),
                              final_text=f"scripted: no script for {request.extra.get('event_kind')!r}; nothing to do")
        try:
            script = json.loads(script_path.read_text())
        except (OSError, json.JSONDecodeError) as exc:
            return TurnResult(ok=False, session_id=session_id, final_text="", transcript_path=str(path),
                              error=f"bad script {script_path}: {exc}")
        variables: dict[str, Any] = {**request.extra, "session_key": request.session_key, "role": request.role,
                                     "workspace": str(request.workspace), "prompt": request.prompt}
        called: list[str] = []
        error: str | None = None
        try:
            async with self._client(request) as client:
                for index, step in enumerate(script.get("steps", [])):
                    tool = step["tool"]
                    args = substitute(step.get("args", {}), variables)
                    try:
                        result = await client.call(tool, **args)
                    except Exception as exc:  # ToolCallError or transport failure
                        record({"step": index, "tool": tool, "args": args, "ok": False, "error": str(exc)})
                        called.append(f"{tool}!")
                        if step.get("expect_error") or step.get("optional"):
                            variables["last_error"] = str(exc)
                            continue
                        error = f"step {index} {tool}: {exc}"
                        break
                    if step.get("expect_error"):
                        record({"step": index, "tool": tool, "args": args, "ok": False,
                                "error": "expected an error", "result": result})
                        error = f"step {index} {tool}: expected an error but it succeeded"
                        break
                    record({"step": index, "tool": tool, "args": args, "ok": True, "result": result})
                    called.append(tool)
                    variables["last"] = result
                    if step.get("save"):
                        variables[str(step["save"])] = result
        except ScriptError as exc:
            error = str(exc)
        except Exception as exc:  # could not start or reach the gateway
            error = f"{type(exc).__name__}: {exc}"
        final = ""
        if error is None and script.get("final"):
            try:
                final = str(substitute(script["final"], variables))
            except ScriptError as exc:
                final = f"(final text: {exc})"
        summary = f"scripted {script_path.name}: {len(called)} call(s) [{', '.join(called)}]"
        return TurnResult(ok=error is None, session_id=session_id, transcript_path=str(path),
                          final_text="\n".join(p for p in (summary, final) if p),
                          usage={"tool_calls": len(called)}, error=error)
