"""Claude Agent SDK backend (`claude_agent_sdk.query`), imported lazily.

- Per-agent `CLAUDE_CONFIG_DIR=state/<agent>/claude` with settings.json `cleanupPeriodDays: 365`, so
  sessions (stored under `$CLAUDE_CONFIG_DIR/projects/<cwd-slug>/<id>.jsonl`) survive multi-day
  pauses. Turns always run with cwd = the agent workspace so `resume=` finds them.
- The gateway is the only MCP server (`strict_mcp_config`). Its config, including the exchange
  tokens from the gateway spec's env, is written to `state/<agent>/claude/mcp-<role>.json` (mode
  0600) and passed by path, so the tokens never appear on a command line. In the CLI's own env the
  token variables are blanked, and Read/Edit are denied on the agent's private state (that file,
  CODEX_HOME, the databases, the project's .env).
- `permission_mode="dontAsk"`: anything not pre-approved is denied without prompting. Pre-approved:
  every gateway tool plus file tools (Read/Grep/Glob/Edit/Write) and skills. No Bash by default:
  Lean runs only through the gateway.
- `ANTHROPIC_API_KEY` comes from the environment (`.env` is loaded with core.config.load_env).

Options: tools, extra_allowed_tools, disallowed_tools, max_turns, max_budget_usd,
system_prompt_mode ("append" to the claude_code preset, or "replace"), env, cli_path,
fresh_on_resume_failure (default true).
"""
from __future__ import annotations

import asyncio
import dataclasses
import json
import os
from collections.abc import AsyncIterator, Callable
from pathlib import Path
from typing import Any

from pxc.core.backend import McpServerSpec, TurnRequest, TurnResult, register_backend
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import PROJECT_ROOT, BackendConfig, load_env

from ..common import AgentPaths, request_state_dir, safe_name, secret_env_names, transcript_path

DEFAULT_MODEL = "claude-opus-5-5"
DEFAULT_TOOLS = ["Read", "Grep", "Glob", "Edit", "Write", "Skill"]
SETTINGS = {"cleanupPeriodDays": 365}

QueryFn = Callable[..., AsyncIterator[Any]]


def prepare_config_dir(state_dir: Path) -> Path:
    config_dir = AgentPaths(state_dir).claude_config
    config_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(config_dir, 0o700)
    settings_path = config_dir / "settings.json"
    settings: dict[str, Any] = {}
    if settings_path.is_file():
        try:
            settings = json.loads(settings_path.read_text())
        except json.JSONDecodeError:
            settings = {}
    if any(settings.get(k) != v for k, v in SETTINGS.items()):
        settings.update(SETTINGS)
        settings_path.write_text(json.dumps(settings, indent=2) + "\n")
    return config_dir


def mcp_config(servers: list[McpServerSpec], forward_env: list[str]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for spec in servers:
        if spec.transport == "stdio":
            env = {name: os.environ[name] for name in forward_env if name in os.environ}
            env.update(spec.env)
            out[spec.name] = {"type": "stdio", "command": spec.command, "args": list(spec.args), "env": env}
        else:
            headers = dict(spec.headers)
            if spec.bearer_token_env_var and os.environ.get(spec.bearer_token_env_var):
                headers["Authorization"] = f"Bearer {os.environ[spec.bearer_token_env_var]}"
            out[spec.name] = {"type": "http", "url": spec.url, "headers": headers}
    return {"mcpServers": out}


def _to_jsonable(message: Any) -> dict[str, Any]:
    if dataclasses.is_dataclass(message) and not isinstance(message, type):
        body = dataclasses.asdict(message)
    elif isinstance(message, dict):
        body = dict(message)
    else:
        body = {"repr": repr(message)}
    return {"type": type(message).__name__, **body}


@register_backend("claude")
class ClaudeBackend:
    name = "claude"

    def __init__(self, config: BackendConfig, query: QueryFn | None = None, clock: Clock | None = None):
        self.config, self.options = config, dict(config.options)
        self._query = query
        self.clock = clock or SystemClock()

    def model(self, request: TurnRequest) -> str:
        return request.model or self.config.model or DEFAULT_MODEL

    def build_options(self, request: TurnRequest, resume_id: str | None) -> Any:
        from claude_agent_sdk import ClaudeAgentOptions

        state_dir = request_state_dir(request)
        config_dir = prepare_config_dir(state_dir)
        mcp_path = config_dir / f"mcp-{safe_name(request.role)}.json"
        mcp_path.write_text(json.dumps(mcp_config(request.mcp_servers,
                                                  list(request.extra.get("forward_env", []))), indent=2))
        os.chmod(mcp_path, 0o600)
        tools = list(self.options.get("tools", DEFAULT_TOOLS))
        allowed = [f"mcp__{s.name}" for s in request.mcp_servers] \
            + [f"mcp__{s.name}__*" for s in request.mcp_servers] \
            + [t for t in tools if t != "Skill"] + list(self.options.get("extra_allowed_tools", []))
        system = request.extra.get("system_prompt") or ""
        if self.options.get("system_prompt_mode", "append") == "replace":
            system_prompt: Any = system
        else:
            system_prompt = {"type": "preset", "preset": "claude_code", "append": system}
        env = {"CLAUDE_CONFIG_DIR": str(config_dir)}
        env.update({k: str(v) for k, v in dict(self.options.get("env", {})).items()})
        # keep: The SDK merges `env` over our own environment and cannot unset variables: blank the
        # exchange tokens so neither the CLI nor any tool it runs inherits them. The gateway gets the
        # real values from its MCP config (written 0600 above, unreadable through the tools).
        for name in secret_env_names(request):
            env[name] = ""
        env["PXC_NO_DOTENV"] = "1"
        kwargs: dict[str, Any] = dict(
            model=self.model(request),
            system_prompt=system_prompt,
            cwd=str(Path(request.workspace).resolve()),
            mcp_servers=str(mcp_path),
            strict_mcp_config=True,
            tools=tools,
            allowed_tools=allowed,
            disallowed_tools=list(self.options.get("disallowed_tools", ["Bash", "WebFetch", "WebSearch"]))
            + self.private_path_rules(state_dir, request.extra.get("config_path")),
            permission_mode="dontAsk",
            resume=resume_id,
            add_dirs=[str(p) for p in request.extra.get("writable_dirs", [])],
            env=env,
            setting_sources=["user", "project"],
            skills="all" if "Skill" in tools else None,
            max_turns=self.options.get("max_turns"),
            max_budget_usd=self.options.get("max_budget_usd"),
        )
        if self.options.get("cli_path"):
            kwargs["cli_path"] = self.options["cli_path"]
        return ClaudeAgentOptions(**kwargs)

    @staticmethod
    def private_path_rules(state_dir: Path, config_path: str | Path | None = None) -> list[str]:
        """Deny file tools on the party's private state: CLI configs (which hold the gateway env),
        the gateway's and runner's databases, the project's .env and the tokens next to the agent
        config (`<config>.env`, written by `pxc agent token` / `join`)."""
        state = Path(state_dir).resolve()
        paths = [f"{state}/claude/**", f"{state}/codex/**", f"{state}/*.db", f"{state}/*.db-*",
                 f"{PROJECT_ROOT}/.env"]
        if config_path:
            paths.append(str(Path(config_path).resolve().with_suffix(".env")))
        return [f"{tool}(/{path})" for path in paths for tool in ("Read", "Edit")]

    def _query_fn(self) -> QueryFn:
        if self._query is not None:
            return self._query
        from claude_agent_sdk import query
        return query

    async def run_turn(self, request: TurnRequest) -> TurnResult:
        load_env()
        resume_id = request.resume_session_id
        result, streamed = await self._attempt(request, resume_id, request.prompt)
        if resume_id and not result.ok and streamed == 0 and self.options.get("fresh_on_resume_failure", True) \
                and not (result.error or "").startswith("timeout"):
            note = (f"(Your previous session {resume_id} could not be resumed; this is a fresh session. "
                    "Re-read the negotiation before acting.)\n\n")
            result, _ = await self._attempt(request, None, note + request.prompt)
        return result

    async def _attempt(self, request: TurnRequest, resume_id: str | None,
                       prompt: str) -> tuple[TurnResult, int]:
        options = self.build_options(request, resume_id)
        path = transcript_path(request_state_dir(request), request.session_key, self.name, clock=self.clock)
        session_id: str | None = None
        final: Any = None
        texts: list[str] = []
        error: str | None = None
        streamed = 0
        stream = self._query_fn()(prompt=prompt, options=options)
        with path.open("w") as transcript:
            transcript.write(json.dumps({"pxc": "turn", "backend": self.name, "resume": resume_id,
                                         "model": self.model(request), "prompt": prompt}) + "\n")
            try:
                async with asyncio.timeout(request.timeout_s or self.config.timeout_s):
                    async for message in stream:
                        transcript.write(json.dumps(_to_jsonable(message), default=str) + "\n")
                        transcript.flush()
                        kind = type(message).__name__
                        if kind != "SystemMessage":
                            streamed += 1
                        sid = getattr(message, "session_id", None)
                        if kind == "SystemMessage" and isinstance(getattr(message, "data", None), dict):
                            sid = sid or message.data.get("session_id")
                        if sid:
                            session_id = str(sid)
                        if kind == "AssistantMessage":
                            parts = [getattr(b, "text", "") for b in getattr(message, "content", []) or []]
                            text = "".join(p for p in parts if p)
                            if text:
                                texts.append(text)
                        elif kind == "ResultMessage":
                            final = message
            except TimeoutError:
                error = "timeout: claude turn exceeded its time limit and was cancelled"
            except Exception as exc:
                error = f"{type(exc).__name__}: {exc}"
            finally:
                aclose = getattr(stream, "aclose", None)
                if aclose is not None:
                    try:
                        await aclose()
                    except Exception:
                        pass
        usage: dict[str, Any] = {}
        final_text = texts[-1] if texts else ""
        if final is not None:
            usage = dict(getattr(final, "usage", None) or {})
            for key in ("total_cost_usd", "num_turns", "duration_ms"):
                if getattr(final, key, None) is not None:
                    usage[key] = getattr(final, key)
            final_text = getattr(final, "result", None) or final_text
            if error is None and (getattr(final, "is_error", False) or getattr(final, "subtype", "success")
                                  != "success"):
                details = getattr(final, "errors", None) or getattr(final, "result", None) or ""
                error = f"claude result {getattr(final, 'subtype', 'error')}" + (f": {details}" if details else "")
        elif error is None:
            error = "claude stream ended without a result message"
        return TurnResult(ok=error is None, session_id=session_id or (resume_id if error else None),
                          final_text=str(final_text or ""), transcript_path=str(path), usage=usage,
                          error=error), streamed
