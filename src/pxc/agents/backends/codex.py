"""Codex CLI backend: `codex exec --json` with a per-agent CODEX_HOME.

Each turn (re)writes `state/<agent>/codex/config.toml`:
    approval_policy = "never", sandbox_mode = "workspace-write" (writable: workspace + `mine` target),
    project_root_markers = [] (the workspace is the project: its AGENTS.md and .agents/skills only),
    cli_auth_credentials_store = "file" (auth.json stays inside this CODEX_HOME),
    shell_environment_policy: inherit "core" and exclude the gateway's variables, so the model's
    shell never sees the exchange tokens,
    [mcp_servers.gateway] = the party gateway over stdio, tools auto-approved; its env (the tokens)
    is forwarded by name with `env_vars` from codex's process env, never written to disk or argv.

New session:  codex exec --json -C <ws> --add-dir <mine> -s workspace-write --skip-git-repo-check [-m M] -
Resume:       codex exec resume --json --skip-git-repo-check [-m M] <session-id> -      (cwd = <ws>)
The prompt goes on stdin (`-`). `resume` accepts neither -C, --add-dir nor -s, so the sandbox and
writable roots come from config.toml and the working directory from the process cwd.

Credentials: the per-agent CODEX_HOME starts empty. Unless an API key is configured (`api_key_env`),
each turn seeds `auth.json` from the local Codex login, so a `codex login` on this machine (ChatGPT or
API key) is enough to run agents and demos. Source, first match: option `auth_json` (a path, or false
to disable), `$PXC_CODEX_AUTH_JSON` (empty disables), `$CODEX_HOME/auth.json`, `~/.codex/auth.json`.
It is copied (0600) when the agent has none or the local one is newer, so the agent never writes
back to the user's login and a token codex refreshed inside the agent home is kept.

Model provider: by default codex uses OpenAI with the credentials above. Option `provider` routes
it through an OpenAI-compatible gateway instead (Responses API), written as `model_provider` and
`[model_providers.<id>]` in config.toml; codex reads the key from the variable `env_key` names, so
the key is never written to disk, and no auth.json is seeded. `provider` is a preset name from
`PROVIDER_PRESETS` (e.g. "axonhub") or a table {id, name, base_url, env_key, model}; options
`base_url` / `provider_env_key` override the preset. The `axonhub` backend kind is `codex` with
`provider = "axonhub"`: base URL `$AXONHUB_BASE_URL` (default http://localhost:8090/v1), key
`$AXONHUB_API_KEY`, model `--model`, else `$AXONHUB_MODEL`, else the preset's default.

Options (`BackendConfig.options`): bin, asdf_nodejs_version, sandbox, network_access, auth_json, provider,
base_url, provider_env_key, request_max_retries, stream_max_retries (codex's own per-request retries),
skip_git_repo_check, reasoning_effort, extra_args, config_overrides {key: value} (-> `-c`),
env {NAME: value}, api_key_env (copied into CODEX_API_KEY), mcp_startup_timeout_s,
mcp_tool_timeout_s, kill_grace_s, fresh_on_resume_failure (default true), shell_inherit ("core").
"""
from __future__ import annotations

import json
import os
import shutil
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pxc.core.backend import McpServerSpec, TurnRequest, TurnResult, register_backend
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import BackendConfig

from ..common import (AgentPaths, ProcessOutcome, request_state_dir, run_process, secret_env_names,
                      transcript_path)

DEFAULT_ASDF_NODEJS = "25.0.0"

# OpenAI-compatible gateways codex can route through (see the module docstring). `*_env` fields name
# environment variables that override the plain field when set. `request_max_retries` /
# `stream_max_retries` are codex's own per-request retries (its defaults are 4 and 5); a local gateway
# that drops streams or rate-limits under load needs more. Options of the same name override them.
PROVIDER_PRESETS: dict[str, dict[str, Any]] = {
    "axonhub": {"name": "AxonHub", "base_url": "http://localhost:8090/v1", "base_url_env": "AXONHUB_BASE_URL",
                "env_key": "AXONHUB_API_KEY", "model": "gpt-6.1-sol", "model_env": "AXONHUB_MODEL",
                "request_max_retries": 10, "stream_max_retries": 10},
}
PROVIDER_RETRY_KEYS = ("request_max_retries", "stream_max_retries")


@dataclass(frozen=True)
class ModelProvider:
    id: str
    name: str
    base_url: str
    env_key: str
    model: str | None = None
    retries: dict[str, int] = field(default_factory=dict)

    def table(self) -> dict[str, Any]:
        return {"name": self.name, "base_url": self.base_url, "env_key": self.env_key, "wire_api": "responses",
                **self.retries}


def resolve_provider(options: dict[str, Any]) -> ModelProvider | None:
    """The custom model provider the options select, or None for codex's default (OpenAI)."""
    spec = options.get("provider")
    if not spec:
        return None
    if isinstance(spec, str):
        if spec not in PROVIDER_PRESETS:
            raise ValueError(f"unknown codex provider {spec!r}; presets: {sorted(PROVIDER_PRESETS)}")
        preset: dict[str, Any] = {"id": spec, **PROVIDER_PRESETS[spec]}
    else:
        preset = dict(spec)

    def pick(key: str) -> Any:
        env_name = preset.get(f"{key}_env")
        return (os.environ.get(env_name) if env_name else None) or preset.get(key)

    provider_id = str(preset.get("id") or "custom")
    base_url = options.get("base_url") or pick("base_url")
    env_key = options.get("provider_env_key") or preset.get("env_key")
    if not base_url or not env_key:
        raise ValueError(f"codex provider {provider_id!r} needs base_url and env_key")
    retries = {key: int(options.get(key, preset.get(key)))
               for key in PROVIDER_RETRY_KEYS if options.get(key, preset.get(key)) is not None}
    return ModelProvider(id=provider_id, name=str(preset.get("name") or provider_id), base_url=str(base_url),
                         env_key=str(env_key), model=pick("model"), retries=retries)
ASDF_SHIM = Path.home() / ".asdf" / "shims" / "codex"


# --- TOML (just enough for config.toml) ------------------------------------------------------

def toml_value(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        return repr(value)
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)  # JSON string escapes are valid TOML basic strings
    if isinstance(value, Path):
        return json.dumps(str(value), ensure_ascii=False)
    if isinstance(value, (list, tuple)):
        return "[" + ", ".join(toml_value(v) for v in value) + "]"
    if isinstance(value, dict):
        return "{ " + ", ".join(f"{toml_key(k)} = {toml_value(v)}" for k, v in value.items()) + " }"
    raise TypeError(f"cannot render {type(value).__name__} as TOML")


def toml_key(key: str) -> str:
    return key if key.replace("_", "").replace("-", "").isalnum() else json.dumps(key)


def render_toml(data: dict[str, Any]) -> str:
    """Scalars first, then tables (nested dicts whose values are dicts become [a.b] headers)."""
    lines: list[str] = []

    def emit(table: dict[str, Any], prefix: list[str]) -> None:
        scalars = {k: v for k, v in table.items() if not _is_table(v)}
        tables = {k: v for k, v in table.items() if _is_table(v)}
        if prefix and (scalars or not tables):
            lines.append("")
            lines.append("[" + ".".join(toml_key(p) for p in prefix) + "]")
        for key, value in scalars.items():
            if value is not None:
                lines.append(f"{toml_key(key)} = {toml_value(value)}")
        for key, value in tables.items():
            emit(value, [*prefix, key])

    emit(data, [])
    return "\n".join(lines).lstrip("\n") + "\n"


def _is_table(value: Any) -> bool:
    # A dict is a table unless it is a small leaf map like `env` (rendered inline).
    return isinstance(value, dict) and not getattr(value, "_inline", False)


class InlineTable(dict):
    _inline = True


# --- JSONL parsing ---------------------------------------------------------------------------

@dataclass
class CodexRun:
    thread_id: str | None = None
    messages: list[str] = field(default_factory=list)
    usage: dict[str, int] = field(default_factory=dict)
    fatal: list[str] = field(default_factory=list)  # turn.failed / error events
    warnings: list[str] = field(default_factory=list)  # non-fatal error items
    tool_calls: list[dict[str, Any]] = field(default_factory=list)
    turns_completed: int = 0
    events: int = 0

    @property
    def final_text(self) -> str:
        return self.messages[-1] if self.messages else ""

    def feed(self, line: str) -> None:
        line = line.strip()
        if not line.startswith("{"):
            return
        try:
            event = json.loads(line)
        except json.JSONDecodeError:
            return
        if not isinstance(event, dict):
            return
        self.events += 1
        if isinstance(event.get("msg"), dict):  # legacy `{"id":..., "msg": {...}}` stream
            self._legacy(event["msg"])
            return
        kind = str(event.get("type", ""))
        if kind in ("thread.started", "session.created", "session.started"):
            self.thread_id = str(event.get("thread_id") or event.get("session_id") or event.get("id")
                                 or self.thread_id or "") or None
        elif kind == "turn.completed":
            self.turns_completed += 1
            self._add_usage(event.get("usage"))
        elif kind == "turn.failed":
            error = event.get("error")
            self.fatal.append(_message(error) or "turn failed")
        elif kind == "error":
            self.fatal.append(_message(event) or "error")
        elif kind in ("item.completed", "item.updated", "item.started"):
            item = event.get("item")
            self._item(kind, item if isinstance(item, dict) else {})

    def _item(self, kind: str, item: dict[str, Any]) -> None:
        item_type = str(item.get("type") or item.get("item_type") or "")
        if kind != "item.completed":
            return
        if item_type in ("agent_message", "assistant_message"):
            text = item.get("text")
            if text is None and isinstance(item.get("content"), list):
                text = "".join(str(c.get("text", "")) for c in item["content"] if isinstance(c, dict))
            if text:
                self.messages.append(str(text))
        elif item_type == "error":
            self.warnings.append(_message(item) or "error item")
        elif item_type == "mcp_tool_call":
            error = item.get("error")
            self.tool_calls.append({"server": item.get("server"), "tool": item.get("tool"),
                                    "status": item.get("status"),
                                    "error": _message(error) if error else None})

    def _legacy(self, msg: dict[str, Any]) -> None:
        kind = msg.get("type")
        if kind == "session_configured":
            self.thread_id = str(msg.get("session_id") or msg.get("thread_id") or "") or self.thread_id
        elif kind == "agent_message" and msg.get("message"):
            self.messages.append(str(msg["message"]))
        elif kind == "task_complete":
            self.turns_completed += 1
            if msg.get("last_agent_message") and (not self.messages
                                                  or self.messages[-1] != msg["last_agent_message"]):
                self.messages.append(str(msg["last_agent_message"]))
        elif kind == "token_count":
            info = msg.get("info") or {}
            self._add_usage(info.get("last_token_usage") or msg)
        elif kind in ("error", "stream_error"):
            self.fatal.append(str(msg.get("message") or kind))

    def _add_usage(self, usage: Any) -> None:
        if not isinstance(usage, dict):
            return
        for key, value in usage.items():
            if isinstance(value, (int, float)) and not isinstance(value, bool):
                self.usage[key] = self.usage.get(key, 0) + int(value)


def _message(obj: Any) -> str:
    if isinstance(obj, dict):
        return str(obj.get("message") or obj.get("error") or json.dumps(obj))
    return str(obj) if obj else ""


def parse_codex_jsonl(lines: str | list[str]) -> CodexRun:
    run = CodexRun()
    for line in (lines.splitlines() if isinstance(lines, str) else lines):
        run.feed(line)
    return run


# --- backend ---------------------------------------------------------------------------------

def resolve_codex_bin(options: dict[str, Any]) -> str:
    if options.get("bin"):
        return str(options["bin"])
    if os.environ.get("PXC_CODEX_BIN"):
        return os.environ["PXC_CODEX_BIN"]
    if ASDF_SHIM.exists():
        return str(ASDF_SHIM)
    return shutil.which("codex") or "codex"


def local_auth_json(options: dict[str, Any]) -> Path | None:
    """The local Codex login to seed agent homes from (see the module docstring), if any."""
    if "auth_json" in options:
        configured = options["auth_json"]
        return Path(str(configured)).expanduser() if configured else None
    if "PXC_CODEX_AUTH_JSON" in os.environ:
        value = os.environ["PXC_CODEX_AUTH_JSON"]
        return Path(value).expanduser() if value else None
    if os.environ.get("CODEX_HOME"):
        candidate = Path(os.environ["CODEX_HOME"]).expanduser() / "auth.json"
        if candidate.is_file():
            return candidate
    return Path.home() / ".codex" / "auth.json"


def seed_auth(home: Path, source: Path | None) -> bool:
    """Copy `source` to `home/auth.json` if the agent has none or `source` is newer. True if copied."""
    if source is None or not source.is_file():
        return False
    destination = home / "auth.json"
    try:
        if source.resolve() == destination.resolve():
            return False
        if destination.is_file() and destination.stat().st_mtime >= source.stat().st_mtime:
            return False
    except OSError:
        return False
    home.mkdir(parents=True, exist_ok=True)
    tmp = destination.with_suffix(".json.tmp")
    shutil.copyfile(source, tmp)
    os.chmod(tmp, 0o600)
    os.replace(tmp, destination)
    return True


def build_codex_config(*, gateway: McpServerSpec | None, forward_env: list[str], workspace: Path,
                       writable_roots: list[Path], model: str | None = None,
                       options: dict[str, Any] | None = None, secret_env: Iterable[str] = ()) -> dict[str, Any]:
    """The per-agent config.toml. Gateway env values are never written: their names go to
    `env_vars` (codex forwards them from its own environment, see `CodexBackend.build_env`) and to
    the shell exclude list, and the shell inherits only the core variables."""
    options = options or {}
    gateway_names = sorted(gateway.env) if gateway is not None else []
    hidden = sorted(set(gateway_names) | set(secret_env))
    config: dict[str, Any] = {
        "approval_policy": "never",
        "sandbox_mode": options.get("sandbox", "workspace-write"),
        "project_root_markers": [],
        "cli_auth_credentials_store": "file",
        "check_for_update_on_startup": False,
    }
    if model:
        config["model"] = model
    if (provider := resolve_provider(options)) is not None:
        config["model_provider"] = provider.id
        config["model_providers"] = {provider.id: provider.table()}
    if options.get("reasoning_effort"):
        config["model_reasoning_effort"] = options["reasoning_effort"]
    config["sandbox_workspace_write"] = {
        "writable_roots": [str(p) for p in writable_roots],
        "network_access": bool(options.get("network_access", False)),
    }
    config["shell_environment_policy"] = {
        "inherit": options.get("shell_inherit", "core"),
        "ignore_default_excludes": False,  # keep codex's own *KEY*/*SECRET*/*TOKEN* excludes
        "exclude": hidden,
        "set": {"PXC_NO_DOTENV": "1"},
    }
    config["projects"] = {str(workspace): {"trust_level": "trusted"}}
    if gateway is not None:
        server: dict[str, Any]
        if gateway.transport == "stdio":
            server = {"command": gateway.command, "args": list(gateway.args),
                      "env_vars": sorted(set(forward_env) | set(gateway_names))}
        else:
            server = {"url": gateway.url}
            if gateway.bearer_token_env_var:
                server["bearer_token_env_var"] = gateway.bearer_token_env_var
            if gateway.headers:
                server["http_headers"] = InlineTable(gateway.headers)
        server.update({
            "startup_timeout_sec": float(options.get("mcp_startup_timeout_s", 60)),
            "tool_timeout_sec": float(options.get("mcp_tool_timeout_s", 4 * 3600)),
            "default_tools_approval_mode": "approve",
            "required": True,
        })
        config["mcp_servers"] = {gateway.name: server}
    return config


def write_codex_config(home: Path, config: dict[str, Any]) -> Path:
    home.mkdir(parents=True, exist_ok=True)
    os.chmod(home, 0o700)
    path = home / "config.toml"
    text = "# Generated by pxc.agents (codex backend); rewritten before every turn.\n" + render_toml(config)
    tmp = path.with_suffix(".toml.tmp")
    tmp.write_text(text)
    os.replace(tmp, path)
    return path


@register_backend("codex")
class CodexBackend:
    name = "codex"

    def __init__(self, config: BackendConfig, clock: Clock | None = None):
        self.config, self.options = config, dict(config.options)
        self.clock = clock or SystemClock()

    # pieces exposed for tests -------------------------------------------------------------
    def codex_home(self, request: TurnRequest) -> Path:
        return AgentPaths(request_state_dir(request)).codex_home

    def model(self, request: TurnRequest) -> str | None:
        if request.model or self.config.model:
            return request.model or self.config.model
        provider = resolve_provider(self.options)
        return provider.model if provider else None

    def writable_roots(self, request: TurnRequest) -> list[Path]:
        return [Path(p) for p in request.extra.get("writable_dirs", []) if Path(p).is_dir()]

    def prepare_home(self, request: TurnRequest) -> Path:
        home = self.codex_home(request)
        gateway = request.mcp_servers[0] if request.mcp_servers else None
        config = build_codex_config(gateway=gateway, forward_env=list(request.extra.get("forward_env", [])),
                                    workspace=Path(request.workspace).resolve(),
                                    writable_roots=self.writable_roots(request), model=self.model(request),
                                    options=self.options, secret_env=secret_env_names(request))
        write_codex_config(home, config)
        key_env = self.options.get("api_key_env")
        if resolve_provider(self.options) is None and not (key_env and os.environ.get(key_env)):
            seed_auth(home, local_auth_json(self.options))
        return home

    def build_command(self, request: TurnRequest, resume_id: str | None) -> list[str]:
        cmd = [resolve_codex_bin(self.options), "exec"]
        if resume_id:
            cmd += ["resume", "--json"]
        else:
            cmd += ["--json", "-C", str(Path(request.workspace).resolve())]
            for root in self.writable_roots(request):
                cmd += ["--add-dir", str(root)]
            cmd += ["-s", str(self.options.get("sandbox", "workspace-write"))]
        if self.options.get("skip_git_repo_check", True):
            cmd.append("--skip-git-repo-check")
        if model := self.model(request):
            cmd += ["-m", model]
        for key, value in dict(self.options.get("config_overrides", {})).items():
            cmd += ["-c", f"{key}={toml_value(value)}"]
        cmd += [str(a) for a in self.options.get("extra_args", [])]
        if resume_id:
            cmd.append(resume_id)
        cmd.append("-")  # prompt on stdin
        return cmd

    def build_env(self, request: TurnRequest, home: Path) -> dict[str, str]:
        """Codex's own environment. Exchange tokens are removed, then exactly the gateway spec's env
        is added back so codex can forward it (`env_vars`) to the gateway; the model's shell gets
        neither (`shell_environment_policy`)."""
        secrets = set(secret_env_names(request))
        env = {k: v for k, v in os.environ.items() if k not in secrets}
        env.setdefault("ASDF_NODEJS_VERSION", str(self.options.get("asdf_nodejs_version", DEFAULT_ASDF_NODEJS)))
        env["CODEX_HOME"] = str(home)
        if (key_env := self.options.get("api_key_env")) and os.environ.get(key_env):
            env["CODEX_API_KEY"] = os.environ[key_env]
        env.update({k: str(v) for k, v in dict(self.options.get("env", {})).items()})
        for spec in request.mcp_servers:
            env.update(spec.env)
        return env

    def build_prompt(self, request: TurnRequest, fresh: bool, note: str | None = None) -> str:
        prompt = request.prompt
        system = request.extra.get("system_prompt")
        if fresh and system:
            prompt = f"{system.strip()}\n\n---\n\n{prompt}"
        if note:
            prompt = f"{note}\n\n{prompt}"
        return prompt

    def check_provider_key(self) -> str | None:
        """An error message if the selected provider's key is missing from the environment."""
        provider = resolve_provider(self.options)
        if provider is not None and not os.environ.get(provider.env_key):
            return f"{provider.env_key} is not set (needed by the codex provider {provider.id!r} at {provider.base_url})"
        return None

    # the turn ------------------------------------------------------------------------------
    async def run_turn(self, request: TurnRequest) -> TurnResult:
        try:
            missing = self.check_provider_key()
        except ValueError as error:
            missing = str(error)
        if missing:
            return TurnResult(ok=False, session_id=request.resume_session_id, final_text="", error=missing)
        home = self.prepare_home(request)
        resume_id = request.resume_session_id
        run, outcome, path = await self._attempt(request, home, resume_id,
                                                 self.build_prompt(request, fresh=not resume_id))
        if resume_id and not run.thread_id and outcome.returncode not in (0, None) and not outcome.timed_out \
                and self.options.get("fresh_on_resume_failure", True):
            note = (f"(Your previous session {resume_id} could not be resumed; this is a fresh session. "
                    "Re-read the negotiation before acting.)")
            run, outcome, path = await self._attempt(request, home, None,
                                                     self.build_prompt(request, fresh=True, note=note))
        return self._result(run, outcome, path, fallback_session=resume_id)

    async def _attempt(self, request: TurnRequest, home: Path, resume_id: str | None,
                       prompt: str) -> tuple[CodexRun, ProcessOutcome, Path]:
        cmd = self.build_command(request, resume_id)
        path = transcript_path(request_state_dir(request), request.session_key, self.name, clock=self.clock)
        run = CodexRun()
        with path.open("w") as transcript:
            transcript.write(json.dumps({"pxc": "turn", "backend": self.name, "cmd": cmd[:-1],
                                         "resume": resume_id, "prompt": prompt}) + "\n")

            def on_line(line: str) -> None:
                transcript.write(line + "\n")
                transcript.flush()
                run.feed(line)

            try:
                outcome = await run_process(cmd, cwd=Path(request.workspace).resolve(),
                                            env=self.build_env(request, home), stdin_text=prompt,
                                            timeout_s=request.timeout_s or self.config.timeout_s,
                                            on_line=on_line,
                                            kill_grace_s=float(self.options.get("kill_grace_s", 10)))
            except FileNotFoundError as error:
                outcome = ProcessOutcome(returncode=None, timed_out=False, stderr=f"codex not found: {error}")
            if outcome.stderr:
                path.with_suffix(".stderr.txt").write_text(outcome.stderr)
        return run, outcome, path

    def _result(self, run: CodexRun, outcome: ProcessOutcome, path: Path,
                fallback_session: str | None) -> TurnResult:
        errors = list(run.fatal)
        if outcome.timed_out:
            errors.append("timeout: codex turn exceeded its time limit and was killed")
        elif outcome.returncode != 0:
            tail = outcome.stderr.strip().splitlines()[-5:]
            errors.append(f"codex exited with {outcome.returncode}" + (": " + " | ".join(tail) if tail else ""))
        usage: dict[str, Any] = dict(run.usage)
        if run.tool_calls:
            usage["mcp_tool_calls"] = len(run.tool_calls)
        if run.warnings:
            usage["warnings"] = run.warnings[-5:]
        return TurnResult(ok=not errors, session_id=run.thread_id or fallback_session,
                          final_text=run.final_text, transcript_path=str(path), usage=usage,
                          error="; ".join(errors) or None)


@register_backend("axonhub")
class AxonHubBackend(CodexBackend):
    """`codex` routed through a local AxonHub gateway (`provider = "axonhub"` unless overridden)."""
    name = "axonhub"

    def __init__(self, config: BackendConfig, clock: Clock | None = None):
        super().__init__(config, clock)
        self.options.setdefault("provider", "axonhub")
