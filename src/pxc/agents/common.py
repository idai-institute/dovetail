"""Helpers shared by the backends and the runner.

Per-agent state layout (everything below `AgentConfig.state_dir`, i.e. `state/<agent>/`):

    workspace/      cwd of every turn: AGENTS.md, CLAUDE.md, skills, `dovetail`, `mine`
    transcripts/    one file per backend turn, grouped by session key
    codex/          CODEX_HOME for the codex backend (config.toml, auth.json, sessions)
    claude/         CLAUDE_CONFIG_DIR for the claude backend (settings.json, sessions)
    runner.db       runner cursors, session ids, pending events, turn log
    runner.lock     held while a runner is active (one runner per agent)

`TurnRequest.extra` keys the runner fills and the backends read (all optional for backends):

    config_path     agent TOML path (the gateway is launched with `--config <config_path>`)
    config_dir      directory of that TOML (relative backend paths resolve against it)
    agent_id, party_role ("client"|"provider"), state_dir
    exchange_id, neg_id, event_kind (latest triggering event kind, or "kickoff"), event_kinds
    writable_dirs   extra writable directories (the resolved `mine` target)
    forward_env     names of non-secret environment variables the gateway process must receive
    secret_env      names of the exchange-token variables: only the gateway may see them (their
                    values are in the gateway McpServerSpec.env); backends strip them from the model
    system_prompt   role prompt (Claude: appended system prompt; Codex: prefixed to a new session)
    + anything else (task, provider, ...) which the scripted backend can substitute as ${var}
"""
from __future__ import annotations

import asyncio
import contextlib
import os
import re
import secrets
import signal
import sys
from collections.abc import Awaitable, Callable, Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from pxc.core.backend import McpServerSpec, TurnRequest
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import AgentConfig, dovetail_workspace, executor_token_env, library_token_env
from pxc.core.lean_api import Area, relative_dir

GATEWAY_SERVER_NAME = "gateway"
STREAM_LIMIT = 64 * 1024 * 1024  # JSONL lines can carry whole packages (<= 1 MiB) and tool output
STDERR_CAP = 2 * 1024 * 1024
# Environment variables forwarded to the gateway process besides the exchange token variables:
# our own settings and model-provider credentials (the gateway may run a `lean_author` backend).
FORWARD_PREFIXES = ("PXC_",)
FORWARD_SUFFIXES = ("_API_KEY", "_BASE_URL")
# The Lean runner goes through Dovetail's resource limiter (`systemd-run --user`), which needs the user
# session bus; codex starts MCP servers with a minimal environment, so these must be forwarded by name.
FORWARD_EXACT = ("ASDF_NODEJS_VERSION", "DBUS_SESSION_BUS_ADDRESS", "XDG_RUNTIME_DIR", "ELAN_HOME")


@dataclass(frozen=True)
class AgentPaths:
    state_dir: Path

    @property
    def workspace(self) -> Path:
        return self.state_dir / "workspace"

    @property
    def transcripts(self) -> Path:
        return self.state_dir / "transcripts"

    @property
    def codex_home(self) -> Path:
        return self.state_dir / "codex"

    @property
    def claude_config(self) -> Path:
        return self.state_dir / "claude"

    @property
    def runner_db(self) -> Path:
        return self.state_dir / "runner.db"

    @property
    def runner_lock(self) -> Path:
        return self.state_dir / "runner.lock"


def mine_area(role: Literal["client", "provider"] | str) -> Area:
    return "Candidates" if role == "provider" else "Requests"


def mine_target(config: AgentConfig) -> Path:
    """`<dovetail workspace>/Dovetail/Exchange/{Candidates|Requests}/<agent>`."""
    return dovetail_workspace() / relative_dir(config.agent_id, mine_area(config.role))


def token_env_names(config: AgentConfig) -> list[str]:
    """The variables holding this party's exchange and executor bearer tokens. They must reach ONLY the gateway:
    with a token the model could act as its own human (e.g. `pxc review approve`)."""
    names = {endpoint.token_env for endpoint in config.exchanges}
    names |= {executor_token_env(config.agent_id, ref.executor_id) for ref in config.executors}
    names.add(library_token_env(config.agent_id))
    return sorted(names)


def gateway_env(config: AgentConfig, environ: Mapping[str, str] | None = None) -> dict[str, str]:
    """Secret values the gateway process needs: the exchange tokens that are set."""
    env: Mapping[str, str] = os.environ if environ is None else environ
    return {name: env[name] for name in token_env_names(config) if env.get(name)}


def forward_env_names(config: AgentConfig, extra: Iterable[str] = (),
                      environ: Mapping[str, str] | None = None) -> list[str]:
    """Non-token variables the gateway also needs (our settings, model credentials for its
    `lean_author` backend), restricted to those set. Exchange tokens are never listed here: they
    travel only in the gateway spec's `env` (see `gateway_env`)."""
    env: Mapping[str, str] = os.environ if environ is None else environ
    names = set(extra)
    for key in env:
        if key.startswith(FORWARD_PREFIXES) or key.endswith(FORWARD_SUFFIXES) or key in FORWARD_EXACT:
            names.add(key)
    tokens = set(token_env_names(config))
    return sorted(name for name in names if name in env and name not in tokens)


def gateway_spec(config_path: str | Path, *, python: str | None = None, env: dict[str, str] | None = None,
                 extra_args: Iterable[str] = ()) -> McpServerSpec:
    """The party gateway as one stdio MCP server: `python -m pxc.gateway --config <path> [extra]`
    (e.g. `extra_args=["--fake-lean"]` for demos without Lean).

    `env` is for the gateway process only; the runner puts the exchange tokens here
    (`gateway_env`). Backends must deliver it to the gateway without exposing it to the model's
    shell or tools, on disk or on a command line."""
    path = str(Path(config_path).resolve())
    return McpServerSpec(name=GATEWAY_SERVER_NAME, transport="stdio", command=python or sys.executable,
                         args=["-m", "pxc.gateway", "--config", path, *map(str, extra_args)],
                         env={"PXC_AGENT_CONFIG": path, **(env or {})})


def secret_env_names(request: TurnRequest, environ: Mapping[str, str] | None = None) -> list[str]:
    """Variables the model must never see: the declared `secret_env`, every gateway spec env key
    (except the config path), and, defensively, any `PXC_*TOKEN*` variable in our environment
    (covers backends started by the gateway itself, e.g. for `delegate_authoring`)."""
    env: Mapping[str, str] = os.environ if environ is None else environ
    names = set(request.extra.get("secret_env", []))
    for spec in request.mcp_servers:
        names |= {k for k in spec.env if k != "PXC_AGENT_CONFIG"}
    names |= {k for k in env if k.startswith("PXC_") and "TOKEN" in k.upper()}
    return sorted(names)


def request_state_dir(request: TurnRequest) -> Path:
    state = request.extra.get("state_dir")
    return Path(state) if state else Path(request.workspace).resolve().parent


def safe_name(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", text).strip("_") or "session"


def transcript_path(state_dir: Path, session_key: str, backend: str, suffix: str = ".jsonl",
                    clock: Clock | None = None) -> Path:
    stamp = (clock or SystemClock()).now().strftime("%Y%m%dT%H%M%SZ")
    directory = AgentPaths(state_dir).transcripts / safe_name(session_key)
    directory.mkdir(parents=True, exist_ok=True)
    return directory / f"{stamp}-{backend}-{secrets.token_hex(3)}{suffix}"


# --- subprocess with process-group kill ------------------------------------------------------

@dataclass
class ProcessOutcome:
    returncode: int | None
    timed_out: bool
    stderr: str


async def _kill_group(proc: asyncio.subprocess.Process, grace_s: float) -> None:
    if proc.returncode is not None:
        # Leader exited: best-effort cleanup of anything it left behind in its group.
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(proc.pid, signal.SIGTERM)
        return
    for sig, wait in ((signal.SIGTERM, grace_s), (signal.SIGKILL, 5.0)):
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(proc.pid, sig)
        try:
            await asyncio.wait_for(proc.wait(), wait)
            break
        except TimeoutError:
            continue
    with contextlib.suppress(ProcessLookupError, PermissionError):
        os.killpg(proc.pid, signal.SIGKILL)  # members that ignored SIGTERM had their grace period


async def run_process(cmd: list[str], *, cwd: Path, env: dict[str, str], stdin_text: str | None,
                      timeout_s: float, on_line: Callable[[str], Awaitable[None] | None],
                      kill_grace_s: float = 10.0) -> ProcessOutcome:
    """Run `cmd` in its own session/process group, stream stdout lines to `on_line`, collect stderr.

    On timeout or cancellation the whole process group is terminated (SIGTERM, then SIGKILL), so
    MCP servers and tools spawned by the agent die with it."""
    proc = await asyncio.create_subprocess_exec(
        *cmd, cwd=str(cwd), env=env, start_new_session=True, limit=STREAM_LIMIT,
        stdin=asyncio.subprocess.PIPE if stdin_text is not None else asyncio.subprocess.DEVNULL,
        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
    stderr_chunks: list[bytes] = []

    async def feed() -> None:
        assert proc.stdin is not None
        with contextlib.suppress(BrokenPipeError, ConnectionResetError):
            proc.stdin.write((stdin_text or "").encode())
            await proc.stdin.drain()
        proc.stdin.close()

    async def drain_stderr() -> None:
        assert proc.stderr is not None
        size = 0
        while chunk := await proc.stderr.read(65536):
            if size < STDERR_CAP:
                stderr_chunks.append(chunk)
                size += len(chunk)

    async def read_stdout() -> None:
        assert proc.stdout is not None
        while True:
            try:
                raw = await proc.stdout.readline()
            except ValueError:  # a line longer than STREAM_LIMIT: skip it
                await proc.stdout.read(STREAM_LIMIT)
                continue
            if not raw:
                break
            result = on_line(raw.decode(errors="replace").rstrip("\n"))
            if asyncio.iscoroutine(result):
                await result

    tasks = [asyncio.create_task(drain_stderr()), asyncio.create_task(read_stdout())]
    if stdin_text is not None:
        tasks.append(asyncio.create_task(feed()))
    timed_out = False
    try:
        async with asyncio.timeout(timeout_s):
            await asyncio.gather(*tasks)
            await proc.wait()
    except TimeoutError:
        timed_out = True
    finally:
        await _kill_group(proc, kill_grace_s)
        for task in tasks:
            task.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)
    return ProcessOutcome(returncode=proc.returncode, timed_out=timed_out,
                          stderr=b"".join(stderr_chunks).decode(errors="replace"))
