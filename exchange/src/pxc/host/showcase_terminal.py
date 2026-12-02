"""Bootstrap services and stock Codex terminals; participants drive their own MCP conversation."""
from __future__ import annotations

import asyncio
import contextlib
import os
import re
import shlex
import shutil
import signal
import socket
import subprocess
import sys
import time
from pathlib import Path

from starlette.responses import JSONResponse

from pxc.agents.backends.codex import build_codex_config, local_auth_json, render_toml, seed_auth
from pxc.agents.workspace import sync_skills
from pxc.core.auth import TokenStore
from pxc.core.backend import McpServerSpec
from pxc.core.config import PROJECT_ROOT, load_agent_config
from pxc.core.db import Database
from pxc.core.hosting import Mounted, build_app
from pxc.dovetail.errors import require
from pxc.dovetail.store import atomic_write

from . import showcase_sandbox as sandbox
from .world import CLIENT, PROVIDER, load_executor, load_host, load_secrets

ROLES = {"client": CLIENT, "provider": PROVIDER}


def configure(actions):
    prepare = actions.add_parser("terminals", help="prepare isolated stock Codex workspaces for an initialized showcase")
    prepare.add_argument("--dir", type=Path, required=True)
    prepare.add_argument("--codex", type=Path, help="stock Codex executable (otherwise PXC_CODEX_BIN or PATH)")
    for name, help_text in (("services", "serve exchanges, executor and authenticated gateways without model runners"),
                            ("terminal", "launch one stock interactive Codex participant in Bubblewrap"),
                            ("tmux", "start services and both interactive participants in a detached tmux session")):
        parser = actions.add_parser(name, help=help_text)
        parser.add_argument("--dir", type=Path, required=True)
        if name == "terminal":
            parser.add_argument("role", choices=list(ROLES))
            parser.add_argument("--resume", action="store_true", help="resume this participant's latest Codex conversation")
        if name == "tmux":
            parser.add_argument("--session", default="dovetail-demo")


class GatewayAuth:
    """The stdio gateway assumes one caller; HTTP must reject every other identity before dispatch."""

    def __init__(self, app, tokens: TokenStore, actor: str):
        self.app, self.tokens, self.actor = app, tokens, actor

    async def __call__(self, scope, receive, send):
        if scope["type"] != "http":
            return await self.app(scope, receive, send)
        headers = [value for key, value in scope.get("headers", []) if key.lower() == b"authorization"]
        token = headers[0][7:].decode("ascii", errors="replace").strip() if len(headers) == 1 and headers[0][:7].lower() == b"bearer " else ""
        if not token or self.tokens.lookup(token) != self.actor:
            return await JSONResponse({"error": "participant gateway authentication required"}, status_code=401,
                                      headers={"WWW-Authenticate": "Bearer"})(scope, receive, send)
        return await self.app(scope, receive, send)


def settings(root):
    from .showcase import read
    config = read(root / "terminals.json")
    require(config.get("schema_version") == "dovetail-terminals-v1", "terminal_config_invalid", "Run showcase terminals first.")
    return config


def prompt(role, scenario):
    actor = ROLES[role]
    if role == "client":
        goal = scenario["task"]
        if scenario["mode"] == "library":
            goal += " Execute two runs under the same agreement: queries [[\"name\",\"age\"]], then [[\"age\"]]."
        else:
            goal += " Execute one run with queries [[\"stats\"]]. Author and check a fresh Lean specification and package."
        goal += " Retrieve the actual outputs, check they meet the agreed request, then close the agreement."
    else:
        goal = ("Publish your provider card, then serve alice's request under your configured policy. "
                "For every opened run, call submit_input for your dataset slot with payload omitted, so the gateway "
                "loads your configured private input. This installation serves runs manually; there is no provider runner. "
                "Continue until alice closes the agreement, then report the receipt identifiers.")
    return f"""You are {actor}, the {role} in a live Dovetail demo. {goal}

Read AGENTS.md and the cooperation-protocol skill before acting; read dovetail-lean-author if you author Lean.
First call status and my_policy. Resume existing work if present rather than duplicating negotiations.
Use only gateway MCP tools for every Dovetail interaction. When waiting for a peer, a review, or execution,
call wait_for_update(timeout_s=30), inspect get_negotiation/run_status as appropriate, and continue the task.
Empty polls are normal. Do not finish merely because you are waiting; no runner will wake you.
If the provider is not listed yet, wait and search again. Stop after completion, a terminal failure,
or 30 minutes without progress, and describe evidence and any blocker honestly.
Never invent an output, change policy, approve your own human review, or bypass a verification failure.
"""


def prepare(root, codex=None):
    from .showcase import read, write
    scenario = read(root / "showcase.json")
    require(scenario["backend"] == "codex", "terminal_backend_invalid", "Initialize with --backend codex.")
    target = root / "terminals"
    require(not target.exists(), "terminal_exists", "Terminal state already exists; launch or resume it without overwriting.")
    binary = Path(codex or os.environ.get("PXC_CODEX_BIN") or shutil.which("codex") or "").expanduser().resolve()
    require(binary.is_file() and os.access(binary, os.X_OK), "terminal_codex_missing", "Pass --codex PATH to the installed stock Codex executable.")
    auth = local_auth_json({})
    require(auth is not None and auth.is_file(), "terminal_login_missing", "Run codex login first, or set PXC_CODEX_AUTH_JSON to an existing login file.")
    require(shutil.which("bwrap") is not None, "terminal_sandbox_missing", "Install Bubblewrap first.")
    target.mkdir(mode=0o700)
    tokens = TokenStore(Database(target / "gateway-tokens.db"))
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    for role, actor in ROLES.items():
        home, workspace = target / actor / "codex", target / actor / "workspace"
        home.mkdir(parents=True, mode=0o700)
        workspace.mkdir(mode=0o700)
        seed_auth(home, auth)
        token = tokens.issue(actor)
        atomic_write(target / actor / "gateway.token", token.encode())
        url = f"http://127.0.0.1:{port}/{actor}/mcp"
        gateway = McpServerSpec(name="gateway", transport="http", url=url, bearer_token_env_var=sandbox.TOKEN_ENV)
        config = build_codex_config(gateway=gateway, forward_env=[], workspace=Path("/workspace"), writable_roots=[],
                                    model=scenario["model"], secret_env=[sandbox.TOKEN_ENV])
        atomic_write(home / "config.toml", render_toml(config).encode())
        sync_skills(PROJECT_ROOT / "skills", workspace / ".agents/skills")
        reference = workspace / "dovetail"
        reference.mkdir()
        shutil.copytree(PROJECT_ROOT.parent / "Dovetail", reference / "Dovetail")
        shutil.copytree(PROJECT_ROOT / "lean/Dovetail", reference / "Dovetail", dirs_exist_ok=True)
        shutil.copytree(PROJECT_ROOT.parent / "docs", reference / "docs")
        agent = load_agent_config(root / "agents" / (actor + ".toml"))
        atomic_write(workspace / "AGENTS.md", f"""# Live Dovetail participant: {actor} ({role})

This is an ordinary interactive Codex conversation. Use gateway MCP tools for all Dovetail actions.
Your peer is another live agent. Wait with wait_for_update, then act; there is no event-loop runner.
Keep working until the owner's goal finishes. Skills describe the protocol; these local instructions
override their runner assumptions: runs are manual and you must wait for updates yourself.

Read my_policy for your enforced permissions. Owner instructions: {agent.policy.instructions or ''}
The operator alone decides human reviews. request_human_review asks them; wait for their decision.
Private input is held by the gateway. submit_input with payload omitted loads your own configured slot.

The dovetail directory is a reference snapshot, not the checking tree. Read Lean definitions there.
Use lean_write to submit ALL authored source, lean_compile to check, and fetch_spec to read peer specs.
Local file edits alone never change the checked package. Never run Lean or Lake from the shell.
Do not delegate authoring: you are the author. Do not read credentials or change your Codex config.
""".encode())
        atomic_write(workspace / "PROMPT.md", prompt(role, scenario).encode())
    config = {"schema_version": "dovetail-terminals-v1", "port": port, "codex": str(binary),
              "agent_mode": "stock-interactive-codex", "lean": scenario["lean"],
              "budget": "Interactive sessions have no managed-runner turn cap; the operator can interrupt with Ctrl-C."}
    write(root / "terminals.json", config)
    return {**config, "directory": str(root), "next": ["dovetail", "showcase", "tmux", "--dir", str(root)]}


async def services(root):
    import uvicorn
    from pxc.gateway.server import Gateway, default_library_catalog
    from .app import build_executor_app, build_host, make_lean
    from .showcase import emit

    config = settings(root)
    host_config = load_host(root / "host.toml")
    executor_config = load_executor(root / "executor.toml")
    host = build_host(host_config, run_providers=False)
    executor, _ = build_executor_app(executor_config, workspace=host_config.dovetail_workspace)
    tokens = TokenStore(Database(root / "terminals/gateway-tokens.db"))
    mounts = []
    for actor in ROLES.values():
        load_secrets(root / "secrets" / (actor + ".env"))
        gateway = Gateway(load_agent_config(root / "agents" / (actor + ".toml")),
                          make_lean(host_config.lean, host_config.dovetail_workspace), library_catalog=default_library_catalog())
        mounts.append(Mounted("/" + actor, gateway.mcp, wrap=lambda app, actor=actor: GatewayAuth(app, tokens, actor)))
    gateways = build_app(mounts, allowed_hosts=["127.0.0.1:*", "localhost:*"])
    class Server(uvicorn.Server):
        def capture_signals(self):
            return contextlib.nullcontext()

    servers = [Server(uvicorn.Config(app, host="127.0.0.1", port=port, log_level="warning"))
               for app, port in ((host.app, host_config.port), (executor, executor_config.port), (gateways, config["port"]))]
    emit("services", lean=host_config.lean, agent_mode="stock-interactive-codex", gateway_port=config["port"])
    with termination_event() as stop:
        tasks = [asyncio.create_task(server.serve()) for server in servers]
        stopped = asyncio.create_task(stop.wait())
        try:
            await asyncio.wait([stopped, *tasks], return_when=asyncio.FIRST_COMPLETED)
        finally:
            for server in servers:
                server.should_exit = True
            stopped.cancel()
            await asyncio.gather(stopped, return_exceptions=True)
            await asyncio.gather(*tasks)


@contextlib.contextmanager
def termination_event():
    """One signal owner drains all servers instead of Uvicorn instances replaying the same interrupt."""
    loop, stop = asyncio.get_running_loop(), asyncio.Event()
    previous = {sig: signal.getsignal(sig) for sig in (signal.SIGINT, signal.SIGTERM)}
    try:
        for sig in previous:
            loop.add_signal_handler(sig, stop.set)
        yield stop
    finally:
        for sig, handler in previous.items():
            loop.remove_signal_handler(sig)
            signal.signal(sig, handler)


def terminal(root, role, resume=False):
    config = settings(root)
    deadline = time.monotonic() + 30
    while True:
        try:
            with socket.create_connection(("127.0.0.1", config["port"]), timeout=1):
                break
        except OSError:
            require(time.monotonic() < deadline, "terminal_services_unavailable", "Start showcase services before launching participants.")
            time.sleep(0.2)
    actor = ROLES[role]
    state = root / "terminals" / actor
    workspace = state / "workspace"
    arguments = ["--no-daemon", "--no-alt-screen", "-C", "/workspace"]
    arguments += ["resume", "--last"] if resume else [(workspace / "PROMPT.md").read_text()]
    argv = sandbox.command(Path(config["codex"]), workspace, state / "codex", arguments)
    env = sandbox.environment((state / "gateway.token").read_text())
    os.execvpe(argv[0], argv, env)


def tmux(root, session):
    settings(root)
    require(bool(re.fullmatch(r"[A-Za-z0-9_-]+", session)), "terminal_session_invalid", "Use a session name containing letters, digits, underscores or hyphens.")
    require(shutil.which("tmux") is not None, "terminal_tmux_missing", "Install tmux, or launch services and terminal commands separately.")
    present = subprocess.run(["tmux", "has-session", "-t", "=" + session], capture_output=True)
    require(present.returncode != 0, "terminal_session_exists", "That tmux session already exists; attach to it or choose another name.")
    base = [sys.executable, "-m", "pxc.dovetail.cli", "showcase"]
    environment = ["env", f"PATH={os.environ.get('PATH', os.defpath)}", f"PYTHONPATH={PROJECT_ROOT / 'src'}", "PXC_NO_DOTENV=1"]
    subprocess.run(["tmux", "new-session", "-d", "-s", session, "-n", "services", "-x", "180", "-y", "50",
                    shlex.join([*environment, *base, "services", "--dir", str(root)])], check=True)
    for role in ("provider", "client"):
        subprocess.run(["tmux", "new-window", "-t", session, "-n", role,
                        shlex.join([*environment, *base, "terminal", role, "--dir", str(root)])], check=True)
    return {"session": session, "attach": ["tmux", "attach-session", "-t", session],
            "review": [*base, "review", "list", "--dir", str(root)],
            "stop": ["tmux", "kill-session", "-t", session]}


def dispatch(args):
    root = args.dir.resolve()
    if args.showcase_action == "terminals":
        return prepare(root, args.codex)
    if args.showcase_action == "terminal":
        return terminal(root, args.role, args.resume)
    if args.showcase_action == "tmux":
        return tmux(root, args.session)
    with contextlib.suppress(KeyboardInterrupt):
        asyncio.run(services(root))
    return {"state": "services-stopped"}
