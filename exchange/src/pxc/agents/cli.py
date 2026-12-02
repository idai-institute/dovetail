"""`pxc agent ...` subcommands.

    pxc agent run --config agents/alice.toml [--once] [--timeout S]
    pxc agent ask --config agents/alice.toml --provider bob --task "..." [--title T] [--exchange X]
                  [--respond-days D] [--queue-only]
    pxc agent workspace --config agents/alice.toml
    pxc agent token --config agents/alice.toml [--out agents/alice.env]
    pxc agent join https://host [--name client] [--dir .]
    pxc agent call --config client.toml [TOOL [key=value ...]]
    pxc agent codex-login --config agents/alice.toml [--auth-json PATH | --api-key-env OPENAI_API_KEY]
    pxc agent backends
"""
from __future__ import annotations

import argparse
import asyncio
import dataclasses
import json
import logging
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

from pxc.core.auth import new_open_token
from pxc.core.config import AgentConfig, executor_token_env, load_agent_config, load_env
from pxc.core.models import check_agent_id

from .backends import load_backend_plugins
from .backends.codex import DEFAULT_ASDF_NODEJS, build_codex_config, resolve_codex_bin, write_codex_config
from .common import AgentPaths, forward_env_names, gateway_env, gateway_spec, mine_target, token_env_names
from .runner import AgentRunner, RunnerBusy
from .workspace import prepare_workspace


def register(subparsers: argparse._SubParsersAction) -> None:
    agent = subparsers.add_parser("agent", help="run and manage negotiating agents")
    sub = agent.add_subparsers(dest="agent_command", required=True)

    run = sub.add_parser("run", help="wake the negotiator on exchange events (forever, or --once)")
    run.add_argument("--config", required=True)
    run.add_argument("--once", action="store_true", help="poll once, run due turns, exit")
    run.add_argument("--timeout", type=float, default=0, help="long-poll seconds for --once (default 0)")
    run.set_defaults(func=cmd_run)

    ask = sub.add_parser("ask", help="give a client a task: kickoff turn that poses it to a provider")
    ask.add_argument("--config", required=True)
    ask.add_argument("--provider", required=True)
    ask.add_argument("--task", required=True, help="the task in English (or @file to read it)")
    ask.add_argument("--title")
    ask.add_argument("--exchange", help="exchange id (default: preferred, else first configured)")
    ask.add_argument("--respond-days", type=float)
    ask.add_argument("--queue-only", action="store_true", help="queue for the running runner")
    ask.set_defaults(func=cmd_ask)

    workspace = sub.add_parser("workspace", help="create/refresh the agent workspace and print it")
    workspace.add_argument("--config", required=True)
    workspace.set_defaults(func=cmd_workspace)

    token = sub.add_parser("token", help="make this agent's token for servers with open registration (one for all)")
    token.add_argument("--config", required=True)
    token.add_argument("--out", help="env file to write (default: next to the config, <name>.env); never overwritten")
    token.set_defaults(func=cmd_token)

    join = sub.add_parser("join", help="set up a no-Lean client for a public host (open registration)")
    join.add_argument("url", help="the host's base URL, e.g. https://idai.tail73d307.ts.net")
    join.add_argument("--name", default="client",
                      help="agent id (default: client, the demo's shared user); lowercase letters, digits, _")
    join.add_argument("--dir", default=".", help="where to write <name>.toml and <name>.env (default: here)")
    join.add_argument("--exchange-id", default="exchange-x")
    join.add_argument("--executor-id", default="exec1")
    join.add_argument("--library-id", default="pxc-library")
    join.set_defaults(func=cmd_join)

    call = sub.add_parser("call", help="call one gateway tool yourself (negotiate by hand); no TOOL lists them")
    call.add_argument("--config", required=True)
    call.add_argument("tool", nargs="?")
    call.add_argument("args", nargs="*", metavar="key=value", help="tool arguments; values are JSON when they parse")
    call.set_defaults(func=cmd_call)

    login = sub.add_parser("codex-login", help="store Codex credentials in the agent's own CODEX_HOME")
    login.add_argument("--config", required=True)
    login.add_argument("--auth-json", help="copy this auth.json instead of logging in with an API key")
    login.add_argument("--api-key-env", default="OPENAI_API_KEY",
                       help="environment variable holding the API key (default OPENAI_API_KEY)")
    login.set_defaults(func=cmd_codex_login)

    backends = sub.add_parser("backends", help="list registered agent backends")
    backends.set_defaults(func=cmd_backends)


def _load(path: str) -> AgentConfig:
    """The agent config, with the tokens `pxc agent token` / `join` wrote next to it (`<config>.env`)
    loaded into the environment (never over variables already set)."""
    logging.basicConfig(level=os.environ.get("PXC_LOG_LEVEL", "INFO"),
                        format="%(asctime)s %(levelname)s %(name)s: %(message)s")
    load_env(Path(path).with_suffix(".env"))
    return load_agent_config(path)


def _print_record(record: Any) -> None:
    print(json.dumps(dataclasses.asdict(record), default=str))


def cmd_run(args: argparse.Namespace) -> int:
    config = _load(args.config)
    runner = AgentRunner(config, args.config)

    async def main() -> int:
        with runner.lock():
            if args.once:
                records = await runner.run_once(timeout_s=args.timeout)
                for record in records:
                    _print_record(record)
                return 0 if all(r.ok for r in records) else 1
            await runner.run_forever()
            return 0

    try:
        return asyncio.run(main())
    except RunnerBusy as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        return 130


def cmd_ask(args: argparse.Namespace) -> int:
    config = _load(args.config)
    task = Path(args.task[1:]).read_text() if args.task.startswith("@") else args.task
    runner = AgentRunner(config, args.config)
    task_id = runner.queue_task(args.provider, task, exchange_id=args.exchange, title=args.title,
                                respond_days=args.respond_days)
    print(json.dumps({"queued": task_id, "provider": args.provider}))
    if args.queue_only:
        return 0

    async def main() -> int:
        with runner.lock():
            records = await runner.run_kickoffs()
        for record in records:
            _print_record(record)
        row = runner.task(task_id) or {}
        print(json.dumps({"task_id": task_id, "status": row.get("status"), "neg_ids": row.get("neg_ids")}))
        return 0 if row.get("status") == "posed" else 1

    try:
        return asyncio.run(main())
    except RunnerBusy:
        print(json.dumps({"task_id": task_id, "status": "queued",
                          "note": "a runner is active for this agent; it will run the kickoff"}))
        return 0


def cmd_workspace(args: argparse.Namespace) -> int:
    config = _load(args.config)
    workspace = prepare_workspace(config)
    print(json.dumps({"workspace": str(workspace), "mine": str(mine_target(config)),
                      "agents_md": str(workspace / "AGENTS.md")}))
    return 0


def cmd_token(args: argparse.Namespace) -> int:
    config = load_agent_config(args.config)
    out = Path(args.out) if args.out else Path(args.config).with_suffix(".env")
    if out.exists():
        print(f"error: {out} exists; your agent is already registered with the token in it", file=sys.stderr)
        return 2
    token = new_open_token(config.agent_id)
    names = sorted({e.token_env for e in config.exchanges}
                   | {executor_token_env(config.agent_id, ref.executor_id) for ref in config.executors})
    out.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(out, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w") as handle:
        handle.write("".join(f"{name}={token}\n" for name in names))
    print(json.dumps({"env_file": str(out), "variables": names,
                      "note": f"pxc agent ask/run load it from next to the config; the first call registers "
                              f"{config.agent_id}"}))
    return 0


def join_toml(url: str, name: str, exchange_id: str, executor_id: str, library_id: str) -> str:
    """A no-Lean client config that reaches `url` only (exchange, library and executor under it). Its
    negotiator (for `pxc agent run`) is Claude; by hand (`pxc agent call`) or in Claude Code it is unused."""
    base = url.rstrip("/")
    token_env = f"PXC_TOKEN_{name.upper()}_{exchange_id.upper().replace('-', '_')}"
    return (f'agent_id = "{name}"\nrole = "client"\nlean = "none"\nstate_dir = "state/{name}"\n'
            f'library_url = "{base}/library/mcp"\npoll_timeout_s = 20\n\n'
            f'[[exchanges]]\nexchange_id = "{exchange_id}"\nurl = "{base}/exchange/mcp"\ntoken_env = "{token_env}"\n\n'
            f'[[executors]]\nexecutor_id = "{executor_id}"\nurl = "{base}/executor/mcp"\n\n'
            f'[policy]\nagent_id = "{name}"\ntrusted_libraries = ["{library_id}"]\n'
            f'trusted_executors = ["{executor_id}"]\npreferred_exchanges = ["{exchange_id}"]\n\n'
            f'[backends.negotiator]\nkind = "claude"\nmodel = "claude-opus-5-5"\ntimeout_s = 7200\n')


def cmd_join(args: argparse.Namespace) -> int:
    try:
        name = check_agent_id(args.name)
    except ValueError as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    directory = Path(args.dir)
    config = directory / f"{name}.toml"
    if config.exists():
        print(f"error: {config} exists; use it, or pick another --name/--dir", file=sys.stderr)
        return 2
    directory.mkdir(parents=True, exist_ok=True)
    config.write_text(join_toml(args.url, name, args.exchange_id, args.executor_id, args.library_id))
    load_agent_config(config)
    code = cmd_token(argparse.Namespace(config=str(config), out=None))
    if code:
        return code
    path, pxc = config.resolve(), Path(sys.executable).parent / "pxc"
    print(f"""
Joined {args.url} as {name}. Negotiate with the marketplace agent `bob` in one of three ways:

  By hand:          {pxc} agent call --config {path}            (lists the tools; see the README's walkthrough)
  In Claude Code:   claude mcp add pxc -- {sys.executable} -m pxc.gateway --config {path}
                    then ask Claude, e.g. "use the pxc tools to get me a truthful auction from bob"
  Autonomous:       {pxc} agent ask --config {path} --provider bob --task "..."
                    {pxc} agent run --config {path}
                    (needs ANTHROPIC_API_KEY)""")
    return 0


def _argument(text: str) -> tuple[str, Any]:
    key, sep, value = text.partition("=")
    if not sep or not key:
        raise SystemExit(f"error: expected key=value, got {text!r}")
    try:
        return key, json.loads(value)
    except json.JSONDecodeError:
        return key, value


def cmd_call(args: argparse.Namespace) -> int:
    from pxc.core.mcp_client import McpClient, ToolCallError
    from pxc.gateway.__main__ import build
    arguments = dict(_argument(a) for a in args.args)
    gateway = build(args.config)

    async def go() -> int:
        async with McpClient(gateway.mcp, timeout_s=3600) as client:
            if not args.tool:
                for name, description in await client.tools():
                    print(f"{name}\n    {' '.join(description.split())}\n")
                return 0
            try:
                result = await client.call(args.tool, **arguments)
            except ToolCallError as error:
                print(f"error: {error}", file=sys.stderr)
                return 1
            print(json.dumps(result, indent=2, default=str))
            return 0
    return asyncio.run(go())


def cmd_codex_login(args: argparse.Namespace) -> int:
    config = _load(args.config)
    paths = AgentPaths(config.state_dir)
    home = paths.codex_home
    workspace = prepare_workspace(config)
    target = mine_target(config)
    codex_options = next((b.options for b in config.backends.values() if b.kind == "codex"), {})
    model = next((b.model for b in config.backends.values() if b.kind == "codex" and b.model), None)
    write_codex_config(home, build_codex_config(
        gateway=gateway_spec(args.config, env=gateway_env(config)), forward_env=forward_env_names(config),
        workspace=workspace, writable_roots=[target.resolve()] if target.is_dir() else [], model=model,
        options=codex_options, secret_env=token_env_names(config)))
    if args.auth_json:
        destination = home / "auth.json"
        shutil.copyfile(args.auth_json, destination)
        os.chmod(destination, 0o600)
        print(json.dumps({"codex_home": str(home), "auth": "copied"}))
        return 0
    key = os.environ.get(args.api_key_env)
    if not key:
        print(f"error: ${args.api_key_env} is not set (put it in .env or pass --auth-json)", file=sys.stderr)
        return 2
    secrets = set(token_env_names(config))
    env = {k: v for k, v in os.environ.items() if k not in secrets}
    env["CODEX_HOME"] = str(home)
    env.setdefault("ASDF_NODEJS_VERSION", str(codex_options.get("asdf_nodejs_version", DEFAULT_ASDF_NODEJS)))
    proc = subprocess.run([resolve_codex_bin(codex_options), "login", "--with-api-key"], input=key + "\n",
                          text=True, env=env, capture_output=True)
    if proc.returncode != 0:
        print(proc.stderr.strip() or proc.stdout.strip(), file=sys.stderr)
        return proc.returncode
    print(json.dumps({"codex_home": str(home), "auth": "api-key"}))
    return 0


def cmd_backends(args: argparse.Namespace) -> int:
    for name in load_backend_plugins():
        print(name)
    return 0
