"""`pxc agent ...` subcommands.

    pxc agent run --config agents/alice.toml [--once] [--timeout S]
    pxc agent ask --config agents/alice.toml --provider bob --task "..." [--title T] [--exchange X]
                  [--respond-days D] [--queue-only]
    pxc agent workspace --config agents/alice.toml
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

from pxc.core.config import AgentConfig, load_agent_config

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

    login = sub.add_parser("codex-login", help="store Codex credentials in the agent's own CODEX_HOME")
    login.add_argument("--config", required=True)
    login.add_argument("--auth-json", help="copy this auth.json instead of logging in with an API key")
    login.add_argument("--api-key-env", default="OPENAI_API_KEY",
                       help="environment variable holding the API key (default OPENAI_API_KEY)")
    login.set_defaults(func=cmd_codex_login)

    backends = sub.add_parser("backends", help="list registered agent backends")
    backends.set_defaults(func=cmd_backends)


def _load(path: str) -> AgentConfig:
    logging.basicConfig(level=os.environ.get("PXC_LOG_LEVEL", "INFO"),
                        format="%(asctime)s %(levelname)s %(name)s: %(message)s")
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
