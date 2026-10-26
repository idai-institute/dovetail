"""`pxc executor ...`: issue party tokens and serve the executor on its own port.

    pxc executor add-agent --db state/executor/executor.db --agent-id alice
    pxc executor serve --db state/executor/executor.db --executor-id exec_one --port 8800 \
        --exchange http://127.0.0.1:8700/exchange/mcp=PXC_EXEC_TOKEN_X

Each `--exchange URL=TOKEN_ENV` registers an exchange; TOKEN_ENV names the environment variable
holding the token that exchange issued for the executor id (`pxc exchange add-agent <executor-id>`).
"""
from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any

from pxc.core.config import dovetail_workspace
from pxc.core.db import Database


def register(subparsers: Any) -> None:
    parser = subparsers.add_parser("executor", help="run agreed packages on private inputs")
    sub = parser.add_subparsers(dest="executor_command", required=True)

    add = sub.add_parser("add-agent", help="issue an executor bearer token for a party")
    add.add_argument("--db", required=True, type=Path)
    add.add_argument("--agent-id", required=True)
    add.add_argument("--token", default=None, help="use this token instead of a random one")
    add.set_defaults(func=_add_agent)

    serve = sub.add_parser("serve", help="serve the executor MCP endpoint at /executor/mcp")
    serve.add_argument("--db", required=True, type=Path)
    serve.add_argument("--executor-id", required=True)
    serve.add_argument("--host", default="127.0.0.1")
    serve.add_argument("--port", type=int, default=8800)
    serve.add_argument("--exchange", action="append", default=[], metavar="URL=TOKEN_ENV",
                       help="a known exchange and the env var holding the executor's token for it")
    serve.add_argument("--workspace", type=Path, default=None,
                       help="Dovetail tree to run in (default: PXC_DOVETAIL_WORKSPACE or work/dovetail)")
    serve.add_argument("--run-timeout-s", type=int, default=3600)
    serve.add_argument("--fake-lean", action="store_true",
                       help="use core.fakes.FakeLeanToolkit (demos without Lean)")
    serve.set_defaults(func=_serve)


def _add_agent(args: argparse.Namespace) -> int:
    from pxc.core.auth import TokenStore

    print(TokenStore(Database(args.db)).issue(args.agent_id, args.token))
    return 0


def _make_lean(args: argparse.Namespace) -> Any:
    workspace = args.workspace or dovetail_workspace()
    if args.fake_lean:
        from pxc.core.fakes import FakeLeanToolkit
        return FakeLeanToolkit(workspace)
    import importlib

    lean_area = importlib.import_module("pxc.lean")  # the real toolkit; only the lean area runs Lean
    return lean_area.LeanToolkit(workspace)


def _serve(args: argparse.Namespace) -> int:
    import uvicorn

    from pxc.core.hosting import build_app

    from .exchange_reader import ExchangeRegistry
    from .server import build_server

    if not args.exchange:
        raise SystemExit("at least one --exchange URL=TOKEN_ENV is required")
    try:
        registry = ExchangeRegistry.from_specs(args.exchange)
    except ValueError as error:
        raise SystemExit(str(error)) from None
    executor = build_server(Database(args.db), registry, _make_lean(args), None, args.executor_id,
                            run_timeout_s=args.run_timeout_s)
    app = build_app([executor.mounted("/executor")], background=[executor.resume])
    print(f"executor {args.executor_id} at http://{args.host}:{args.port}/executor/mcp "
          f"(exchanges: {', '.join(registry.urls())})")
    uvicorn.run(app, host=args.host, port=args.port, log_level="info")
    return 0
