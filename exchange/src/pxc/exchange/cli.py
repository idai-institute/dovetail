"""`pxc exchange add-agent` and `pxc exchange serve`."""
from __future__ import annotations

import argparse

from pxc.core.auth import TokenStore
from pxc.core.db import Database


def register(subparsers: argparse._SubParsersAction) -> None:
    parser = subparsers.add_parser("exchange", help="run an exchange or manage its agents")
    sub = parser.add_subparsers(dest="exchange_command", required=True)

    add = sub.add_parser("add-agent", help="issue a bearer token for an agent (printed once)")
    add.add_argument("--db", required=True, help="exchange SQLite file")
    add.add_argument("--agent-id", required=True)
    add.add_argument("--token", help="use this token instead of a random one")
    add.set_defaults(func=add_agent)

    serve = sub.add_parser("serve", help="serve the exchange: MCP at /exchange/mcp, REST at /exchange/api")
    serve.add_argument("--db", required=True, help="exchange SQLite file")
    serve.add_argument("--exchange-id", required=True)
    serve.add_argument("--host", default="127.0.0.1")
    serve.add_argument("--port", type=int, default=8700)
    serve.set_defaults(func=serve_exchange)


def add_agent(args: argparse.Namespace) -> int:
    print(TokenStore(Database(args.db)).issue(args.agent_id, args.token))
    return 0


def serve_exchange(args: argparse.Namespace) -> int:
    import uvicorn

    from .server import build_server, standalone_app

    app = standalone_app(build_server(args.db, args.exchange_id))
    uvicorn.run(app, host=args.host, port=args.port, log_level="info")
    return 0
