"""`pxc viewer serve --runs DIR`: browse demo and live worlds, the library and the author's sessions."""
from __future__ import annotations

import argparse
from pathlib import Path


def register(sub: argparse._SubParsersAction) -> None:
    viewer = sub.add_parser("viewer", help="read-only web viewer for demo and live runs")
    commands = viewer.add_subparsers(dest="viewer_command", required=True)
    serve = commands.add_parser("serve", help="serve the viewer over a directory of runs")
    serve.add_argument("--runs", type=Path, default=Path("runs"), help="directory containing runs (default runs/)")
    serve.add_argument("--host", default="127.0.0.1")
    serve.add_argument("--port", type=int, default=8780)
    serve.add_argument("--library-url", help="read the library from its REST API, e.g. http://10.6.0.1:8702/library/api")
    serve.add_argument("--author-url", help="show the author's sessions, e.g. http://10.6.0.1:8703/author/api")
    serve.set_defaults(func=cmd_serve)


def cmd_serve(args: argparse.Namespace) -> int:
    from .server import serve
    serve(args.runs, args.host, args.port, args.library_url, args.author_url)
    return 0
