"""`pxc library list|show|properties|instantiate|serve`."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from pxc.core.config import ServerConfig

from .catalog import CatalogError, load_catalog
from .properties import properties
from .render import DEFAULT_LIBRARY_ID, RenderError, instantiate

DEFAULT_CATALOG = ServerConfig().library_catalog


def _print(value: Any) -> None:
    print(json.dumps(value, indent=2, ensure_ascii=False))


def cmd_list(args: argparse.Namespace) -> int:
    for entry in load_catalog(args.catalog).values():
        mark = "validated" if entry.validated else "unvalidated"
        print(f"{entry.entry_id:34} {entry.kind:9} {entry.cost:8} {mark:11} {entry.title}")
    return 0


def cmd_show(args: argparse.Namespace) -> int:
    catalog = load_catalog(args.catalog)
    if args.entry not in catalog:
        print(f"unknown entry {args.entry!r}; try `pxc library list`", file=sys.stderr)
        return 2
    _print(catalog[args.entry].model_dump(mode="json"))
    return 0


def cmd_properties(args: argparse.Namespace) -> int:
    for p in properties(args.family):
        print(f"{p.lean:58} {p.meaning}")
    return 0


def cmd_instantiate(args: argparse.Namespace) -> int:
    catalog = load_catalog(args.catalog)
    if args.entry not in catalog:
        print(f"unknown entry {args.entry!r}", file=sys.stderr)
        return 2
    try:
        params = json.loads(args.params)
        result = instantiate(catalog[args.entry], params, args.client, args.neg, args.version,
                             args.provider, args.round, args.library_id)
    except (json.JSONDecodeError, RenderError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    data = result.model_dump(mode="json")
    if args.out:
        out = Path(args.out)
        files = dict(result.spec_source.files) | (result.package.files if result.package else {})
        for rel, text in files.items():
            path = out / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        out.mkdir(parents=True, exist_ok=True)
        (out / "instantiation.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        if result.package:
            (out / "manifest.json").write_text(
                json.dumps(result.package.manifest, indent=2, ensure_ascii=False) + "\n")
        print(f"wrote {len(files)} Lean file(s) and instantiation.json under {out}", file=sys.stderr)
    package_files = sorted(result.package.files) if result.package else []
    _print({"spec_module": result.spec_source.module,
            "spec_source_sha256": result.spec_source_sha256,
            "package_sha256": result.package_sha256,
            "files": sorted(result.spec_source.files) + package_files})
    return 0


def cmd_serve(args: argparse.Namespace) -> int:
    import uvicorn

    from pxc.core.hosting import Mounted, build_app

    from .server import build_server

    app = build_app([Mounted("/library", build_server(Path(args.catalog), args.library_id))])
    print(f"library {args.library_id} at http://{args.host}:{args.port}/library/mcp", file=sys.stderr)
    uvicorn.run(app, host=args.host, port=args.port, log_level="warning")
    return 0


def register(subparsers: Any) -> None:
    parser = subparsers.add_parser("library", help="trusted protocol library (catalog, server)")
    sub = parser.add_subparsers(dest="library_command", required=True)

    def command(name: str, func: Any, help_text: str) -> argparse.ArgumentParser:
        p = sub.add_parser(name, help=help_text)
        p.add_argument("--catalog", type=Path, default=DEFAULT_CATALOG, help="catalog directory")
        p.set_defaults(func=lambda args: _guard(func, args))
        return p

    command("list", cmd_list, "list catalog entries")
    command("show", cmd_show, "print one entry as JSON").add_argument("entry")
    command("properties", cmd_properties, "print the Dovetail property vocabulary").add_argument(
        "--family", default="")
    p = command("instantiate", cmd_instantiate, "render an entry for a negotiation")
    p.add_argument("entry")
    p.add_argument("--params", default="{}", help="params as a JSON object")
    p.add_argument("--client", required=True)
    p.add_argument("--neg", required=True, help="negotiation id, ng_<12 hex>")
    p.add_argument("--version", type=int, default=1, help="spec version")
    p.add_argument("--provider")
    p.add_argument("--round", type=int)
    p.add_argument("--library-id", default=DEFAULT_LIBRARY_ID)
    p.add_argument("--out", help="write the rendered files under this directory")
    p = command("serve", cmd_serve, "serve the library MCP endpoint at /library/mcp")
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=8702)
    p.add_argument("--library-id", default=DEFAULT_LIBRARY_ID)


def _guard(func: Any, args: argparse.Namespace) -> int:
    try:
        return func(args)
    except CatalogError as error:
        print(f"catalog error: {error}", file=sys.stderr)
        return 2
