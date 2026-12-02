"""Design, verify and run protocols with Dovetail."""
from __future__ import annotations

import argparse
import json
import os
import sys
from itertools import groupby
from pathlib import Path

from .errors import DovetailError, require
from .service import DISCOVERY_TOOLS, Service


def default_home() -> Path:
    return Path(os.environ.get("DOVETAIL_HOME", Path.home() / ".local/share/dovetail"))


def print_tools(args, response: dict) -> None:
    if not response["ok"]:
        print(response["error"]["message"], file=sys.stderr)
        print("Find a tool with dovetail tools search WORD.", file=sys.stderr)
        return
    result = response["result"]
    if args.action == "describe":
        print(result["name"], result["description"], sep="\n")
        schema = result["input_schema"]
        required = schema.get("required", [])
        optional = [name for name in schema["properties"] if name not in required]
        print("Required arguments:", ", ".join(required) or "none")
        if optional:
            print("Optional arguments:", ", ".join(optional))
        print(f"Full schema: dovetail tools describe {args.term} --format json")
        command = f"dovetail call {args.term}"
        print("Run:", command + (" --json -" if required else ""))
    elif args.action == "search":
        for tool in result["tools"]:
            print(f"{tool['name']}  {tool['description']}")
        if not result["tools"]:
            print(f"No tools matched {args.term!r}. Run dovetail tools to browse the groups.")
        else:
            print("\nInspect a match with dovetail tools describe TOOL.")
    else:
        print(f"{len(result['tools'])} tools grouped by name\n")
        names = [tool["name"] for tool in result["tools"]]
        for group, tools in groupby(names, key=lambda name: name.partition(".")[0]):
            print(f"  {group:<16} {', '.join(name.partition('.')[2] for name in tools)}")
        print("\nSearch by keyword:  dovetail tools search voting")
        print("Inspect one tool:   dovetail tools describe project.create")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="dovetail", description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter, epilog="""Getting started
  dovetail tools                         Browse the available operations
  dovetail tools search voting           Find tools for a task
  dovetail tools describe project.create Inspect the inputs to create a project
  dovetail demo --help                   Explore the local demos
  man dovetail                          Read the command manual""")
    parser.add_argument("--home", type=Path, default=default_home(), help="private local Dovetail state directory")
    parser.add_argument("--identity", default=os.environ.get("DOVETAIL_IDENTITY"), help="identity acting in this local session")
    parser.add_argument("--pretty", action="store_true", help="indent JSON for human readers")
    commands = parser.add_subparsers(dest="command")
    listing = commands.add_parser("tools", help="discover available agent tools")
    listing.add_argument("action", choices=["list", "search", "describe"], default="list", nargs="?")
    listing.add_argument("term", nargs="?", help="keyword for search or full tool name for describe")
    listing.add_argument("--format", choices=["text", "json"], help="defaults to text in a terminal and JSON when piped")
    call = commands.add_parser("call", help="invoke a typed Dovetail tool")
    call.add_argument("tool")
    call.add_argument("--json", default="{}", help="JSON arguments; '-' reads standard input")
    initialize = commands.add_parser("init", help="create a project from its typed JSON specification")
    initialize.add_argument("--json", default="-", help="project.create arguments; defaults to standard input")
    initialize.add_argument("--from", dest="library_entry", help="instantiate a protocol from an explicit library source")
    initialize.add_argument("--version", help="pin this published library version")
    state = commands.add_parser("status", help="read project state and guided next actions")
    state.add_argument("project")
    from . import demo_cli
    demo_cli.configure(commands)
    from pxc.host import showcase
    showcase.configure(commands)
    from . import library_cli
    library_cli.configure(commands)
    commands.add_parser("doctor", help="inspect local verification prerequisites")
    for operation in ("verify", "build"):
        submit = commands.add_parser(operation, help=f"start a durable independent {operation} job")
        submit.add_argument("project")
        submit.add_argument("--idempotency-key", required=True, help="stable request identity for safe retries")
    commands.add_parser("mcp", help="serve the same typed tools over MCP standard input/output")
    server = commands.add_parser("serve", help="run authenticated tools and signed peer transport")
    server.add_argument("--host", default="127.0.0.1")
    server.add_argument("--port", type=int, default=8710)
    server.add_argument("--fd", type=int, help=argparse.SUPPRESS)
    server.add_argument("--instance", default="foreground", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.command is None:
        parser.print_help()
        return 0
    if args.command == "tools":
        if args.action == "describe" and not args.term:
            listing.error("give a tool name, for example: dovetail tools describe project.create")
        if args.action == "search" and not (args.term and args.term.strip()):
            listing.error("give a keyword, for example: dovetail tools search voting")
        if args.action == "list" and args.term is not None:
            listing.error("to filter the list use: dovetail tools search WORD")
    discovery = args.command == "tools" or (args.command == "call" and args.tool in DISCOVERY_TOOLS)
    service = None
    try:
        if args.command == "showcase":
            result = showcase.run(args)
            print(json.dumps({"schema_version": "dovetail-response-v1", "ok": True, "result": result},
                             ensure_ascii=False, indent=2 if args.pretty else None, allow_nan=False))
            return 0
        service = Service(args.home, args.identity, discovery_only=discovery)
        if args.command == "demo":
            result = demo_cli.run(service, args)
            print(json.dumps({"schema_version": "dovetail-response-v1", "ok": True, "result": result},
                             ensure_ascii=False, indent=2 if args.pretty else None, allow_nan=False))
            return 0
        if args.command in {"serve", "mcp"}:
            actor = service._actor()
            repository = service.repository
            home = service.store.home
            service.close()
            service = None
            if args.command == "mcp":
                import asyncio
                from .transport import run_mcp
                asyncio.run(run_mcp(home, actor, repository))
            else:
                import uvicorn
                from .node import write_node_state
                from .transport import create_app
                from uvicorn.config import LOGGING_CONFIG
                log_config = LOGGING_CONFIG.copy()
                if args.fd is not None:
                    for name in ("node.log", "node.log.1"):
                        require(not (home / name).is_symlink(), "unsafe_home", "Node logs cannot be symbolic links.")
                    log_config = {"version": 1, "disable_existing_loggers": False,
                        "handlers": {"bounded": {"class": "logging.handlers.RotatingFileHandler",
                            "filename": str(home / "node.log"), "maxBytes": 1_048_576, "backupCount": 1}},
                        "loggers": {"uvicorn": {"handlers": ["bounded"], "level": "WARNING", "propagate": False}}}
                write_node_state(home, actor, args.instance, args.host, args.port, repository)
                uvicorn.run(create_app(home, actor, repository=repository, instance=args.instance),
                            host=args.host, port=args.port, fd=args.fd, access_log=False, log_level="warning",
                            limit_concurrency=32, timeout_keep_alive=5, log_config=log_config)
            return 0
        if args.command in {"library", "registry"}:
            tool, arguments = library_cli.invocation(args)
        elif args.command == "tools":
            tool, arguments = ("tools.describe", {"tool": args.term}) if args.action == "describe" else ("tools.list", {})
        elif args.command == "status":
            tool, arguments = "project.show", {"project": args.project}
        elif args.command == "doctor":
            tool, arguments = "system.doctor", {}
        elif args.command in {"verify", "build"}:
            tool, arguments = "candidate." + args.command, {"project": args.project, "idempotency_key": args.idempotency_key}
        else:
            arguments = library_cli.json_arguments(args.json)
            tool = "project.create" if args.command == "init" else args.tool
            if args.command == "init":
                require(args.version is None or args.library_entry is not None, "library_reference_required", "Use --from with --version to select the protocol being pinned.")
            if args.command == "init" and args.library_entry:
                tool = "library.instantiate"
                arguments = {**arguments, "entry": args.library_entry, "version": args.version}
        response = service.invoke(tool, arguments)
        if args.command == "tools" and args.action == "search" and response["ok"]:
            words = args.term.casefold().split()
            result = response["result"]
            result["tools"] = [t for t in result["tools"]
                               if all(word in (t["name"] + " " + t["description"]).casefold() for word in words)]
    except DovetailError as error:
        response = {"schema_version": "dovetail-response-v1", "ok": False, "error": error.payload()}
    finally:
        if service:
            service.close()
    if args.command == "tools" and (args.format == "text" or (args.format is None and not args.pretty and sys.stdout.isatty())):
        print_tools(args, response)
    else:
        print(json.dumps(response, ensure_ascii=False, indent=2 if args.pretty else None, allow_nan=False))
    return 0 if response["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
