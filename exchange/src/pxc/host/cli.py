"""`pxc host ...`: create a demo world, serve the provider host or the executor, run scenarios."""
from __future__ import annotations

import argparse
import asyncio
import json
from pathlib import Path


def register(sub: argparse._SubParsersAction) -> None:
    host = sub.add_parser("host", help="demo world, provider host, executor host, scenarios")
    commands = host.add_subparsers(dest="host_command", required=True)

    init = commands.add_parser("init", help="create a demo world (configs, tokens, parties)")
    init.add_argument("--dir", required=True, type=Path)
    init.add_argument("--backend", default="codex", help="negotiator backend for both parties")
    init.add_argument("--model", default=None)
    init.add_argument("--lean", choices=["real", "fake"], default="real")
    init.add_argument("--scenario", default=None, help="scripted backend: scenario scripts to use")
    init.add_argument("--port", type=int, default=8700)
    init.add_argument("--executor-port", type=int, default=8710)
    init.add_argument("--public-url", default=None,
                      help="where a reverse proxy publishes the world (/exchange*, /library/* -> host, "
                           "/executor/* -> executor); every party and the executor then use it")
    init.set_defaults(func=cmd_init)

    serve = commands.add_parser("serve", help="provider host: exchanges + library + provider runner")
    serve.add_argument("--dir", required=True, type=Path)
    serve.add_argument("--no-runner", action="store_true", help="serve exchanges and library only")
    serve.set_defaults(func=cmd_serve)

    executor = commands.add_parser("executor", help="serve the executor of a demo world")
    executor.add_argument("--dir", required=True, type=Path)
    executor.set_defaults(func=cmd_executor)

    demo = commands.add_parser("demo", help="run a scenario end to end in one process")
    demo.add_argument("scenario", help="library | counter | untrusted | leaky | expiry | selection | session | "
                                       "benchmark | ceiling | auction | combinatorial | all")
    demo.add_argument("--out", required=True, type=Path, help="new directory for the world and evidence")
    demo.add_argument("--lean", choices=["real", "fake"], default="fake")
    demo.add_argument("--backend", default="scripted")
    demo.add_argument("--model", default=None)
    demo.add_argument("--client-backend", default=None, help="the client's backend (default: --backend)")
    demo.add_argument("--provider-backend", default=None, help="the provider's backend (default: --backend)")
    demo.add_argument("--timeout", type=float, default=1800)
    demo.set_defaults(func=cmd_demo)


def cmd_init(args: argparse.Namespace) -> int:
    from .demo import SCENARIOS_DIR
    from .world import init_world
    scripts = SCENARIOS_DIR / args.scenario if args.scenario else None
    path = init_world(args.dir, backend=args.backend, lean=args.lean, scripts=scripts, port=args.port,
                      executor_port=args.executor_port, model=args.model, public_url=args.public_url)
    print(f"world created: {path.parent}\n"
          f"  provider host:  pxc host serve --dir {args.dir}\n"
          f"  executor:       pxc host executor --dir {args.dir}\n"
          f"  client runner:  (load {args.dir}/secrets/alice.env into the environment) "
          f"pxc agent run --config {args.dir}/agents/alice.toml\n"
          f"  ask:            pxc agent ask --config {args.dir}/agents/alice.toml --provider bob --task '...'")
    return 0


def cmd_serve(args: argparse.Namespace) -> int:
    import uvicorn

    from .app import build_host
    from .world import load_host
    config = load_host(args.dir / "host.toml")
    host = build_host(config, run_providers=not args.no_runner)
    uvicorn.run(host.app, host=config.host, port=config.port, log_level="info")
    return 0


def cmd_executor(args: argparse.Namespace) -> int:
    import uvicorn

    from .app import build_executor_app
    from .world import load_executor, load_host
    config = load_executor(args.dir / "executor.toml")
    host = load_host(args.dir / "host.toml")
    app, _ = build_executor_app(config, workspace=host.dovetail_workspace,
                                open_registration=host.open_registration, shared_agents=sorted(host.shared_ids()))
    uvicorn.run(app, host=config.host, port=config.port, log_level="info")
    return 0


def quiet_http_logs() -> None:
    import logging
    for name in ("httpx", "httpx2", "mcp", "mcp.server", "mcp.client", "uvicorn"):
        logging.getLogger(name).setLevel(logging.WARNING)


def cmd_demo(args: argparse.Namespace) -> int:
    from .demo import SCENARIOS, run_scenario
    quiet_http_logs()
    names = list(SCENARIOS) if args.scenario == "all" else [args.scenario]
    results = {}
    for name in names:
        out = args.out / name if len(names) > 1 else args.out
        parties = {role: kind for role, kind in (("client", args.client_backend),
                                                 ("provider", args.provider_backend)) if kind}
        evidence = asyncio.run(run_scenario(name, out, lean=args.lean, backend=args.backend, model=args.model,
                                            timeout_s=args.timeout, party_backends=parties or None))
        results[name] = {"state": evidence["state"], "passed": evidence["passed"]}
    print(json.dumps(results, indent=2))
    return 0 if all(r["passed"] for r in results.values()) else 2
