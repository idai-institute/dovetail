"""Human-friendly CLI controls for the same typed demo tools available to agents."""
from __future__ import annotations

import json
import time
from pathlib import Path

from .demo import call
from .encoding import decode
from .errors import DovetailError, require


def configure(commands):
    demo = commands.add_parser("demo", help="run, present and stop a real three-node demo")
    actions = demo.add_subparsers(dest="demo_action", required=True)
    run = actions.add_parser("run", help="prepare real builds, then drive the voting or local-Ethereum story")
    run.add_argument("demo")
    run.add_argument("--scenario", choices=["voting", "ethereum", "research"], default="voting")
    run.add_argument("--manual", action="store_true", help="stop at voting so the operator can cast ballots individually")
    run.add_argument("--targets", type=Path, help="JSON mapping of alice, bob and carol to three Linux participant hosts")
    run.add_argument("--simulate-network", action="store_true", help="exercise the relay with three independent local CLI participant environments")
    run.add_argument("--interval", type=float, default=1, help="seconds between progress polls (0.1 to 10)")
    for action in ("status", "stop", "serve"):
        sub = actions.add_parser(action)
        sub.add_argument("demo")
        if action == "serve":
            sub.add_argument("--host", default="127.0.0.1", help="read-only viewer bind address; defaults to localhost")
            sub.add_argument("--port", type=int, default=8720)
    cast = actions.add_parser("cast")
    cast.add_argument("demo")
    cast.add_argument("participant", choices=["alice", "bob", "carol"])
    cast.add_argument("choice", type=int, choices=[0, 1, 2])


def run(service, args):
    action = args.demo_action
    if action == "serve":
        import uvicorn
        from .demo_viewer import create_app
        call(service, "demo.status", demo=args.demo)
        app = create_app(service.store.home / "demos" / args.demo / "viewer.json")
        uvicorn.run(app, host=args.host, port=args.port, access_log=False, log_level="warning")
        return {"state": "viewer-stopped"}
    if action == "cast":
        return call(service, "demo.cast", demo=args.demo, participant=args.participant, choice=args.choice)
    if action == "status":
        return call(service, "demo.status", demo=args.demo)
    if action == "stop":
        while True:
            state = call(service, "demo.stop", demo=args.demo)
            if state["phase"] == "stopped":
                return state
            time.sleep(0.5)
    require(0.1 <= args.interval <= 10, "invalid_arguments", "Demo polling interval must be between 0.1 and 10 seconds.")
    targets = None
    if args.targets:
        try:
            with args.targets.open("rb") as handle:
                data = handle.read(65537)
        except OSError:
            raise DovetailError("demo_targets_invalid", "Cannot read the participant target file.") from None
        require(len(data) <= 65536, "input_limit", "Participant targets cannot exceed 64 KiB.")
        targets = decode(data)
    state = call(service, "demo.create", demo=args.demo, scenario=args.scenario, targets=targets,
                 simulate_network=args.simulate_network, accept_demo_assumptions=True)
    last = None
    try:
        while state["phase"] not in {"complete", "stopped"}:
            state = call(service, "demo.advance", demo=args.demo, autoplay=not args.manual)
            progress = {"demo": args.demo, "phase": state["phase"], "nodes": state["nodes"], "error": state["error"]}
            encoded = json.dumps(progress, sort_keys=True)
            if encoded != last:
                print(encoded, flush=True)
                last = encoded
            if args.manual and state["phase"] == "voting":
                return state
            time.sleep(args.interval)
    except KeyboardInterrupt:
        call(service, "demo.stop", demo=args.demo)
        raise DovetailError("demo_interrupted", "Stop was requested. Use demo.stop to confirm cleanup; retained evidence is available through demo.status.") from None
    return state
