"""Two terminal participants for authored and catalog-backed protocol demonstrations."""
from __future__ import annotations

import asyncio
import contextlib
import json
import logging
import os
import shutil
import socket
import time
import traceback
from pathlib import Path

from pxc.agents.runner import AgentRunner
from pxc.core.config import dovetail_workspace, executor_token_env, load_agent_config
from pxc.core.mcp_client import McpClient
from pxc.dovetail.errors import DovetailError, require
from pxc.dovetail.store import atomic_write

from .app import build_executor_app, build_host
from .world import CLIENT, DATASET, EXECUTOR, PROVIDER, init_world, load_executor, load_host, load_secrets, to_toml

BOUNDARY = ("Local showcase: separate participant processes communicate over authenticated HTTP. "
            "One operator controls this host and the trusted executor. Catalog trust is an explicit policy assumption. "
            "Only an operator review decision records human review; a model response or rehearsal is not human review.")
MODULES = ("Dovetail.Exchange.DataAccess", "Dovetail.Exchange.DataAccess.Exec",
           "Dovetail.Exchange.DataAccess.Format", "Dovetail.Exchange.Reference.Projection")


def configure(commands):
    parser = commands.add_parser("showcase", help="launch client and provider in separate terminals")
    actions = parser.add_subparsers(dest="showcase_action", required=True)
    setup = actions.add_parser("setup", help="prepare the pinned Lean checking workspace once")
    setup.add_argument("--workspace", type=Path)
    setup.add_argument("--ethereum", action="store_true", help="prepare native tools, the EVM proof backend and pinned contract tools in an existing checkout")
    cache = actions.add_parser("cache", help="prepare or inspect explicitly trusted host proof reuse")
    cache.add_argument("operation", choices=["warm", "status"])
    cache.add_argument("--workspace", type=Path, required=True)
    create = actions.add_parser("init", help="create a private authored or library showcase")
    create.add_argument("--dir", type=Path, required=True)
    create.add_argument("--mode", choices=["authored", "library", "ethereum"], required=True)
    create.add_argument("--verification", choices=["independent", "trusted-host-cache"], default="independent",
                        help="Ethereum only: explicitly accept shared host proof reuse for quick demonstrations")
    create.add_argument("--workspace", type=Path)
    create.add_argument("--lean", choices=["real", "fake"], default="real")
    create.add_argument("--backend", choices=["codex", "claude", "axonhub", "scripted"], default="codex")
    create.add_argument("--model", help="model used by each live participant")
    create.add_argument("--task", help="client goal, or @PATH to read it from a file")
    create.add_argument("--provider-instructions", help="provider policy instructions, or @PATH")
    create.add_argument("--max-turns", type=int, default=40, help="maximum model turns per participant, across restarts")
    create.add_argument("--turn-timeout", type=int, default=600, help="maximum seconds for one model turn")
    create.add_argument("--port", type=int, default=0)
    create.add_argument("--executor-port", type=int, default=0)
    create.add_argument("--accept-demo-assumptions", action="store_true")
    agent = actions.add_parser("agent", help="run one participant; the provider also hosts the local services")
    agent.add_argument("role", choices=["client", "provider"])
    agent.add_argument("--dir", type=Path, required=True)
    agent.add_argument("--prepare", action="store_true", help="client: agree and audit a library package without executing it")
    agent.add_argument("--timeout", type=float, default=3600)
    status = actions.add_parser("status", help="read the recorded phases, timings and evidence")
    status.add_argument("--dir", type=Path, required=True)
    doctor = actions.add_parser("doctor", help="check local prerequisites; optionally probe authenticated services")
    doctor.add_argument("--dir", type=Path, required=True)
    doctor.add_argument("--online", action="store_true", help="also require the running exchange and executor")
    review = actions.add_parser("review", help="inspect and decide a live participant's pending human review")
    review.add_argument("action", choices=["list", "show", "approve", "reject"])
    review.add_argument("review", nargs="?", help="review or negotiation id")
    review.add_argument("--dir", type=Path, required=True)
    review.add_argument("--role", choices=["client", "provider"], default="client")
    review.add_argument("--note", default="")
    from .showcase_terminal import configure as terminal_commands
    terminal_commands(actions)


def emit(event: str, **values):
    print(json.dumps({"event": event, **values}, ensure_ascii=False), flush=True)


def write(path: Path, value):
    atomic_write(path, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())


def read(path: Path):
    require(not path.is_symlink() and path.is_file() and path.stat().st_size <= 4_194_304,
            "showcase_file_invalid", "Expected a bounded regular showcase file.", path=str(path))
    return json.loads(path.read_bytes())


def initialize(args):
    require(getattr(args, "verification", "independent") == "independent" or args.mode == "ethereum",
            "verification_mode_invalid", "Trusted host proof reuse is available only for the local Ethereum showcase.")
    if args.mode == "ethereum":
        from .showcase_ethereum import initialize as ethereum_initialize
        return ethereum_initialize(args)
    from .demo import SCENARIOS, SCENARIOS_DIR
    from .showcase_live import owner_text, live_configuration

    require(args.accept_demo_assumptions, "showcase_approval_required", "Pass --accept-demo-assumptions for this operator-controlled demonstration.")
    root = args.dir.absolute()
    require(not root.is_symlink() and (not root.exists() or (root.is_dir() and not any(root.iterdir()))),
            "showcase_exists", "Use a new empty directory; existing tokens, agreements and inputs are never overwritten.")
    require(0 <= args.port <= 65535 and 0 <= args.executor_port <= 65535,
            "showcase_port_invalid", "Ports must be between 0 and 65535; zero chooses a free local port.")
    require(1 <= args.max_turns <= 200 and 1 <= args.turn_timeout <= 7200,
            "showcase_budget_invalid", "Use 1–200 model turns and a 1–7200 second turn timeout.")
    provider_instructions = owner_text(args.provider_instructions)
    task = owner_text(args.task)
    require(args.backend != "scripted" or (task is None and provider_instructions is None),
            "showcase_scripted_goal", "Custom goals require a live backend; rehearsal scripts cannot adapt to them.")
    workspace = (args.workspace or dovetail_workspace()).resolve()
    if args.lean == "real":
        require((workspace / ".lake/build/bin/dovetail-audit").is_file(), "showcase_workspace_missing",
                "Run dovetail showcase setup --workspace PATH before creating a real showcase.")
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    root.chmod(0o700)
    scenario = SCENARIOS["library" if args.mode == "library" else "benchmark"]
    scripts = root / "scripts" if args.backend == "scripted" else None
    if scripts is not None:
        shutil.copytree(SCENARIOS_DIR / scenario.name, scripts)
    if scripts is not None and args.mode == "library":
        write(scripts / "client/proposed.json", {"steps": [
            {"tool": "verify_proposal", "args": {"neg_id": "${neg_id}"}},
            {"tool": "accept", "args": {"neg_id": "${neg_id}"}}], "final": "The catalog protocol is agreed; execution is a separate step."})
        for path in (scripts / "client").glob("run_completed*.json"):
            path.unlink()
    with socket.socket() as host_socket, socket.socket() as executor_socket:
        host_socket.bind(("127.0.0.1", args.port))
        executor_socket.bind(("127.0.0.1", args.executor_port))
        port, executor_port = host_socket.getsockname()[1], executor_socket.getsockname()[1]
    host_path = init_world(root, backend=args.backend, lean=args.lean, scripts=scripts, port=port,
                           executor_port=executor_port, dataset=scenario.dataset,
                           queries=scenario.queries, client_policy=scenario.client_policy, model=args.model,
                           provider_policy={"serve_runs": "manual", "instructions": provider_instructions}
                           if args.backend != "scripted" else None)
    host = load_host(host_path)
    if args.lean == "real":
        host.dovetail_workspace = str(workspace)
        host_path.write_text(to_toml(host.model_dump(mode="json")))
    value = {"schema_version": "dovetail-showcase-v1", "mode": args.mode, "scenario": scenario.name,
             "backend": args.backend, "model": args.model, "lean": args.lean, "boundary": BOUNDARY,
             "agent_mode": "scripted-rehearsal" if args.backend == "scripted" else "live-model",
             "max_turns": args.max_turns, "turn_timeout": args.turn_timeout,
             "task": task or scenario.task}
    if args.backend != "scripted":
        live_configuration(root, value)
    write(root / "showcase.json", value)
    return {**value, "directory": str(root), "next": [
        ["dovetail", "showcase", "agent", "provider", "--dir", str(root)],
        ["dovetail", "showcase", "agent", "client", "--dir", str(root)]]}


def record(root: Path, role: str, **values):
    value = {"role": role, "updated_at": time.time(), **values}
    write(root / (role + "-status.json"), value)
    emit("status", **value)


def turns(records, runner=None):
    for value in records:
        emit("turn", trigger=value.trigger, negotiation=value.neg_id, ok=value.ok,
             message=value.final_text, error=value.error,
             transcript=getattr(value, "transcript_path", None), usage=getattr(value, "usage", {}))
        if (not value.ok and runner is not None and value.trigger == "run_opened"
                and runner.config.role == "provider" and runner.config.policy.serve_runs == "auto"):
            pending = [runner.db.one("SELECT status FROM pending WHERE exchange_id = ? AND event_id = ?",
                                     (value.exchange_id, event_id)) for event_id in value.event_ids]
            if pending and all(row and row["status"] == "pending" for row in pending):
                emit("retry", trigger=value.trigger, negotiation=value.neg_id, error=value.error)
                continue
        require(value.ok, "showcase_agent_failed", "An agent turn failed; inspect its transcript before resuming.",
                trigger=value.trigger, negotiation=value.neg_id, error=value.error)


async def negotiation(runner, identity):
    endpoint = runner.config.exchanges[0]
    async with McpClient(endpoint.url, token=os.environ[endpoint.token_env]) as client:
        return await client.call("get_negotiation", neg_id=identity)


async def ready(runner, deadline):
    endpoint = runner.config.exchanges[0]
    while time.monotonic() < deadline:
        try:
            async with McpClient(endpoint.url, token=os.environ[endpoint.token_env], timeout_s=2) as client:
                await client.call("wait_events", after=0, timeout_s=0)
            return
        except Exception:
            await asyncio.sleep(0.5)
    raise DovetailError("showcase_provider_unavailable", "Start the provider command, then resume this client with the same directory.")


async def reviews(runner, state, scenario):
    requested = [value for value in state.get("reviews", []) if value["requested_by"] == CLIENT]
    endpoint = runner.config.exchanges[0]
    for index, value in enumerate(requested):
        if value["status"] != "pending" or index >= len(scenario.review_decisions):
            continue
        decision, reason = scenario.review_decisions[index]
        async with McpClient(endpoint.url, token=os.environ[endpoint.token_env]) as client:
            await client.call("post_review_decision", neg_id=state["neg_id"], review_id=value["review_id"],
                              decision=decision, note="Scripted demo-operator decision: " + reason)
        emit("demo-review", decision=decision, reason=reason, human_semantic_review=False)


async def prepare(runner, identity):
    target = runner.config.executors[0]
    async with McpClient(target.url, token=os.environ[executor_token_env(CLIENT, target.executor_id)], timeout_s=3600) as client:
        value = await client.call("prepare", exchange_url=runner.config.exchanges[0].url, neg_id=identity)
    require(value["ok"], "showcase_build_failed", "The executable did not pass its native build and audit.", result=value)
    return value


async def library_runs(root, runner, identity, deadline):
    from pxc.gateway.__main__ import build

    gateway = build(str(runner.config_path), fake_lean=load_host(root / "host.toml").lean == "fake")
    path = root / "client-batch.json"
    batch = read(path) if path.exists() else {}
    if batch.get("complete", True):
        state = await negotiation(runner, identity)
        batch = {"negotiation": identity, "complete": False, "outputs": [],
                 "baseline": max((value["run"] for value in state["runs"]), default=0)}
        write(path, batch)
    require(batch["negotiation"] == identity, "showcase_batch_invalid", "The unfinished batch belongs to another agreement.")
    outputs = batch["outputs"]
    async with McpClient(gateway.mcp, timeout_s=3600) as client:
        queries_by_run = ([["name", "age"], ["salary"]], [["age"]])
        for index in range(len(outputs), len(queries_by_run)):
            queries = queries_by_run[index]
            number = batch["baseline"] + index + 1
            state = await negotiation(runner, identity)
            found = next((value for value in state["runs"] if value["run"] == number), None)
            require(not any(value["run"] > number for value in state["runs"]), "showcase_batch_conflict",
                    "Another client opened runs during this batch; inspect the retained evidence before continuing.")
            if found is None:
                opened = await client.call("start_run", neg_id=identity, inputs={"queries": queries})
                require(opened["run"] == number, "showcase_batch_conflict", "An unexpected concurrent run was opened.")
            else:
                status = await client.call("run_status", neg_id=identity, run=number)
                if "queries" not in status["received"]:
                    await client.call("submit_input", neg_id=identity, run=number, slot="queries", payload=queries)
            while time.monotonic() < deadline:
                state = await negotiation(runner, identity)
                current = next(value for value in state["runs"] if value["run"] == number)
                require(current["status"] != "failed", "showcase_run_failed", "The agreed executable failed; inspect the retained run evidence.")
                if current["status"] == "completed":
                    output = await client.call("get_output", neg_id=identity, run=number)
                    if load_host(root / "host.toml").lean == "real":
                        expected = {"answers": [[{key: row[key] for key in query if key in {"name", "age"}}
                                                 for row in DATASET] for query in queries]}
                        require(output == expected, "showcase_output_mismatch", "The live projection differs from the demo's expected result.")
                    outputs.append({"run": number, "output": output})
                    write(path, batch)
                    emit("output", **outputs[-1])
                    break
                await asyncio.sleep(0.2)
            else:
                raise DovetailError("showcase_timeout", "Waiting for the provider timed out; the agreement and run evidence are retained.")
    batch["complete"] = True
    write(path, batch)
    return outputs


async def client(root, runner, config, args, deadline):
    from .demo import SCENARIOS

    started = time.monotonic()
    scenario = SCENARIOS[config["scenario"]]
    await ready(runner, min(deadline, time.monotonic() + 120))
    existing = runner.db.one("SELECT task_id FROM tasks ORDER BY created_at LIMIT 1")
    task = existing["task_id"] if existing else runner.queue_task(PROVIDER, scenario.task, title=scenario.title)
    prior = read(root / "client-status.json") if (root / "client-status.json").is_file() else {}
    previous = None
    while time.monotonic() < deadline:
        row = runner.task(task) or {}
        identities = row.get("neg_ids") or []
        state = await negotiation(runner, identities[-1]) if identities else None
        if (state and config["mode"] == "authored" and state["state"] == "closed"
                and prior.get("phase") == "complete" and prior.get("negotiation") == state["neg_id"]):
            emit("status", **prior, retained_result=True)
            return
        if state and state["state"] != previous:
            previous = state["state"]
            record(root, "client", phase=previous, negotiation=state["neg_id"], lean=config["lean"])
        if state and config["mode"] == "library" and state["state"] == "accepted":
            checked = await prepare(runner, state["neg_id"])
            preparation_s = round(time.monotonic() - started, 3)
            record(root, "client", phase="prepared", negotiation=state["neg_id"], executable=checked["executable"],
                   preparation_seconds=preparation_s, lean=config["lean"], inputs_executed=False)
            if args.prepare:
                return
            run_started = time.monotonic()
            outputs = await library_runs(root, runner, state["neg_id"], deadline)
            record(root, "client", phase="complete", negotiation=state["neg_id"], executable=checked["executable"],
                   preparation_seconds=preparation_s, execution_seconds=round(time.monotonic() - run_started, 3),
                   outputs=outputs, agreement_retained=True, lean=config["lean"])
            return
        if state and state["state"] in {"closed", "declined", "expired"}:
            require(state["state"] == scenario.expect.value, "showcase_terminal", "The negotiation ended before the expected result.", state=state["state"])
            target = runner.config.executors[0]
            outputs = []
            async with McpClient(target.url, token=os.environ[executor_token_env(CLIENT, EXECUTOR)]) as executor:
                for run in state["runs"]:
                    if run["status"] == "completed":
                        outputs.append(await executor.call("get_output", neg_id=state["neg_id"], run=run["run"]))
            require(len(outputs) == scenario.expect_runs, "showcase_incomplete", "Expected both live executions before completing the showcase.")
            if config["lean"] == "real":
                require(tuple(outputs) == scenario.expect_answers, "showcase_output_mismatch",
                        "The live authored executable differs from the demo's expected result.")
            record(root, "client", phase="complete", negotiation=state["neg_id"], outputs=outputs,
                   elapsed_seconds=round(time.monotonic() - started, 3), lean=config["lean"],
                   human_semantic_review=False)
            return
        turns(await runner.run_once(timeout_s=0.1), runner)
        if state and config["mode"] == "authored":
            await reviews(runner, await negotiation(runner, state["neg_id"]), scenario)
        require((runner.task(task) or {}).get("status") != "failed", "showcase_agent_failed", "The client task failed; inspect its retained transcript.")
        await asyncio.sleep(0.1)
    raise DovetailError("showcase_timeout", "The showcase timed out; resume with the same directory to retain agreements and evidence.")


async def run_agent(args):
    root = args.dir.resolve()
    config = read(root / "showcase.json")
    require(config.get("schema_version") == "dovetail-showcase-v1", "showcase_invalid", "Unsupported showcase configuration.")
    require(not args.prepare or (args.role == "client" and config["mode"] == "library"),
            "showcase_prepare_invalid", "--prepare is for the library showcase's client.")
    require(not args.prepare or config["backend"] == "scripted", "showcase_prepare_invalid",
            "Live agents own execution decisions. Use explicit scripted rehearsal for the fixed --prepare flow.")
    require(0 < args.timeout <= 86400, "showcase_timeout_invalid", "The timeout must be between zero and one day.")
    host = load_host(root / "host.toml")
    if host.dovetail_workspace:
        os.environ["PXC_DOVETAIL_WORKSPACE"] = host.dovetail_workspace
    if config["backend"] == "scripted":
        os.environ["PXC_GATEWAY_IN_PROCESS"] = "1"
    actor = CLIENT if args.role == "client" else PROVIDER
    load_secrets(root / "secrets" / (actor + ".env"))
    runner = AgentRunner(load_agent_config(root / "agents" / (actor + ".toml")), root / "agents" / (actor + ".toml"))
    if config["backend"] != "scripted":
        from .showcase_live import budget_runner
        budget_runner(runner, config)
    deadline = time.monotonic() + args.timeout
    emit("boundary", role=args.role, lean=config["lean"], backend=config["backend"],
         agent_mode=config.get("agent_mode", "scripted-rehearsal"), message=config["boundary"])
    with runner.lock():
        heartbeat = asyncio.create_task(pulse(args.role))
        try:
            try:
                async with asyncio.timeout(args.timeout):
                    await participate(root, runner, config, args, deadline, host)
            except TimeoutError:
                raise DovetailError("showcase_timeout", "The participant reached its time limit; resume with the same directory.") from None
        finally:
            heartbeat.cancel()
            with contextlib.suppress(asyncio.CancelledError):
                await heartbeat


async def pulse(role):
    started = time.monotonic()
    while True:
        await asyncio.sleep(10)
        emit("heartbeat", role=role, elapsed_seconds=round(time.monotonic() - started, 1))


async def participate(root, runner, config, args, deadline, host):
    from .demo import serving

    if args.role == "client":
        if config["backend"] == "scripted":
            await client(root, runner, config, args, deadline)
        else:
            from .showcase_live import client as live_client
            await live_client(root, runner, config, deadline)
        return
    exchange = build_host(host, run_providers=False)
    executor_config = load_executor(root / "executor.toml")
    app, executor = build_executor_app(executor_config, workspace=host.dovetail_workspace)
    async with serving(exchange.app, host.port) as first, serving(app, executor_config.port) as second:
        record(root, "provider", phase="serving", host_port=host.port, executor_port=executor_config.port, lean=config["lean"])
        turns([await runner.run_turn(exchange_id=None, neg_id=None, trigger="startup", event_ids=[],
                                      session_key=PROVIDER + ":startup", prompt="Publish your provider card.")])
        while time.monotonic() < deadline and not first.should_exit and not second.should_exit:
            turns(await runner.run_once(timeout_s=0.1), runner)
            await asyncio.sleep(0.1)
        await executor.drain()
    record(root, "provider", phase="stopped", lean=config["lean"])


def run(args):
    try:
        return dispatch(args)
    except DovetailError:
        raise
    except KeyboardInterrupt:
        return {"state": "stopped", "directory": str(getattr(args, "dir", None) or getattr(args, "workspace", None))}
    except Exception as error:
        root = getattr(args, "dir", None)
        path = root / "showcase-error.log" if root and root.is_dir() else None
        if path is not None:
            atomic_write(path, traceback.format_exc().encode())
        raise DovetailError("showcase_failed", "The showcase stopped; its state is retained. Inspect the local logs and retry the same command.",
                            details={"cause": type(error).__name__, "log_path": str(path) if path else None}) from error


def dispatch(args):
    for name in ("httpx", "httpx2", "mcp", "mcp.server", "mcp.client"):
        logging.getLogger(name).setLevel(logging.WARNING)
    if args.showcase_action in {"terminals", "services", "terminal", "tmux"}:
        from .showcase_terminal import dispatch as terminal_dispatch
        return terminal_dispatch(args)
    if args.showcase_action == "cache":
        from pxc.dovetail import host_cache
        if args.operation == "warm":
            return host_cache.prepare(args.workspace)
        value = host_cache.load(args.workspace.resolve())
        return {"ready": True, **value["provenance"]}
    if args.showcase_action == "setup":
        if args.ethereum:
            from .showcase_ethereum import prepare_workspace
            return prepare_workspace(args.workspace)
        from pxc.lean.workspace import setup
        report = setup(workspace=args.workspace, exchange_targets=MODULES,
                       echo=lambda message: emit("setup", message=message))
        require(all(step.ok for step in report.steps), "showcase_setup_failed", "Checking workspace setup failed; inspect its logs.")
        return report.as_dict()
    if args.showcase_action == "init":
        return initialize(args)
    if args.showcase_action == "status":
        root = args.dir.resolve()
        return {"status_kind": "recorded", "configuration": read(root / "showcase.json"), **{role: read(root / (role + "-status.json"))
                for role in ("client", "provider") if (root / (role + "-status.json")).is_file()}}
    if args.showcase_action == "doctor":
        if read(args.dir / "showcase.json")["mode"] == "ethereum":
            from .showcase_ethereum import diagnose
            return diagnose(args.dir.resolve(), online=args.online)
        from .showcase_doctor import diagnose
        return asyncio.run(diagnose(args.dir.resolve(), online=args.online))
    if args.showcase_action == "review":
        from .showcase_live import review
        return asyncio.run(review(args))
    asyncio.run(run_agent(args))
    return {"state": "finished", "role": args.role}
