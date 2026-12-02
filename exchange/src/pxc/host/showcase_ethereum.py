"""Three stock Codex participants operate their own Dovetail nodes and a local Ethereum ballot."""
from __future__ import annotations

import asyncio
import contextlib
import json
import os
import re
import sqlite3
import time
from pathlib import Path
from typing import Any

from mcp.server.mcpserver import MCPServer

from pxc.core.config import dovetail_source
from pxc.dovetail import evm, wallet
from pxc.dovetail.demo import call
from pxc.dovetail.encoding import canonical, decode
from pxc.dovetail.errors import DovetailError, require
from pxc.dovetail.ethereum_rpc import RPC
from pxc.dovetail.service import Service
from pxc.dovetail.store import atomic_write
from pxc.dovetail.verification import fingerprint

ACTORS = ("alice", "bob", "carol")
PROFILE = "ethereum-ballot-v2"
GOAL = "Agree which improvement to research next: robustness, latency or privacy. Independently verify and deploy the ballot, vote, and finalize its certified result on local Ethereum."
ALLOWED = frozenset((
    "profiles.list", "profiles.show", "project.create", "project.show", "project.export", "project.import",
    "project.adopt", "requirements.approve", "requirements.import-approval", "candidate.create", "candidate.build",
    "candidate.verify", "source.read", "jobs.show", "jobs.log", "jobs.start", "jobs.recover", "jobs.list",
    "events.list", "evidence.show", "artifacts.read", "implementation.show", "deploy.plan", "deploy.approve",
    "deploy.apply", "deploy.show", "node.status", "node.sync", "voting.open", "voting.cast", "voting.receive",
    "voting.attest", "voting.certify", "voting.status", "sessions.list", "ethereum.plan-deploy", "ethereum.approve",
    "ethereum.submit", "ethereum.bind", "ethereum.plan-attest", "ethereum.status", "ethereum.assurance",
    "wallet.show", "identity.show", "release.export", "release.inspect", "ethereum.transaction", "jobs.retry",
))


def read(root):
    return decode((root / "showcase.json").read_bytes())


def initialize(args):
    from .showcase_live import owner_text

    require(args.accept_demo_assumptions, "showcase_approval_required", "Pass --accept-demo-assumptions for this local demonstration.")
    require(args.backend == "codex" and args.lean == "real", "ethereum_showcase_backend", "Ethereum terminals require stock Codex and real verification.")
    root = args.dir.resolve()
    require(not root.exists() or (root.is_dir() and not any(root.iterdir())), "showcase_exists", "Use a new empty directory.")
    repository = (args.workspace or dovetail_source()).resolve()
    quick = getattr(args, "verification", "independent") == "trusted-host-cache"
    require((repository / "ethereum/check.py").is_file(), "ethereum_backend_missing", "Choose a Dovetail checkout with the Ethereum proof backend.")
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    root.chmod(0o700)
    roster, accounts = [], {}
    for actor in ACTORS:
        service = Service(root / "nodes" / actor, actor, repository=repository)
        try:
            roster.append({**call(service, "identity.create", identity=actor), "role": "voter"})
            accounts[actor] = call(service, "wallet.create")["address"]
        finally:
            service.close()
    config = {"schema_version": "dovetail-showcase-v1", "mode": "ethereum", "backend": "codex", "model": args.model,
              "lean": "real", "agent_mode": "stock-interactive-codex", "repository": str(repository),
              "task": owner_text(args.task) or GOAL, "participants": roster, "accounts": accounts,
              "profile": "ethereum-ballot-cached-v1" if quick else PROFILE,
              "verification_mode": "trusted-host-cache" if quick else "independent",
              "fork": "amsterdam", "choices": ["robustness", "latency", "privacy"],
              "boundary": ("Three live agents explicitly trust this host's authenticated generic proof cache; they do not independently replay its proofs. Each checks runtime behavior, contract identity, ballots and its own deployment approvals." if quick else "Three live agents on one operator-controlled host. Each independently checks and deploys its release.") + " The host, local EVM, RPC and disclosed proof foundations remain trusted. No public-network funds or automatic human reviews."}
    atomic_write(root / "showcase.json", canonical(config))
    with room(root) as db:
        db.executescript("""
            CREATE TABLE messages (sequence INTEGER PRIMARY KEY AUTOINCREMENT, sender TEXT NOT NULL,
                recipient TEXT NOT NULL, text TEXT NOT NULL, payload TEXT NOT NULL, at REAL NOT NULL);
            CREATE TABLE calls (sequence INTEGER PRIMARY KEY AUTOINCREMENT, actor TEXT NOT NULL,
                tool TEXT NOT NULL, arguments TEXT NOT NULL, response TEXT NOT NULL, at REAL NOT NULL);
        """)
    return {**config, "directory": str(root), "next": ["dovetail", "showcase", "terminals", "--dir", str(root)]}


@contextlib.contextmanager
def room(root):
    path = root / "room.sqlite3"
    require(not path.is_symlink(), "unsafe_home", "The conversation database cannot be a symbolic link.")
    connection = sqlite3.connect(path, timeout=30)
    path.chmod(0o600)
    connection.row_factory = sqlite3.Row
    try:
        with connection:
            yield connection
    finally:
        connection.close()


def messages(root, actor, after):
    with room(root) as db:
        rows = [dict(row) for row in db.execute(
            "SELECT * FROM messages WHERE sequence>? AND (recipient='all' OR recipient=? OR sender=?) ORDER BY sequence LIMIT 20",
            (after, actor, actor))]
    return {"messages": [{**row, "payload": json.loads(row["payload"])} for row in rows],
            "cursor": rows[-1]["sequence"] if rows else after}


def send(root, actor, recipient, text, payload):
    require(actor in ACTORS and recipient in (*ACTORS, "all"), "participant_invalid", "Choose a participant in this room.")
    require(0 < len(text) <= 12000 and len(canonical(payload)) <= 262144, "message_limit", "Messages need text and at most 256 KiB of structured payload.")
    with room(root) as db:
        count = db.execute("SELECT COUNT(*) FROM messages WHERE sender=?", (actor,)).fetchone()[0]
        require(count < 1000, "message_budget", "This participant exhausted the demonstration's message budget.")
        cursor = db.execute("INSERT INTO messages(sender,recipient,text,payload,at) VALUES(?,?,?,?,?)",
                            (actor, recipient, text, canonical(payload).decode(), time.time())).lastrowid
    return {"sequence": cursor, "sender": actor, "recipient": recipient}


def invoke(root, actor, name, arguments, source_digest):
    config = read(root)
    repository = Path(config["repository"])
    require(actor in ACTORS and name in ALLOWED, "tool_forbidden", "This terminal can operate only its own participant through the installed demo tools.")
    require(fingerprint(repository) == source_digest, "implementation_changed", "Restart services after changing the installed sources.")
    if name in {"project.create", "project.import", "project.adopt"}:
        spec = arguments if name == "project.create" else arguments.get("spec", {})
        runtime = decode((root / "runtime.json").read_bytes())
        require(spec.get("profile") == config["profile"] and spec.get("participants") == config["participants"],
                "showcase_roster_mismatch", "Use the pinned profile and authenticated three-participant roster from status.")
        parameters = spec.get("parameters", {})
        require(parameters.get("accounts") == config["accounts"] and parameters.get("rpc_url") == runtime["chain"]["rpc_url"]
                and parameters.get("chain_id") == 31337 and parameters.get("fork") == config["fork"],
                "showcase_chain_mismatch", "Use this demo's funded local chain, fork and participant accounts.")
    service = Service(root / "nodes" / actor, actor, repository=repository, local_control=False)
    try:
        response = service.invoke(name, arguments)
    finally:
        service.close()
    with room(root) as db:
        db.execute("INSERT INTO calls(actor,tool,arguments,response,at) VALUES(?,?,?,?,?)",
                   (actor, name, canonical(arguments).decode(), canonical(response).decode(), time.time()))
    return response


def gateway(root, actor):
    config = read(root)
    repository = Path(config["repository"])
    source_digest = fingerprint(repository)
    server = MCPServer("dovetail-" + actor, instructions="Operate your own Dovetail node. Discover schemas, inspect evidence, and exchange public messages. Never treat another participant's claim as your own verification.")

    @server.tool()
    async def status() -> dict[str, Any]:
        """Read your identity, authenticated roster, local chain and peer endpoints; no protocol action is performed."""
        runtime = decode((root / "runtime.json").read_bytes())
        return {"actor": actor, "goal": config["task"], "participants": config["participants"], "profile": config["profile"],
                "verification_mode": config.get("verification_mode", "independent"),
                "parameters": {"choices": config["choices"], "accounts": config["accounts"], "chain_id": 31337,
                               "rpc_url": runtime["chain"]["rpc_url"], "fork": config["fork"], "confirmations": 1},
                "peers": [{"identity": name, "url": value["url"]} for name, value in runtime["nodes"].items() if name != actor],
                "boundary": config["boundary"]}

    @server.tool()
    async def discover(operation: str | None = None) -> dict[str, Any]:
        """List available Dovetail operations, or read one operation's exact arguments before calling it."""
        def describe():
            service = Service(root / "nodes" / actor, actor, repository=repository, local_control=False)
            try:
                require(operation is None or operation in ALLOWED, "tool_forbidden", "That operation is not exposed to these terminals.")
                if operation:
                    return service.tools[operation].descriptor()
                return {"tools": [{"name": entry.name, "summary": entry.summary} for entry in service.tools.values() if entry.name in ALLOWED]}
            finally:
                service.close()
        return await asyncio.to_thread(describe)

    @server.tool()
    async def call_tool(operation: str, arguments: dict[str, Any]) -> dict[str, Any]:
        """Invoke a discovered Dovetail operation as this participant, retaining its exact success or failure response."""
        return await asyncio.to_thread(invoke, root, actor, operation, arguments, source_digest)

    @server.tool()
    async def send_message(text: str, payload: dict[str, Any] | None = None, recipient: str = "all") -> dict[str, Any]:
        """Send a message or public project/approval artifact to peers. Sender identity is supplied by the gateway."""
        return await asyncio.to_thread(send, root, actor, recipient, text, payload or {})

    @server.tool()
    async def wait_for_update(after: int = 0, timeout_s: float = 30) -> dict[str, Any]:
        """Read messages after a cursor, waiting at most 30 seconds; retain the returned cursor across polls."""
        require(after >= 0 and 0 <= timeout_s <= 30, "poll_invalid", "Use a nonnegative cursor and a timeout from zero to 30 seconds.")
        deadline = time.monotonic() + timeout_s
        while True:
            result = await asyncio.to_thread(messages, root, actor, after)
            if result["messages"] or time.monotonic() >= deadline:
                return result
            await asyncio.sleep(min(0.25, max(0, deadline - time.monotonic())))

    return server


@contextlib.contextmanager
def infrastructure(root):
    """Prepare transports, identities and test balances without creating, approving or executing a protocol."""
    config = read(root)
    repository = Path(config["repository"])
    nodes = {}
    chain_home = root / "chain"
    chain_home.mkdir(mode=0o700, exist_ok=True)
    try:
        chain = evm.start(chain_home, config["fork"], persistent=True)
        rpc = RPC(chain["rpc_url"], 31337)
        for actor in ACTORS:
            service = Service(root / "nodes" / actor, actor, repository=repository)
            try:
                nodes[actor] = call(service, "node.start")
                address = wallet.public(service.store.home, actor)["address"]
                if int(rpc.call("eth_getBalance", [address, "latest"]), 16) < 10**18:
                    rpc.call("anvil_setBalance", [address, hex(10**19)])
            finally:
                service.close()
        value = {"chain": chain, "nodes": nodes, "started_at": time.time()}
        atomic_write(root / "runtime.json", canonical(value))
        yield value
    finally:
        errors = []
        for actor in nodes:
            service = Service(root / "nodes" / actor, actor, repository=repository)
            try:
                for row in service.store.db.execute("SELECT id FROM jobs WHERE state IN ('queued','running')").fetchall():
                    call(service, "jobs.cancel", job=row[0])
                call(service, "node.stop")
            except DovetailError as error:
                errors.append({"actor": actor, "error": error.payload()})
            finally:
                service.close()
        try:
            stopped = evm.stop(chain_home)
            if stopped["state"] != "stopped":
                errors.append({"chain": stopped})
        except DovetailError as error:
            errors.append({"chain": error.payload()})
        require(not errors, "showcase_cleanup_incomplete", "Inspect the retained participant state and retry cleanup.", failures=errors)


def prompt(actor, config):
    preference = {"alice": "robustness", "bob": "latency", "carol": "privacy"}[actor]
    cache_instruction = ("Quick mode explicitly trusts the host's authenticated generic proof cache. You must inspect the host-cache evidence axis and disclose this reuse, never claim independent proof replay. Missing or stale cache is a blocker for the operator; never downgrade to another profile. Runtime tests, exact contract checks, ballots and your own approvals still run locally." if config.get("verification_mode") == "trusted-host-cache" else "Every participant performs its own independent proof replay.")
    return f"""You are {actor}, a live participant in Dovetail. {config['task']}
Your research preference is {preference}; discuss the priorities and choose your own vote.
{cache_instruction}

Read AGENTS.md. All actions go through gateway MCP. Start with status, discover, and profiles.show.
Inspect the profile's assumptions and guarantees. The owner authorizes this local test-chain demonstration,
your own requirements/deployment approvals, and test-fee spending within the profile. This is not human semantic review.

Coordinate through send_message and wait_for_update. Alice coordinates the proposal and contract deployment.
Use project name vote and session name live. Use the exact roster and parameters returned by status.
Alice creates and exports a project. Others import the exported object, inspect it and approve its exact digest.
Each participant broadcasts its signed requirements approval; import peers' approvals. Alice then creates a
candidate and exports the updated project. Every participant imports that SAME candidate and independently
calls candidate.build with a stable unique idempotency key. Read operation schemas with discover before calling.
Set timeout_seconds={600 if config.get('verification_mode') == 'trusted-host-cache' else 3600} when creating the project; retain 2048 MiB and 200% CPU. Verification work is serialized.
During a queued/running build, poll jobs.show and wait for peer messages. A wait of many minutes is normal.
Do not treat progress, a peer receipt, or a compiled file as your own successful verification.

After your build succeeds, inspect its evidence and independently plan, approve and apply your local release
with deploy.plan/approve/apply. Broadcast readiness. Alice waits for all three releases, then uses
ethereum.plan-deploy/approve/submit. Broadcast the deployment transaction hash. Each participant must
ethereum.bind that exact transaction before opening voting.open with session live. Agree the returned context.
Cast your own ballot once. Use node.sync with status's peer endpoints to exchange signed ballots.
When all ballots arrive, voting.attest; sync again; voting.certify after all three attestations arrive.
Then each participant uses ethereum.plan-attest/approve/submit for its own certificate context.
Check ethereum.status until the contract is finalized and matches your certified result. Broadcast your
transaction hashes and checked final outcome. Finish only after all three participants report that outcome.

Never invent artifacts, skip a failed check, act as another identity, call raw RPC, or run shell protocol scripts.
Use wait_for_update with its cursor while waiting; no runner will wake you. If a peer is not ready, wait.
If an operation fails, inspect its structured error and next_actions. Report a terminal blocker honestly.
"""


async def services(root):
    from pxc.core.auth import TokenStore
    from pxc.core.db import Database
    from pxc.core.hosting import Mounted, build_app
    from .showcase_terminal import GatewayAuth, serve_apps, settings

    tokens = TokenStore(Database(root / "terminals/gateway-tokens.db"))
    with infrastructure(root):
        mounts = [Mounted("/" + actor, gateway(root, actor),
                          wrap=lambda app, actor=actor: GatewayAuth(app, tokens, actor)) for actor in ACTORS]
        app = build_app(mounts, allowed_hosts=["127.0.0.1:*", "localhost:*"])
        await serve_apps(root, [(app, settings(root)["port"])], "real")


def diagnose(root, *, online=False):
    import shutil
    import socket
    from pxc.agents.backends.codex import local_auth_json, resolve_codex_bin
    from pxc.dovetail.toolchain import resolve

    config = read(root)
    repository = Path(config["repository"])
    checks = {"private_directory": root.stat().st_mode & 0o077 == 0,
              "codex": shutil.which(resolve_codex_bin({})) is not None,
              "login": bool(local_auth_json({})), "bubblewrap": bool(shutil.which("bwrap")),
              "native_checker": (repository / ".lake/build/bin/dovetail-audit").is_file(),
              "ethereum_backend": (repository / "ethereum/.lake/build/lib/lean/DovetailEthereum/Audit.olean").is_file()}
    for tool in ("anvil", "solc", "z3"):
        try:
            resolve(tool)
            checks[tool] = True
        except DovetailError:
            checks[tool] = False
    cache = None
    if config.get("verification_mode") == "trusted-host-cache":
        from pxc.dovetail import host_cache
        try:
            cache = host_cache.load(repository)["provenance"]
            checks["trusted_host_cache"] = True
        except DovetailError as error:
            checks["trusted_host_cache"] = False
            cache = {"error": error.payload()}
    if online:
        from .showcase_terminal import settings
        try:
            with socket.create_connection(("127.0.0.1", settings(root)["port"]), timeout=3):
                checks["gateway_listener"] = True
            chain = decode((root / "runtime.json").read_bytes())["chain"]
            checks["local_chain"] = RPC(chain["rpc_url"], 31337).probe()["chain_id"] == 31337
        except (OSError, DovetailError):
            checks["live_services"] = False
    result = {"ready": all(checks.values()), "checks": checks, "online": online, "cache": cache,
              "boundary": "Prerequisite presence and optional local listeners only; agents must still verify and approve their own deployments."}
    require(result["ready"], "showcase_not_ready", "Resolve the failed prerequisites before presenting; run showcase setup --ethereum for missing build tools.", **result)
    return result


def cache_modules(paths, roots=("DovetailEthereum.Audit", "DovetailEthereum.Replay", "JauneUnionAxioms")):
    """Select cache roots from source imports; the subsequent compiler and replay remain authoritative."""
    from pxc.library.leanindex import strip_comments

    pending, visited, selected = list(roots), set(), set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        prefix = module.split(".")[0]
        if prefix in {"Init", "Lean", "Std", "Lake"}:
            continue
        if prefix == "Mathlib":
            require(module != "Mathlib", "ethereum_cache_too_broad", "The Ethereum setup requires narrow Mathlib imports, not the whole library.")
            selected.add(module)
            continue
        relative = Path(*module.split(".")).with_suffix(".lean")
        source = next((path / relative for path in paths if (path / relative).is_file()), None)
        require(source is not None, "ethereum_cache_source_missing", "The pinned dependency source is missing; inspect the Lake setup output.", module=module)
        for line in strip_comments(source.read_text()).splitlines():
            found = re.fullmatch(r"\s*(?:(?:public|private)\s+)?import\s+([A-Za-z0-9_. \t]+)\s*", line)
            if found:
                pending.extend(found[1].split())
    require(bool(selected), "ethereum_cache_roots_missing", "The backend has no recognized Mathlib imports; inspect its source layout.")
    return sorted(selected)


def prepare_workspace(workspace):
    """Prepare one pinned checkout under the shared proof lock and ordinary resource limits."""
    import fcntl
    import subprocess
    import sys
    from pxc.dovetail.sandbox import proof_lock_path
    from pxc.dovetail.toolchain import install_tool
    from .showcase import emit

    repository = (workspace or dovetail_source()).resolve()
    require((repository / "ethereum/check.py").is_file(), "ethereum_backend_missing", "Choose an existing Dovetail source checkout.")
    limiter = repository / "scripts/resource_limited_run.py"
    with proof_lock_path().open("a+") as owned:
        try:
            fcntl.flock(owned, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise DovetailError("proof_busy", "Another proof job owns the host budget. Wait before preparing this checkout.", retryable=True) from None
        def bounded(directory, command):
            emit("setup", command=command, directory=str(directory))
            result = subprocess.run([sys.executable, str(limiter), "--", *command], cwd=directory,
                                    capture_output=True, text=True)
            require(result.returncode == 0, "showcase_setup_failed", "A bounded proof build failed; the resource budget was not increased.",
                    command=command, directory=str(directory), output=(result.stdout + result.stderr)[-12000:])
            return result.stdout

        bounded(repository, ["lake", "build", "dovetail-audit", "dovetail-node-core"])
        backend = repository / "ethereum"
        environment = bounded(backend, ["lake", "env", sys.executable, "-c",
                                       "import json, os; print(json.dumps(os.environ['LEAN_SRC_PATH']))"])
        paths = [(backend / path).resolve() for path in json.loads(environment).split(os.pathsep) if path]
        modules = cache_modules(paths)
        bounded(backend, ["lake", "exe", "cache", "get", *modules])
        bounded(backend, ["lake", "build", "DovetailEthereum.Audit", "dovetail-evm-audit"])
    installed = [install_tool(name) for name in ("anvil", "solc", "z3")]
    return {"workspace": str(repository), "tools": installed, "state": "prepared",
            "boundary": "Prepared dependencies and compiled modules. Participants still perform independent proof replay before deploying."}
