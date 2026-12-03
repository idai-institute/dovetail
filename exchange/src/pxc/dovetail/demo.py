"""Resumable, operator-controlled demonstrations using the public Dovetail tools."""
from __future__ import annotations

import fcntl
import os
import secrets
import sys
import time
from contextlib import ExitStack, contextmanager
from typing import Literal

from pydantic import Field

from .encoding import canonical, decode
from .errors import DovetailError, require
from .models import Contract, Name
from .remote import RemoteNode, Target
from .store import atomic_write

PARTICIPANTS = ("alice", "bob", "carol")
BOUNDARY = ("Three separate node processes, keys, stores and independent builds on one host, controlled by one demo operator. "
            "This demonstrates the protocol and verification flow, not isolation from a malicious host operator. "
            "Ballots are public; any participant can prevent completion by withholding its ballot or attestation.")
REMOTE_BOUNDARY = ("Three separately configured Linux hosts, keys, stores and independent builds controlled by one demo operator over SSH. "
                   "Host identities are self-reported, not remotely attested. The operator relays public signed messages and can withhold them. "
                   "Ballots are public; any participant can prevent completion by withholding its ballot or attestation.")
SIMULATION_BOUNDARY = ("Single-machine simulation: three local participant environments with separate processes, keys, stores and independent builds. "
                       "The controller invokes each participant's CLI and relays signed public messages through real HTTP node endpoints. "
                       "This tests protocol behavior under injected faults, not isolation from the host administrator. "
                       "Ballots are public and any participant can prevent completion by withholding.")


class DemoArgs(Contract):
    demo: Name


class CreateArgs(DemoArgs):
    scenario: Literal["voting", "ethereum", "research"] = "voting"
    accept_demo_assumptions: Literal[True]
    targets: dict[Literal["alice", "bob", "carol"], Target] | None = None
    simulate_network: bool = False


class AdvanceArgs(DemoArgs):
    autoplay: bool = False


class CastArgs(DemoArgs):
    participant: Literal["alice", "bob", "carol"]
    choice: int = Field(ge=0, le=2)


class NetworkArgs(DemoArgs):
    blocked: list[Literal["alice", "bob", "carol"]] = Field(max_length=3)


class NodeArgs(DemoArgs):
    participant: Literal["alice", "bob", "carol"]
    action: Literal["start", "stop"]


class InspectArgs(DemoArgs):
    participant: Literal["alice", "bob", "carol"]
    tool: Literal["project.show", "jobs.show", "jobs.log", "events.list", "deploy.show", "voting.status", "ethereum.status", "ethereum.assurance", "node.status", "evidence.show", "artifacts.read", "release.export", "research.compare", "source.read", "library.submission", "library.export"]
    arguments: dict = Field(default_factory=dict)


def call(service, name, **arguments):
    response = service.invoke(name, arguments)
    if not response["ok"]:
        error = response["error"]
        raise DovetailError(error["code"], error["message"], details={"tool": name, **error.get("details", {})},
                            next_actions=error.get("next_actions"), retryable=error.get("retryable", False))
    return response["result"]


def snapshot(state):
    return {key: state[key] for key in ("demo", "scenario", "profile", "phase", "choices", "nodes", "context", "certificate", "chain",
            "spec_digest", "assumptions", "simulation", "hosts", "blocked", "research", "submission", "cleanup_errors", "events", "error", "updated_at", "boundary") if key in state}


def placement_boundary(state):
    if state.get("simulation"):
        return SIMULATION_BOUNDARY
    return REMOTE_BOUNDARY if state.get("targets") else BOUNDARY


def install(service):
    root = service.store.home / "demos"

    @contextmanager
    def locked():
        require(service.local_control, "local_control_required", "Demo orchestration is restricted to the local operator.")
        require(not root.is_symlink(), "unsafe_home", "Demo storage cannot be a symbolic link.")
        root.mkdir(mode=0o700, exist_ok=True)
        with os.fdopen(os.open(root / "lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600), "a+") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX)
            yield

    def load(identity):
        directory = root / identity
        require(not directory.is_symlink(), "unsafe_home", "Demo directory cannot be a symbolic link.")
        path = directory / "state.json"
        require(not path.is_symlink() and path.is_file(), "demo_missing", "Create this demo first.")
        value = decode(path.read_bytes())
        require(value["operator"] == service.actor, "forbidden", "Select the operator identity that created this demo.")
        value.setdefault("profile", "ethereum-ballot-v1" if value["scenario"] == "ethereum" else "voting-unanimous-v1")
        return value

    def save(state):
        state["updated_at"] = time.time()
        atomic_write(root / state["demo"] / "state.json", canonical(state))
        atomic_write(root / state["demo"] / "viewer.json", canonical(snapshot(state)))

    def event(state, message):
        state["events"] = [*state["events"], {"at": time.time(), "message": message}][-100:]

    @contextmanager
    def participants(state):
        from .service import Service

        with ExitStack() as stack:
            nodes = {}
            for name in PARTICIPANTS:
                if state.get("targets"):
                    target = Target.model_validate(state["targets"][name])
                    node = RemoteNode(target, target.home.rstrip("/") + "/dovetail-pilots/" + state["instance"] + "/" + name, name)
                else:
                    node = Service(root / state["demo"] / name, name, repository=service.repository)
                stack.callback(node.close)
                nodes[name] = node
            yield nodes

    def create(args):
        from .verification import fingerprint

        with locked():
            require(not args.simulate_network or (args.targets is None and args.scenario == "voting"),
                    "demo_targets_invalid", "Network simulation uses three local voting participants; omit SSH targets.")
            targets = {name: target.model_dump() for name, target in args.targets.items()} if args.targets is not None else None
            if args.simulate_network:
                targets = {name: Target(repository=str(service.repository), python=sys.executable,
                            home=str(root / args.demo / "simulated")).model_dump() for name in PARTICIPANTS}
            require(targets is None or (set(targets) == set(PARTICIPANTS) and args.scenario == "voting"),
                    "demo_targets_invalid", "A remote voting demo requires exactly Alice, Bob and Carol; Ethereum demos currently run locally.")
            directory = root / args.demo
            require(not directory.is_symlink(), "unsafe_home", "Demo directory cannot be a symbolic link.")
            if (directory / "state.json").exists():
                value = load(args.demo)
                require(value["scenario"] == args.scenario, "demo_conflict", "This demo name already identifies another scenario.")
                require(value.get("targets") == targets, "demo_conflict", "A demo's participant hosts cannot change after creation.")
                return snapshot(value)
            for path in root.glob("*/state.json"):
                require(decode(path.read_bytes())["phase"] == "stopped", "demo_busy", "Stop the previous demo before creating another; proof builds run serially.")
            directory.mkdir(mode=0o700, exist_ok=False)
            state = {"demo": args.demo, "scenario": args.scenario, "operator": service.actor, "phase": "new",
                "targets": targets, "instance": secrets.token_hex(16), "blocked": [], "simulation": args.simulate_network,
                "profile": "ethereum-ballot-v2" if args.scenario == "ethereum" else "voting-unanimous-v1",
                "source_digest": fingerprint(service.repository),
                "choices": ["replication", "latency", "privacy"] if args.scenario == "research" else ["robustness", "latency", "privacy"],
                "nodes": {name: {"state": "pending", "choice": None} for name in PARTICIPANTS},
                "events": [], "error": None,
                "chain": {"network": "disposable local EVM", "chain_id": 31337, "fork": "amsterdam"} if args.scenario == "ethereum" else None}
            state["boundary"] = placement_boundary(state)
            event(state, "Demo created. The operator will approve the disclosed assumptions for all three demo identities.")
            save(state)
            return snapshot(state)

    def setup(state, nodes):
        if state.get("targets"):
            hosts = {}
            for name, node in nodes.items():
                doctor = call(node, "system.doctor")
                require(doctor["ready_to_attempt_proof_jobs"] and doctor["platform"] == "Linux",
                        "demo_host_not_ready", "Prepare the participant's sandbox and proof dependencies before continuing.", participant=name, doctor=doctor)
                implementation = call(node, "implementation.show")
                require(implementation["source_digest"] == state["source_digest"], "demo_source_mismatch",
                        "Every participant must independently check the same installed source inventory.", participant=name)
                hosts[name] = {**doctor["host"], "architecture": doctor["architecture"]}
            require(state.get("simulation") or (all(host["boot_identity"] for host in hosts.values())
                    and len({host["boot_identity"] for host in hosts.values()}) == 3),
                    "demo_hosts_not_distinct", "The three-host pilot requires three distinct Linux kernel boot identities.")
            state["hosts"] = hosts
        alice = nodes["alice"]
        roster = []
        for name, node in nodes.items():
            found = node.invoke("identity.show", {"identity": name})
            roster.append(found["result"] if found["ok"] else call(node, "identity.create", identity=name))
        parameters = {"choices": state["choices"]}
        if state["scenario"] == "ethereum":
            accounts = {}
            for name, node in nodes.items():
                found = node.invoke("wallet.show")
                accounts[name] = (found["result"] if found["ok"] else call(node, "wallet.create"))["address"]
            strict = state["profile"] == "ethereum-ballot-v2"
            chain = call(alice, "evm.start", **({"fork": state["chain"]["fork"]} if strict else {}))
            parameters.update(chain_id=31337, rpc_url=chain["rpc_url"], accounts=accounts)
            if strict:
                parameters["fork"] = state["chain"]["fork"]
        profile = state["profile"]
        description = call(alice, "profiles.show", profile=profile)
        found = alice.invoke("project.show", {"project": "vote"})
        project = found["result"] if found["ok"] else call(alice, "project.create", project="vote", profile=profile,
            goal=("Three laboratories select the next shared experiment: replication, latency or privacy."
                  if state["scenario"] == "research" else "Choose which improvement to research next: robustness, latency or privacy."), participants=roster,
            parameters=parameters, accepted_assumptions=list(description["assumptions"]))
        require(project["specification"]["profile"] == profile, "demo_profile_mismatch", "The demo's pinned profile differs from its existing project.")
        state.update(spec_digest=project["spec_digest"], assumptions=description["assumptions"],
                     boundary=placement_boundary(state) + " " + " ".join(description["boundaries"]))
        for name, node in nodes.items():
            if name != "alice":
                call(node, "project.import", **call(alice, "project.export", project="vote"))
            approval = call(node, "requirements.approve", project="vote", spec_digest=project["spec_digest"])["approval"]
            call(alice, "requirements.import-approval", project="vote", approval=approval)
        if not project["candidate_digest"]:
            call(alice, "candidate.create", project="vote")
        exported = call(alice, "project.export", project="vote")
        for node in nodes.values():
            call(node, "project.import", **exported)
        if state["scenario"] == "ethereum":
            call(alice, "evm.fund", project="vote")
        state["phase"] = "building"
        event(state, "All three demo identities approved the same specification. Independent builds run one at a time.")

    def build(state, nodes):
        for name, node in nodes.items():
            summary = state["nodes"][name]
            if "release_digest" in summary:
                continue
            if "job" not in summary:
                summary["job"] = call(node, "candidate.build", project="vote", idempotency_key="demo-first-build")["id"]
                summary["state"] = "building"
                event(state, name + " started an independent proof check and executable build.")
                return
            job = call(node, "jobs.show", job=summary["job"])
            summary["job_state"] = job["state"]
            summary["progress"] = job.get("progress")
            if job.get("interrupted"):
                call(node, "jobs.recover", job=summary["job"])
                call(node, "jobs.start", job=summary["job"])
                return
            if job["state"] in {"queued", "running"}:
                if job["state"] == "queued":
                    call(node, "jobs.start", job=summary["job"])
                return
            require(job["state"] == "succeeded", "demo_build_failed", "An independent build failed; inspect the participant's job evidence before starting a fresh demo.", participant=name, job=summary["job"], error=job.get("error"))
            receipt = job["result"]["receipt"]
            summary["verification"] = {key: receipt[key] for key in ("spec_digest", "candidate_digest", "axes")}
            summary["verification"]["receipt_digest"] = job["result"]["receipt_digest"]
            if state["profile"] == "ethereum-ballot-v2":
                assurance = call(node, "ethereum.assurance", project="vote")
                require(assurance["complete_registry_refinement"] and assurance["local_release"]
                        and assurance["local_release"]["status"] == "verified",
                        "demo_proof_missing", "The strict demo requires each participant's checked bytecode proof before deployment.")
                proof = assurance["local_release"]
                artifact = call(node, "artifacts.read", project="vote", digest=proof["proof_artifact_digest"])["json"]
                summary["verification"]["ethereum"] = {**proof, "claims": len(assurance["available_claims"]),
                    "covered_forks": assurance["covered_forks"], "runtime_code_hash": artifact["runtime_code_hash"]}
            summary.update(state="verified", release_digest=job["result"]["release_digest"])
            event(state, name + " independently verified and built its release.")
            return
        state["phase"] = "deploying"

    def deploy(state, nodes):
        for name, node in nodes.items():
            summary = state["nodes"][name]
            if "url" in summary:
                continue
            if "deployment_plan" not in summary:
                summary["deployment_plan"] = call(node, "deploy.plan", project="vote", release_digest=summary["release_digest"])["plan_digest"]
                save(state)
            plan = summary["deployment_plan"]
            call(node, "deploy.approve", project="vote", plan_digest=plan)
            call(node, "deploy.apply", project="vote", plan_digest=plan)
            summary.update(state="running", url=call(node, "node.start")["url"])
            event(state, name + " deployed its own checked release and started its node.")
            return
        state["phase"] = "binding" if state["scenario"] == "ethereum" else "opening"

    def transact(state, node, key, action, **arguments):
        plans = state.setdefault("transaction_plans", {})
        if key not in plans:
            plans[key] = call(node, "ethereum.plan-" + action, project="vote", **arguments)["plan_digest"]
            save(state)
        plan = plans[key]
        call(node, "ethereum.approve", project="vote", plan_digest=plan)
        return call(node, "ethereum.submit", project="vote", plan_digest=plan)

    def gossip(state, nodes):
        blocked = set(state.get("blocked", []))
        if state.get("targets"):
            messages = {name: call(node, "node.exchange", context=state["context"])["messages"]
                        for name, node in nodes.items() if name not in blocked}
            for name, node in nodes.items():
                if name in blocked:
                    continue
                for sender, batch in messages.items():
                    if sender != name and batch:
                        received = call(node, "node.exchange", context=state["context"], messages=batch)["delivery"]["accepted"]
                        require(all(item["ok"] for item in received), "demo_message_rejected", "A participant rejected a relayed message.", participant=name)
            return not blocked
        for name, node in nodes.items():
            if name in blocked:
                continue
            peers = [{"identity": peer, "url": summary["url"]} for peer, summary in state["nodes"].items() if peer != name and peer not in blocked]
            if not peers:
                continue
            result = call(node, "node.sync", context=state["context"], peers=peers)
            require(all("error" not in peer for peer in result["peers"]), "demo_peer_unavailable", "A demo node is unreachable; advance again after inspecting node status.", peers=result["peers"])
        return not blocked

    def cast_one(state, nodes, participant, choice):
        require(state["phase"] == "voting", "demo_not_voting", "Ballots can be cast when the verified demo reaches voting.")
        call(nodes[participant], "voting.cast", context=state["context"], choice=choice)
        state["nodes"][participant]["choice"] = choice
        event(state, participant + " signed a public ballot for " + state["choices"][choice] + ".")

    def advance(args):
        from .verification import fingerprint

        with locked():
            state = load(args.demo)
            require(state["phase"] not in {"stopped", "stopping"}, "demo_stopped", "Finish demo.stop before creating a fresh demo name; retained evidence remains available.")
            require(state["source_digest"] == fingerprint(service.repository), "demo_source_changed", "Installed sources changed; stop this demo and create a fresh one.")
            try:
                state["error"] = None
                with participants(state) as nodes:
                    phase = state["phase"]
                    alice = nodes["alice"]
                    if phase in {"binding", "opening", "voting", "attesting", "certifying", "anchoring"}:
                        for name, node in nodes.items():
                            if not state["nodes"][name].get("paused"):
                                state["nodes"][name]["url"] = call(node, "node.start")["url"]
                    if phase == "new" and state["scenario"] == "research":
                        from .research_demo import advance as research_advance
                        if research_advance(alice, state, call, event):
                            setup(state, nodes)
                    elif phase == "new":
                        setup(state, nodes)
                    elif phase == "building":
                        build(state, nodes)
                    elif phase == "deploying":
                        deploy(state, nodes)
                    elif phase == "binding":
                        transaction = transact(state, alice, "deploy", "deploy")
                        call(alice, "evm.mine", blocks=1)
                        for node in nodes.values():
                            call(node, "ethereum.bind", project="vote", transaction_hash=transaction["transaction_hash"])
                        state["chain"].update(deployment_transaction=transaction["transaction_hash"])
                        state["phase"] = "opening"
                        event(state, "Each participant checked the deployed contract on the disposable local Ethereum chain.")
                    elif phase == "opening":
                        contexts = [call(node, "voting.open", project="vote", session="demo")["context"] for node in nodes.values()]
                        require(len(set(contexts)) == 1, "demo_context_mismatch", "Participants derived different session identities.")
                        state.update(context=contexts[0], phase="voting")
                        event(state, "Voting is open. A missing ballot keeps the result uncertified.")
                    elif phase == "voting":
                        missing = [name for name in PARTICIPANTS if state["nodes"][name]["choice"] is None]
                        if missing and args.autoplay:
                            name = missing[0]
                            cast_one(state, nodes, name, 0 if name == "alice" else 1)
                        elif not missing:
                            if gossip(state, nodes):
                                state["phase"] = "attesting"
                    elif phase == "attesting":
                        for node in nodes.values():
                            call(node, "voting.attest", context=state["context"])
                        if gossip(state, nodes):
                            state["phase"] = "certifying"
                            event(state, "All three participants attested the exact signed ballots and tally.")
                    elif phase == "certifying":
                        certificates = [call(node, "voting.certify", context=state["context"]) for node in nodes.values()]
                        require(len({value["certificate_digest"] for value in certificates}) == 1, "demo_certificate_mismatch", "Nodes produced different certificates.")
                        state["certificate"] = {key: certificates[0][key] for key in ("certificate_digest", "winner")}
                        state["phase"] = {"ethereum": "anchoring", "research": "submitting"}.get(state["scenario"], "complete")
                        event(state, "All nodes independently accepted the same certificate: " + state["choices"][certificates[0]["winner"]] + " wins.")
                    elif phase == "anchoring":
                        for name, node in nodes.items():
                            if "transaction_hash" not in state["nodes"][name]:
                                transaction = transact(state, node, "attest-" + name, "attest", context=state["context"])
                                state["nodes"][name]["transaction_hash"] = transaction["transaction_hash"]
                                event(state, name + " submitted its certificate attestation to the local chain.")
                                break
                        else:
                            call(alice, "evm.mine", blocks=1)
                            results = [call(node, "ethereum.status", project="vote") for node in nodes.values()]
                            require(all(value["finalized"] and value["winning_choice"] == state["certificate"]["winner"] for value in results)
                                    and len({value["result_root"] for value in results}) == 1,
                                    "demo_chain_mismatch", "The contract has not finalized the independently checked result.")
                            state["chain"].update(finalized=True, result_root=results[0]["result_root"], winning_choice=results[0]["winning_choice"])
                            state["phase"] = "complete"
                            event(state, "The local Ethereum contract finalized the same certified result.")
                    elif phase == "submitting":
                        from .research_demo import submit
                        state["submission"] = submit(alice, state, call)
                        state["phase"] = "complete"
                        event(state, "Prepared an unchecked library proposal and review patch. Publication and library acceptance remain separate explicit steps.")
            except DovetailError as error:
                state["error"] = error.payload()
                save(state)
                raise
            save(state)
            return snapshot(state)

    def cast(args):
        from .verification import fingerprint

        with locked():
            state = load(args.demo)
            require(state["source_digest"] == fingerprint(service.repository), "demo_source_changed", "Installed sources changed; create a fresh demo before signing ballots.")
            with participants(state) as nodes:
                cast_one(state, nodes, args.participant, args.choice)
            save(state)
            return snapshot(state)

    def network(args):
        with locked():
            state = load(args.demo)
            require(state["phase"] in {"voting", "attesting"}, "demo_not_voting", "Inject a relay partition during voting or attestation.")
            state["blocked"] = sorted(set(args.blocked))
            event(state, "Operator relay partition: " + (", ".join(state["blocked"]) or "healed") + ". This does not change host networking.")
            save(state)
            return snapshot(state)

    def node_control(args):
        with locked():
            state = load(args.demo)
            require(state["phase"] in {"voting", "attesting"}, "demo_not_voting", "Exercise node restarts during voting or attestation.")
            with participants(state) as nodes:
                result = call(nodes[args.participant], "node." + args.action)
            state["nodes"][args.participant].update(paused=args.action == "stop", state=result["state"])
            event(state, args.participant + " node " + args.action + " requested; signing locks are retained.")
            save(state)
            return snapshot(state)

    def status(args):
        with locked():
            return snapshot(load(args.demo))

    def inspect(args):
        with locked():
            state = load(args.demo)
            with participants(state) as nodes:
                return call(nodes[args.participant], args.tool, **args.arguments)

    def stop(args):
        with locked():
            state = load(args.demo)
            pending = False
            errors = {}
            with participants(state) as nodes:
                for name, node in nodes.items():
                    try:
                        jobs = [state["nodes"][name]["job"]] if "job" in state["nodes"][name] else []
                        if name == "alice":
                            jobs += list(state.get("research", {}).get("jobs", {}).values())
                        for project in (["vote", "research"] if name == "alice" and state["scenario"] == "research" else ["vote"]):
                            cursor = 0
                            while True:
                                page = node.invoke("jobs.list", {"project": project, "after": cursor, "limit": 100})
                                if not page["ok"]:
                                    error = page["error"]
                                    if error["code"] in {"identity_missing", "project_missing"}:
                                        break
                                    raise DovetailError(error["code"], error["message"], retryable=error.get("retryable", False))
                                jobs += [job["id"] for job in page["result"]["jobs"]]
                                if len(page["result"]["jobs"]) < 100:
                                    break
                                cursor = page["result"]["cursor"]
                        for identity in sorted(set(jobs)):
                            job = call(node, "jobs.show", job=identity)
                            if job["state"] in {"queued", "running"}:
                                job = call(node, "jobs.cancel", job=job["id"])
                            pending = pending or job["worker_active"]
                        stopped = call(node, "node.stop")
                        pending = pending or stopped["state"] != "stopped"
                    except DovetailError as error:
                        errors[name] = error.payload()
                        pending = True
                if state["scenario"] == "ethereum":
                    try:
                        chain = call(nodes["alice"], "evm.stop")
                        pending = pending or chain["state"] != "stopped"
                    except DovetailError as error:
                        errors["evm"] = error.payload()
                        pending = True
            state["cleanup_errors"] = errors
            state["phase"] = "stopping" if pending else "stopped"
            if not pending:
                for summary in state["nodes"].values():
                    summary["state"] = "stopped"
                event(state, "Demo processes stopped. Evidence and participant signing locks are retained.")
            save(state)
            return snapshot(state)

    for name, arguments, handler, summary, read_only in (
        ("demo.create", CreateArgs, create, "Create a private voting, local-Ethereum or research-to-library demo with three operator-controlled participants; explicitly acknowledge demo assumptions.", False),
        ("demo.advance", AdvanceArgs, advance, "Advance one durable demo step or poll its current build. Autoplay explicitly casts scripted demo ballots.", False),
        ("demo.cast", CastArgs, cast, "As demo operator, cast one participant's irreversible signed ballot using a choice index from demo.status.", False),
        ("demo.network", NetworkArgs, network, "Simulate dropped relay messages for selected participants; an empty blocked list heals the partition.", False),
        ("demo.node", NodeArgs, node_control, "Stop or restart one owned demo node during voting, retaining signing locks.", False),
        ("demo.status", DemoArgs, status, "Read the demo's last recorded progress, certificate and local-chain result.", True),
        ("demo.inspect", InspectArgs, inspect, "Inspect a demo participant's project, proof job, evidence or protocol state through an allowlisted read-only Dovetail tool.", True),
        ("demo.stop", DemoArgs, stop, "Stop owned demo nodes/EVM and cancel their builds, retaining evidence and signing locks.", False),
    ):
        service.register(name, arguments, handler, summary, read_only)
