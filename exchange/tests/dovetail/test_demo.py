"""Exercise real orchestration, withholding, restart and the read-only presentation boundary."""
from __future__ import annotations

import os
import time
import copy
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from pxc.dovetail.demo import call
from pxc.dovetail.demo_viewer import create_app
from pxc.dovetail.encoding import canonical, decode
from pxc.dovetail.service import Service
from pxc.dovetail.remote import RemoteNode, Target

REPO = Path(__file__).resolve().parents[3]


@pytest.fixture
def service(tmp_path):
    value = Service(tmp_path / "demo-home", repository=REPO)
    yield value
    value.close()


def create(service, scenario="voting"):
    return call(service, "demo.create", demo="live", scenario=scenario, accept_demo_assumptions=True)


def test_demo_requires_explicit_local_operator_and_serial_ownership(service):
    assert service.invoke("demo.create", {"demo": "live"})["error"]["code"] == "invalid_arguments"
    service.local_control = False
    assert service.invoke("demo.create", {"demo": "live", "accept_demo_assumptions": True})["error"]["code"] == "local_control_required"
    service.local_control = True
    assert create(service)["phase"] == "new"
    assert create(service)["phase"] == "new"
    assert service.invoke("demo.create", {"demo": "other", "accept_demo_assumptions": True})["error"]["code"] == "demo_busy"
    service.actor = "other"
    assert service.invoke("demo.status", {"demo": "live"})["error"]["code"] == "forbidden"
    service.actor = None
    assert call(service, "demo.stop", demo="live")["phase"] == "stopped"
    assert call(service, "demo.stop", demo="live")["phase"] == "stopped"
    assert call(service, "demo.create", demo="other", accept_demo_assumptions=True)["phase"] == "new"


def test_viewer_has_no_control_or_secret_routes(service):
    create(service)
    client = TestClient(create_app(service.store.home / "demos/live/viewer.json"))
    assert client.get("/").status_code == 200
    status = client.get("/status")
    assert status.status_code == 200 and status.json()["phase"] == "new"
    assert "operator" not in status.json() and "source_digest" not in status.json()
    assert status.headers["Cache-Control"] == "no-store"
    assert "frame-ancestors 'none'" in status.headers["Content-Security-Policy"]
    assert client.post("/status", json={"phase": "complete"}).status_code == 405
    for path in ("/tools/call", "/keys/alice.ed25519", "/state.sqlite3", "/openapi.json"):
        assert client.get(path).status_code == 404
    assert "textContent" in client.get("/demo.js").text


def test_stop_waits_for_the_worker_to_exit_before_allowing_another_demo(service, monkeypatch):
    create(service)
    path = service.store.home / "demos/live/state.json"
    state = decode(path.read_bytes())
    state["nodes"]["alice"]["job"] = "job_" + "a" * 24
    path.write_bytes(canonical(state))
    invoke = Service.invoke
    alive = True

    def worker_state(node, name, arguments=None):
        if node.actor == "alice" and name in {"jobs.show", "jobs.cancel"}:
            return {"ok": True, "result": {"id": "job_" + "a" * 24, "state": "cancelled", "worker_active": alive}}
        return invoke(node, name, arguments)

    monkeypatch.setattr(Service, "invoke", worker_state)
    assert call(service, "demo.stop", demo="live")["phase"] == "stopping"
    assert service.invoke("demo.create", {"demo": "other", "accept_demo_assumptions": True})["error"]["code"] == "demo_busy"
    alive = False
    assert call(service, "demo.stop", demo="live")["phase"] == "stopped"
    assert call(service, "demo.create", demo="other", accept_demo_assumptions=True)["phase"] == "new"


def test_stop_continues_to_reachable_participants_when_one_host_is_down(service, monkeypatch):
    create(service)
    invoke = Service.invoke
    stopped = []

    def unavailable(node, name, arguments=None):
        if name == "node.stop":
            stopped.append(node.actor)
            if node.actor == "alice":
                return {"ok": False, "error": {"code": "participant_unavailable", "message": "SSH unavailable", "retryable": True}}
        return invoke(node, name, arguments)

    monkeypatch.setattr(Service, "invoke", unavailable)
    state = call(service, "demo.stop", demo="live")
    assert state["phase"] == "stopping" and "alice" in state["cleanup_errors"]
    assert stopped == ["alice", "bob", "carol"]
    assert service.invoke("demo.create", {"demo": "other", "accept_demo_assumptions": True})["error"]["code"] == "demo_busy"


def test_setup_survives_reopen_and_never_starts_builds_before_advance(service):
    create(service)
    assert call(service, "demo.advance", demo="live")["phase"] == "building"
    for name in ("alice", "bob", "carol"):
        node = Service(service.store.home / "demos/live" / name, name, repository=REPO)
        try:
            project = call(node, "project.show", project="vote")
            assert project["candidate_digest"]
            assert call(node, "jobs.list", project="vote")["jobs"] == []
        finally:
            node.close()
    assert call(service, "demo.stop", demo="live")["phase"] == "stopped"


def test_stop_discovers_a_job_whose_launch_reply_was_not_recorded(service):
    create(service)
    call(service, "demo.advance", demo="live")
    node = Service(service.store.home / "demos/live/alice", "alice", repository=REPO)
    try:
        job = call(node, "jobs.submit", project="vote", kind="build", idempotency_key="lost-reply")["job"]
        assert "job" not in call(service, "demo.status", demo="live")["nodes"]["alice"]
        assert call(service, "demo.stop", demo="live")["phase"] == "stopped"
        assert call(node, "jobs.show", job=job["id"])["state"] == "cancelled"
    finally:
        node.close()


def test_typed_inspection_accepts_the_nested_tool_argument(service):
    create(service)
    call(service, "demo.advance", demo="live")
    project = call(service, "demo.inspect", demo="live", participant="alice", tool="project.show", arguments={"project": "vote"})
    assert project["specification"]["profile"] == "voting-unanimous-v1"


@pytest.mark.parametrize("legacy", [False, True])
def test_ethereum_profile_is_pinned_and_old_demos_keep_v1(service, monkeypatch, legacy):
    from pxc.dovetail import demo

    state = create(service, "ethereum")
    assert state["profile"] == "ethereum-ballot-v2" and state["chain"]["fork"] == "amsterdam"
    if legacy:
        path = service.store.home / "demos/live/state.json"
        old = decode(path.read_bytes())
        del old["profile"]
        del old["chain"]["fork"]
        path.write_bytes(canonical(old))
    expected = "ethereum-ballot-v1" if legacy else "ethereum-ballot-v2"
    assert create(service, "ethereum")["profile"] == expected
    original = demo.call
    starts = []

    def without_chain(node, tool, **arguments):
        if tool == "evm.start":
            starts.append(arguments)
            return {"rpc_url": "http://127.0.0.1:8545"}
        if tool == "evm.fund":
            return {}
        return original(node, tool, **arguments)

    monkeypatch.setattr(demo, "call", without_chain)
    state = call(service, "demo.advance", demo="live")
    assert state["phase"] == "building" and state["profile"] == expected
    assert starts == ([{}] if legacy else [{"fork": "amsterdam"}])
    for name in ("alice", "bob", "carol"):
        node = Service(service.store.home / "demos/live" / name, name, repository=REPO)
        try:
            spec = call(node, "project.show", project="vote")["specification"]
            assert spec["profile"] == expected
            assert spec["parameters"].get("fork") == (None if legacy else "amsterdam")
        finally:
            node.close()


def test_full_progress_does_not_authorize_demo_deployment(service, monkeypatch):
    create(service, "ethereum")
    path = service.store.home / "demos/live/state.json"
    state = decode(path.read_bytes())
    state["phase"] = "building"
    state["nodes"]["alice"].update(state="building", job="job_" + "a" * 24)
    path.write_bytes(canonical(state))
    invoke = Service.invoke

    def running(node, tool, arguments=None):
        if tool == "jobs.show":
            return {"ok": True, "result": {"state": "running", "progress": {
                "stage": "evm-replay", "completed_modules": 226, "total_modules": 226,
                "informational_only": True}}}
        return invoke(node, tool, arguments)

    monkeypatch.setattr(Service, "invoke", running)
    state = call(service, "demo.advance", demo="live")
    assert state["phase"] == "building"
    assert state["nodes"]["alice"]["progress"]["completed_modules"] == 226
    assert all("release_digest" not in node for node in state["nodes"].values())


def test_strict_build_reporting_uses_installed_artifact_tool_and_checked_receipt(service, monkeypatch):
    create(service, "ethereum")
    path = service.store.home / "demos/live/state.json"
    state = decode(path.read_bytes())
    state["phase"] = "building"
    state["nodes"]["alice"].update(state="building", job="job_" + "a" * 24)
    path.write_bytes(canonical(state))
    invoke = Service.invoke
    observed = []

    def complete(node, tool, arguments=None):
        assert tool in node.tools, tool
        observed.append(tool)
        if tool == "jobs.show":
            return {"ok": True, "result": {"state": "succeeded", "result": {
                "receipt_digest": "1" * 64, "release_digest": "2" * 64,
                "receipt": {"spec_digest": "3" * 64, "candidate_digest": "4" * 64,
                            "axes": {"evm-refinement": {"status": "passed"}}}}}}
        if tool == "ethereum.assurance":
            return {"ok": True, "result": {"complete_registry_refinement": True,
                "available_claims": ["checked-claim"], "covered_forks": ["amsterdam"],
                "local_release": {"status": "verified", "proof_artifact_digest": "5" * 64, "report_digest": "6" * 64}}}
        if tool == "artifacts.read":
            return {"ok": True, "result": {"json": {"runtime_code_hash": "0x" + "7" * 64}}}
        return invoke(node, tool, arguments)

    monkeypatch.setattr(Service, "invoke", complete)
    state = call(service, "demo.advance", demo="live")
    assert state["phase"] == "building" and state["nodes"]["alice"]["state"] == "verified"
    assert state["nodes"]["alice"]["verification"]["ethereum"]["report_digest"] == "6" * 64
    assert "artifacts.read" in observed


def test_demo_inspection_allowlist_contains_only_installed_read_only_tools(service):
    schema = call(service, "tools.describe", tool="demo.inspect")["input_schema"]
    for name in schema["properties"]["tool"]["enum"]:
        assert name in service.tools and service.tools[name].read_only, name


def test_changed_demo_sources_cannot_sign_a_ballot(service, monkeypatch):
    from pxc.dovetail import verification

    create(service)
    monkeypatch.setattr(verification, "fingerprint", lambda repository: "0" * 64)
    result = service.invoke("demo.cast", {"demo": "live", "participant": "alice", "choice": 0})
    assert result["error"]["code"] == "demo_source_changed"


def test_research_polling_never_rewrites_the_candidate_under_verification(tmp_path, monkeypatch):
    from pxc.dovetail import research_demo

    node = Service(tmp_path / "research", "alice", repository=REPO)
    try:
        identity = call(node, "identity.create", identity="alice")
        profile = call(node, "profiles.show", profile="consensus-research-v1")
        call(node, "project.create", project="research", profile="consensus-research-v1", goal="Choose a shared experiment.",
             participants=[identity], parameters={"nodes": 3, "faulty": 1, "quorum": 3},
             requirements=research_demo.requirements(3), accepted_assumptions=list(profile["assumptions"]))
        state = {"research": {"stage": "proof", "jobs": {}}}
        event = lambda *_args: None
        assert not research_demo.advance(node, state, call, event)
        candidate = call(node, "project.show", project="research")["candidate_digest"]
        invoke = node.invoke

        def running(tool, arguments=None):
            if tool == "jobs.show":
                return {"ok": True, "result": {"id": state["research"]["jobs"]["proof"], "state": "running"}}
            return invoke(tool, arguments)

        monkeypatch.setattr(node, "invoke", running)
        for _ in range(2):
            assert not research_demo.advance(node, state, call, event)
            assert call(node, "project.show", project="research")["candidate_digest"] == candidate
    finally:
        node.close()


@pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="serial real proof builds and local EVM opt-in")
@pytest.mark.parametrize("scenario", ["voting", "ethereum", "research", "simulated", "remote"])
def test_live_runner_verifies_each_node_then_certifies_and_stops(tmp_path, scenario):
    case = scenario
    remote = scenario == "remote"
    simulated = scenario == "simulated"
    targets = None
    if remote:
        if not os.environ.get("DOVETAIL_PILOT_TARGETS"):
            pytest.skip("three explicitly configured Linux hosts required")
        targets = decode(Path(os.environ["DOVETAIL_PILOT_TARGETS"]).read_bytes())
        scenario = "voting"
    if simulated:
        scenario = "voting"
    home = tmp_path / "home"
    service = Service(home, repository=REPO)

    def participant(name):
        stored = decode((home / "demos/live/state.json").read_bytes())
        if stored.get("targets"):
            target = Target.model_validate(stored["targets"][name])
            return RemoteNode(target, target.home.rstrip("/") + "/dovetail-pilots/" + stored["instance"] + "/" + name, name)
        return Service(home / "demos/live" / name, name, repository=REPO)

    try:
        call(service, "demo.create", demo="live", scenario=scenario, targets=targets, simulate_network=simulated, accept_demo_assumptions=True)
        deadline = time.monotonic() + (6000 if scenario == "ethereum" else 3600)
        while True:
            state = call(service, "demo.advance", demo="live")
            if state["phase"] == "voting":
                break
            assert time.monotonic() < deadline, state
            time.sleep(1)
        assert all(value["release_digest"] for value in state["nodes"].values())
        assert "certificate" not in state
        for name, choice in (("alice", 0), ("bob", 1)):
            call(service, "demo.cast", demo="live", participant=name, choice=choice)
        assert call(service, "demo.advance", demo="live")["phase"] == "voting"
        assert not service.invoke("demo.cast", {"demo": "live", "participant": "alice", "choice": 2})["ok"]
        alice = participant("alice")
        bob = participant("bob")
        try:
            assert not alice.invoke("voting.certify", {"context": state["context"]})["ok"]
            public = call(alice, "node.exchange", context=state["context"])
            forged = copy.deepcopy(public["messages"][0])
            forged["signature"]["signature"] = "00" * 64
            delivery = call(bob, "node.exchange", context=state["context"], messages=[forged])["delivery"]["accepted"]
            assert not delivery[0]["ok"] and delivery[0]["error"]["code"] == "invalid_signature"
            assert len(call(bob, "voting.status", context=state["context"])["ballots"]) == 1
            call(service, "demo.node", demo="live", participant="bob", action="stop")
            assert bob.invoke("node.exchange", {"context": state["context"]})["error"]["code"] == "node_not_running"
            call(service, "demo.node", demo="live", participant="bob", action="start")
            assert bob.invoke("voting.cast", {"context": state["context"], "choice": 2})["error"]["code"] == "signing_locked"
        finally:
            alice.close()
            bob.close()
        service.close()
        service = Service(home, repository=REPO)
        call(service, "demo.network", demo="live", blocked=["carol"])
        call(service, "demo.cast", demo="live", participant="carol", choice=1)
        assert call(service, "demo.advance", demo="live")["phase"] == "voting"
        call(service, "demo.network", demo="live", blocked=[])
        for _ in range(30):
            state = call(service, "demo.advance", demo="live")
            if state["phase"] == "complete":
                break
            time.sleep(0.2)
        assert state["phase"] == "complete" and state["certificate"]["winner"] == 1
        if scenario == "ethereum":
            assert state["profile"] == "ethereum-ballot-v2" and state["chain"]["fork"] == "amsterdam"
            assert all(value["verification"]["axes"]["evm-refinement"]["status"] == "passed" for value in state["nodes"].values())
            assert all(value["verification"]["ethereum"]["report_digest"] for value in state["nodes"].values())
            assert state["chain"]["finalized"] and state["chain"]["winning_choice"] == 1
            assert all(value["transaction_hash"] for value in state["nodes"].values())
        if scenario == "research":
            assert state["research"]["stage"] == "proved" and state["research"]["counterexample"]["status"] == "counterexample"
            assert state["research"]["receipt_digest"]
            assert state["submission"]["state"] == "prepared" and state["submission"]["verification"] == "not_run"
            proposal = call(service, "demo.inspect", demo="live", participant="alice", tool="library.export",
                            arguments={"submission": state["submission"]["submission"], "artifact": "patch"})
            assert "ExperimentSelection.agreement" in proposal["content"]
        if scenario == "voting":
            alice = participant("alice")
            try:
                project = call(alice, "project.show", project="vote")
                call(alice, "project.revise", project="vote", expected_spec_digest=project["spec_digest"], goal="A different experiment selection.")
                result = alice.invoke("deploy.plan", {"project": "vote", "release_digest": state["nodes"]["alice"]["release_digest"]})
                assert result["error"]["code"] == "requirements_unapproved"
                revised = call(alice, "project.export", project="vote")
                for name in ("alice", "bob", "carol"):
                    node = participant(name)
                    try:
                        current = call(node, "project.show", project="vote")
                        if name != "alice":
                            call(node, "project.adopt", expected_spec_digest=current["spec_digest"],
                                 expected_candidate_digest=current["candidate_digest"], **revised)
                        updated = call(node, "project.show", project="vote")
                        approval = call(node, "requirements.approve", project="vote", spec_digest=updated["spec_digest"])["approval"]
                        call(alice, "requirements.import-approval", project="vote", approval=approval)
                    finally:
                        node.close()
                result = alice.invoke("deploy.plan", {"project": "vote", "release_digest": state["nodes"]["alice"]["release_digest"]})
                assert result["error"]["code"] == "release_stale"
            finally:
                alice.close()
        assert call(service, "demo.advance", demo="live")["certificate"] == state["certificate"]
        if remote:
            assert len({host["boot_identity"] for host in state["hosts"].values()}) == 3
        if simulated:
            assert state["simulation"] and "Single-machine simulation" in state["boundary"]
            assert len({host["boot_identity"] for host in state["hosts"].values()}) == 1
        if os.environ.get("DOVETAIL_DEMO_REPORT_DIR"):
            directory = Path(os.environ["DOVETAIL_DEMO_REPORT_DIR"])
            directory.mkdir(parents=True, exist_ok=True)
            (directory / (case + ".json")).write_bytes(canonical(state))
    finally:
        stopped = service.invoke("demo.stop", {"demo": "live"})
        service.close()
    assert stopped["ok"] and stopped["result"]["phase"] == "stopped"
