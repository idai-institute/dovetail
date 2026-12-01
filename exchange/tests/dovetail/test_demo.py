"""Exercise real orchestration, withholding, restart and the read-only presentation boundary."""
from __future__ import annotations

import os
import time
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from pxc.dovetail.demo import call
from pxc.dovetail.demo_viewer import create_app
from pxc.dovetail.encoding import canonical, decode
from pxc.dovetail.service import Service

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


@pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="serial real proof builds and local EVM opt-in")
@pytest.mark.parametrize("scenario", ["voting", "ethereum"])
def test_live_runner_verifies_each_node_then_certifies_and_stops(tmp_path, scenario):
    home = tmp_path / "home"
    service = Service(home, repository=REPO)
    try:
        create(service, scenario)
        deadline = time.monotonic() + 1800
        while True:
            state = call(service, "demo.advance", demo="live")
            if state["phase"] == "voting":
                break
            assert time.monotonic() < deadline, state
            time.sleep(0.3)
        assert all(value["release_digest"] for value in state["nodes"].values())
        assert "certificate" not in state
        for name, choice in (("alice", 0), ("bob", 1)):
            call(service, "demo.cast", demo="live", participant=name, choice=choice)
        assert call(service, "demo.advance", demo="live")["phase"] == "voting"
        assert not service.invoke("demo.cast", {"demo": "live", "participant": "alice", "choice": 2})["ok"]
        service.close()
        service = Service(home, repository=REPO)
        call(service, "demo.cast", demo="live", participant="carol", choice=1)
        for _ in range(30):
            state = call(service, "demo.advance", demo="live")
            if state["phase"] == "complete":
                break
            time.sleep(0.2)
        assert state["phase"] == "complete" and state["certificate"]["winner"] == 1
        if scenario == "ethereum":
            assert state["chain"]["finalized"] and state["chain"]["winning_choice"] == 1
            assert all(value["transaction_hash"] for value in state["nodes"].values())
        assert call(service, "demo.advance", demo="live")["certificate"] == state["certificate"]
    finally:
        stopped = service.invoke("demo.stop", {"demo": "live"})
        service.close()
    assert stopped["ok"] and stopped["result"]["phase"] == "stopped"
