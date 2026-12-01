"""An installed client verifies and deploys a signed snapshot without a source checkout."""
from __future__ import annotations

import os
import json
import time
from pathlib import Path

import pytest

from pxc.dovetail import registry_release
from pxc.dovetail.encoding import decode
from pxc.dovetail.service import Service

pytestmark = pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1",
                                reason="explicit opt-in for serial independent proof builds")
REPO = Path(__file__).resolve().parents[3]


def call(service, tool, **arguments):
    value = service.invoke(tool, arguments)
    assert value["ok"], json.dumps(value, indent=2)
    return value["result"]


def test_signed_snapshot_builds_and_deploys_without_checkout(tmp_path, monkeypatch):
    keys, root, publication = tmp_path / "keys", tmp_path / "root.json", tmp_path / "publication"
    registry_release.initialize(keys, root)
    registry_release.build(REPO, keys, publication, "1.0.0")
    services = {name: Service(tmp_path / name, name, repository=REPO) for name in ("alice", "bob", "carol")}
    alice = services["alice"]
    try:
        call(alice, "registry.add", name="fixture", url=publication.as_uri(), trust_root=decode(root.read_bytes()))
        installed = call(alice, "library.install", entry="fixture/certified-public-ballot", prepare=True)
        repository = Path(installed["repository"])
        assert repository != REPO and not (repository / ".git").exists()
        alice.repository = tmp_path / "no-checkout"
        from pxc.dovetail.registry_transport import Transport
        monkeypatch.setattr(Transport, "_fetch", lambda *args: pytest.fail("warm pinned use accessed the registry"))
        roster = [call(service, "identity.create", identity=name) for name, service in services.items()]
        profile = call(alice, "profiles.show", profile="voting-unanimous-v1")
        project = call(alice, "library.instantiate", entry="fixture/certified-public-ballot", version="1.0.0",
                       project="vote", goal="Deploy a signed library snapshot.", participants=roster,
                       accepted_assumptions=list(profile["assumptions"]), limits={"timeout_seconds": 1800})
        for service in services.values():
            if service is not alice:
                call(service, "project.import", **call(alice, "project.export", project="vote"))
            approval = call(service, "requirements.approve", project="vote", spec_digest=project["spec_digest"])["approval"]
            call(alice, "requirements.import-approval", project="vote", approval=approval)
        call(alice, "candidate.create", project="vote")
        job = call(alice, "candidate.build", project="vote", idempotency_key="registry")["id"]
        deadline = time.monotonic() + 1920
        while True:
            state = call(alice, "jobs.show", job=job)
            if state["state"] not in {"queued", "running"}:
                break
            assert time.monotonic() < deadline, state
            time.sleep(0.5)
        assert state["state"] == "succeeded", json.dumps(state, indent=2)
        release = state["result"]["release_digest"]
        plan = call(alice, "deploy.plan", project="vote", release_digest=release)["plan_digest"]
        call(alice, "deploy.approve", project="vote", plan_digest=plan)
        assert call(alice, "deploy.apply", project="vote", plan_digest=plan)["deployment"]
        context = call(alice, "voting.open", project="vote", session="registry")["context"]
        assert call(alice, "voting.cast", context=context, choice=0)
        assert call(alice, "library.lock", project="vote")["lock"] == installed["lock"]
        assert call(alice, "library.install", entry="fixture/certified-public-ballot", version="1.0.0", offline=True)["lock"] == installed["lock"]
    finally:
        for service in services.values():
            service.invoke("node.stop")
            service.close()
