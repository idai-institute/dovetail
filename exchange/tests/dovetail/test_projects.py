"""Independent participants coordinate through Dovetail's public tool surface only."""
from __future__ import annotations

from pathlib import Path

import pytest

from pxc.dovetail.service import Service

REPO = Path(__file__).resolve().parents[3]


def call(service, tool, **arguments):
    response = service.invoke(tool, arguments)
    assert response["ok"], response
    return response["result"]


@pytest.fixture
def parties(tmp_path):
    services = {}
    for name in ("alice", "bob", "carol"):
        service = Service(tmp_path / name, repository=REPO)
        call(service, "identity.create", identity=name)
        service.actor = name
        services[name] = service
    yield services
    for service in services.values():
        service.close()


def create(parties, accepted=True):
    alice = parties["alice"]
    profile = call(alice, "profiles.show", profile="voting-unanimous-v1")
    participants = [call(service, "identity.show", identity=name) for name, service in parties.items()]
    return call(alice, "project.create", project="ballot", goal="Choose one public proposal without trusting peer software.",
                profile="voting-unanimous-v1", participants=participants,
                accepted_assumptions=list(profile["assumptions"]) if accepted else [])


def approve_all(parties):
    alice = parties["alice"]
    exported = call(alice, "project.export", project="ballot")
    for name, service in parties.items():
        if name != "alice":
            call(service, "project.import", **exported)
        spec = call(service, "project.show", project="ballot")["spec_digest"]
        approval = call(service, "requirements.approve", project="ballot", spec_digest=spec)["approval"]
        call(alice, "requirements.import-approval", project="ballot", approval=approval)
    return call(alice, "candidate.create", project="ballot")


def test_three_independent_nodes_agree_without_sharing_private_keys(parties):
    created = create(parties)
    assert created["missing_approvals"] == ["alice", "bob", "carol"]
    assert not parties["alice"].invoke("candidate.create", {"project": "ballot"})["ok"]
    candidate = approve_all(parties)
    assert candidate["candidate"]["spec_digest"] == created["spec_digest"]
    exported = call(parties["alice"], "project.export", project="ballot")
    for service in parties.values():
        imported = call(service, "project.import", **exported)
        assert not imported["missing_approvals"]
        assert imported["candidate_digest"] == candidate["candidate_digest"]
    assert set(exported) == {"spec", "approvals", "candidate", "sources"}
    assert not list((parties["bob"].store.home / "keys").glob("alice*"))


def test_requirement_changes_invalidate_approval_and_candidate(parties):
    first = create(parties)
    approve_all(parties)
    alice = parties["alice"]
    old_approval = call(alice, "project.export", project="ballot")["approvals"][0]
    revised = call(alice, "project.revise", project="ballot", expected_spec_digest=first["spec_digest"],
                   parameters={"choices": ["a", "b", "c"]})
    assert revised["revision"] == 2 and revised["spec_digest"] != first["spec_digest"]
    assert revised["candidate_digest"] is None and revised["approvals"] == []
    error = alice.invoke("requirements.import-approval", {"project": "ballot", "approval": old_approval})
    assert error["error"]["code"] == "signature_scope_mismatch"
    error = alice.invoke("requirements.approve", {"project": "ballot", "spec_digest": first["spec_digest"]})
    assert error["error"]["code"] == "revision_conflict"


def test_assumptions_and_roster_keys_are_explicit(parties):
    created = create(parties, accepted=False)
    assert created["unaccepted_assumptions"]
    error = parties["alice"].invoke("requirements.approve", {"project": "ballot", "spec_digest": created["spec_digest"]})
    assert error["error"]["code"] == "assumptions_unaccepted"
    exported = call(parties["alice"], "project.export", project="ballot")
    exported["spec"]["participants"][1]["public_key"] = "00" * 32
    error = parties["bob"].invoke("project.import", exported)
    assert error["error"]["code"] == "identity_key_mismatch"


def test_imported_signatures_cannot_authorize_unaccepted_assumptions(parties):
    created = create(parties, accepted=False)
    alice = parties["alice"]
    for name, service in parties.items():
        approval = service.keys.sign(name, "requirements", created["spec_digest"], created["spec_digest"])
        call(alice, "requirements.import-approval", project="ballot", approval=approval.model_dump(mode="json"))
    state = call(alice, "project.show", project="ballot")
    assert not state["missing_approvals"] and state["unaccepted_assumptions"]
    for tool, arguments in (
        ("candidate.create", {"project": "ballot"}),
        ("jobs.submit", {"project": "ballot", "kind": "verify", "idempotency_key": "unapproved"}),
        ("deploy.plan", {"project": "ballot", "release_digest": "a" * 64}),
    ):
        assert alice.invoke(tool, arguments)["error"]["code"] == "assumptions_unaccepted"


def test_completed_verification_guides_a_separate_release_build(parties, monkeypatch):
    from pxc.dovetail import job_control

    create(parties)
    candidate = approve_all(parties)
    alice = parties["alice"]
    job = call(alice, "jobs.submit", project="ballot", kind="verify", idempotency_key="verify-only")["job"]
    alice.store.transition_job(job["id"], "queued", "running")
    alice.store.transition_job(job["id"], "running", "succeeded", result={"deployable": True})
    state = call(alice, "project.show", project="ballot")
    assert state["phase"] == "verification-complete" and state["release_digest"] is None
    action = next(action for action in state["next_actions"] if action["tool"] == "candidate.build")
    monkeypatch.setattr(job_control, "launch", lambda *args: None)
    build = call(alice, action["tool"], **action["arguments"])
    assert build["kind"] == "build" and build["subject"] == candidate["candidate_digest"]
    assert build["state"] == "queued" and build["result"] is None
    assert call(alice, action["tool"], **action["arguments"])["id"] == build["id"]


def test_source_writes_are_immutable_and_compare_the_expected_revision(parties):
    create(parties)
    candidate = approve_all(parties)
    alice = parties["alice"]
    changed = call(alice, "source.write", project="ballot", expected_candidate_digest=candidate["candidate_digest"],
                   path="Candidate.lean", content="/-- A fixture. -/\ntheorem fixture : True := .intro\n")
    assert changed["candidate_digest"] != candidate["candidate_digest"]
    assert not alice.store.get(candidate["candidate_digest"])["files"]
    assert call(alice, "source.read", project="ballot", path="Candidate.lean")["content"].endswith(".intro\n")
    error = alice.invoke("source.write", {"project": "ballot", "expected_candidate_digest": candidate["candidate_digest"],
                                         "path": "Candidate.lean", "content": "changed"})
    assert error["error"]["code"] == "candidate_conflict"
    export = call(alice, "project.export", project="ballot")
    export["sources"]["Candidate.lean"] = "tampered"
    error = parties["bob"].invoke("project.import", export)
    assert error["error"]["code"] == "source_digest_mismatch"


def test_discovery_errors_and_events_are_machine_readable(parties):
    alice = parties["alice"]
    tools = call(alice, "tools.list")["tools"]
    assert all(tool["input_schema"]["additionalProperties"] is False for tool in tools)
    error = alice.invoke("project.create", {"unexpected": "secret-value"})
    assert error["error"]["code"] == "invalid_arguments"
    assert "secret-value" not in str(error)
    assert error["error"]["next_actions"][0]["tool"] == "tools.describe"
    create(parties)
    events = call(alice, "events.list", project="ballot")
    assert events["events"][0]["kind"] == "project.created"
    assert call(alice, "events.list", project="ballot", after=events["cursor"])["events"] == []


def test_queued_job_cancellation_preserves_a_non_successful_result(parties):
    create(parties)
    approve_all(parties)
    alice = parties["alice"]
    started = call(alice, "jobs.submit", project="ballot", kind="verify", idempotency_key="first")
    same = call(alice, "jobs.submit", project="ballot", kind="verify", idempotency_key="first")
    assert same["job"]["id"] == started["job"]["id"] and not same["created"]
    cancelled = call(alice, "jobs.cancel", job=started["job"]["id"])
    assert cancelled["state"] == "cancelled" and cancelled["result"] is None


def test_approvals_pin_the_meaning_of_profile_assumptions(parties, monkeypatch):
    from pxc.dovetail import profiles

    created = create(parties)
    assert created["specification"]["profile_digest"]
    catalog = profiles.catalog()
    profile = catalog["voting-unanimous-v1"]
    catalog[profile.id] = profile.model_copy(update={"assumptions": {
        **profile.assumptions, "one-honest-lock": "Changed meaning that was never approved."}})
    monkeypatch.setattr(profiles, "catalog", lambda: catalog)
    result = parties["alice"].invoke("requirements.approve", {"project": "ballot", "spec_digest": created["spec_digest"]})
    assert result["error"]["code"] == "profile_mismatch"


def test_a_peers_signed_release_cannot_replace_independent_local_verification(parties):
    import platform
    from pxc.dovetail.models import Release, SourceFile
    from pxc.dovetail.verification import fingerprint

    created = create(parties)
    candidate = approve_all(parties)
    alice, bob = parties["alice"], parties["bob"]
    binary = alice.store.put_bytes(b"peer executable that must never run")
    release = Release(spec_digest=created["spec_digest"], candidate_digest=candidate["candidate_digest"],
                      profile_digest=candidate["candidate"]["profile_digest"], receipt_digest="a" * 64,
                      runtime_digest=binary, architecture=platform.machine(), entrypoint="dovetail-node-core",
                      files=[SourceFile(path="dovetail-node-core", sha256=binary)], builder_digest=fingerprint(alice.repository))
    identity = alice.store.put(release)
    signature = bob.keys.sign("bob", "release", identity, release.spec_digest)
    alice.store.remember("release", identity, "bob", {"release_signature": signature.model_dump(mode="json")})
    result = alice.invoke("deploy.plan", {"project": "ballot", "release_digest": identity})
    assert result["error"]["code"] == "local_verification_required"


def test_artifact_inspection_does_not_follow_untrusted_digest_strings(parties):
    alice = parties["alice"]
    private = alice.store.put({"other_project": "private-sentinel"})
    project = create(parties)
    revised = call(alice, "project.revise", project="ballot", expected_spec_digest=project["spec_digest"], goal=private)
    assert call(alice, "artifacts.read", project="ballot", digest=revised["spec_digest"])["json"]["goal"] == private
    error = alice.invoke("artifacts.read", {"project": "ballot", "digest": private})
    assert error["error"]["code"] == "artifact_forbidden"


def test_evidence_inspection_follows_only_typed_nested_artifact_references(parties):
    create(parties)
    approve_all(parties)
    alice = parties["alice"]
    private = alice.store.put({"unrelated_project": "private-sentinel"})
    native = alice.store.put_bytes(b"generated C source")
    query = alice.store.put_bytes(b"solver query")
    answer = alice.store.put_bytes(b"unsat")
    log = alice.store.put({"stdout": "proved", "stderr": ""})
    implementation = alice.store.put({"native_inputs": {"core.c": native}, "sources": {"unrelated": private}})
    solidity = alice.store.put({"source_digest": private, "queries": [
        {"query_id": private, "query_digest": query, "answer_digest": answer}], "logs": [log]})
    other_axis = alice.store.put({"native_inputs": {"unrelated": private}})
    receipt = alice.store.put({"logs": [], "axes": {
        "implementation": {"artifact": implementation}, "solidity": {"artifact": solidity},
        "experiments": {"artifact": other_axis}}})
    job = call(alice, "jobs.submit", project="ballot", kind="verify", idempotency_key="nested-artifacts")["job"]
    alice.store.transition_job(job["id"], "queued", "running")
    alice.store.transition_job(job["id"], "running", "succeeded", result={"receipt_digest": receipt})
    for identity in (implementation, solidity, other_axis, native, query, answer, log):
        assert call(alice, "artifacts.read", project="ballot", digest=identity)["digest"] == identity
    assert alice.invoke("artifacts.read", {"project": "ballot", "digest": private})["error"]["code"] == "artifact_forbidden"


def test_refresh_requires_review_of_the_installed_revision(parties, monkeypatch):
    from pxc.dovetail import verification

    create(parties)
    candidate = approve_all(parties)
    alice = parties["alice"]
    monkeypatch.setattr(verification, "fingerprint", lambda repository: "e" * 64)
    result = alice.invoke("candidate.refresh", {"project": "ballot", "expected_candidate_digest": candidate["candidate_digest"],
                                                "expected_source_digest": "d" * 64})
    assert result["error"]["code"] == "implementation_changed"
    changed = call(alice, "candidate.refresh", project="ballot", expected_candidate_digest=candidate["candidate_digest"],
                   expected_source_digest="e" * 64)
    assert changed["candidate"]["parent"] == candidate["candidate_digest"]
    assert changed["candidate"]["implementation"]["source_digest"] == "e" * 64
    assert alice.store.get(candidate["candidate_digest"])["implementation"]["source_digest"] != "e" * 64


def test_library_does_not_promote_catalog_membership_into_local_evidence(parties):
    alice = parties["alice"]
    entry = call(alice, "library.show", entry="local/certified-public-ballot")
    assert entry["readiness"]["current_local_verification"] == "not_run"
    assert entry["readiness"]["human_reviewed"] is False
    assert entry["runtime_profile"] == "voting-unanimous-v1"
    results = call(alice, "library.search", query="ballot", source="local")
    assert results["authority"] == "library/entries" and results["total"] >= 2


def test_peer_revision_requires_explicit_adoption_and_fresh_approvals(parties):
    original = create(parties)
    candidate = approve_all(parties)
    alice, bob = parties["alice"], parties["bob"]
    call(bob, "project.import", **call(alice, "project.export", project="ballot"))
    changed = call(alice, "project.revise", project="ballot", expected_spec_digest=original["spec_digest"], parameters={"round": 1})
    proposal = call(alice, "project.export", project="ballot")
    assert bob.invoke("project.import", proposal)["error"]["code"] == "revision_conflict"
    adopted = call(bob, "project.adopt", **proposal, expected_spec_digest=original["spec_digest"],
                   expected_candidate_digest=candidate["candidate_digest"])
    assert adopted["spec_digest"] == changed["spec_digest"]
    assert adopted["candidate_digest"] is None and adopted["release_digest"] is None
    assert adopted["missing_approvals"] == ["alice", "bob", "carol"]
    assert bob.invoke("project.adopt", {**proposal, "expected_spec_digest": original["spec_digest"],
                                       "expected_candidate_digest": candidate["candidate_digest"]})["error"]["code"] == "revision_conflict"
    assert call(bob, "artifacts.read", project="ballot", digest=candidate["candidate_digest"])["json"]["spec_digest"] == original["spec_digest"]


def test_recovery_does_not_publish_partial_results_and_busy_workers_remain_queued(parties, monkeypatch):
    from pxc.dovetail import job_control

    create(parties)
    approve_all(parties)
    alice = parties["alice"]
    first = call(alice, "jobs.submit", project="ballot", kind="verify", idempotency_key="one")["job"]["id"]
    second = call(alice, "jobs.submit", project="ballot", kind="verify", idempotency_key="two")["job"]["id"]
    monkeypatch.setattr(job_control, "status", lambda store, job: {"worker_active": job["id"] == first})
    blocked = alice.invoke("jobs.start", {"job": second})
    assert blocked["error"]["code"] == "worker_busy"
    assert alice.store.job(second)["state"] == "queued"
    monkeypatch.undo()
    alice.store.transition_job(first, "queued", "running")
    recovered = call(alice, "jobs.recover", job=first)
    assert recovered["state"] == "queued" and recovered["result"] is None
    assert call(alice, "project.show", project="ballot")["release_digest"] is None
