"""Standalone bytecode evidence must never become release authorization."""
from __future__ import annotations

import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from pxc.dovetail import ethereum_proof, job_control, sandbox, verification, worker
from pxc.dovetail.encoding import blob_digest, digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.models import VerificationReceipt
from pxc.dovetail.service import Service

REPO = Path(__file__).resolve().parents[3]
EXPECTED_CLAIMS = json.loads((REPO / "ethereum/artifacts/claims.json").read_text())


def call(service, tool, **arguments):
    response = service.invoke(tool, arguments)
    assert response["ok"], response
    return response["result"]


@pytest.fixture
def project(tmp_path):
    service = Service(tmp_path / "node", repository=REPO)
    participants = [call(service, "identity.create", identity=name) for name in ("alice", "bob", "carol")]
    service.actor = "alice"
    profile = call(service, "profiles.show", profile="ethereum-ballot-v1")
    accounts = {name: "0x" + str(i).zfill(40) for i, name in enumerate(("alice", "bob", "carol"), 1)}
    created = call(service, "project.create", project="ballot", goal="Check exact bytecode evidence",
                   profile=profile["id"], participants=participants, parameters={"accounts": accounts},
                   accepted_assumptions=list(profile["assumptions"]))
    for name in accounts:
        signature = service.keys.sign(name, "requirements", created["spec_digest"], created["spec_digest"])
        call(service, "requirements.import-approval", project="ballot", approval=signature.model_dump(mode="json"))
    call(service, "candidate.create", project="ballot")
    yield service
    service.close()


def proof_report(runtime=b"runtime", creation=b"creation"):
    return {"schema_version": ethereum_proof.SCHEMA, "status": "verified",
            "runtime_sha256": blob_digest(runtime), "creation_sha256": blob_digest(creation), "complete_registry_refinement": True,
            "attestation_progress": ethereum_proof.PROGRESS, "constructor_progress_proved": False,
            "remaining_obligations": ethereum_proof.REMAINING, "covered_forks": ethereum_proof.FORKS,
            "replay_scope": ["Dovetail", "DovetailEthereum", "Blanc", "Jaune"],
            "modules": [{"module": "DovetailEthereum.Audit"}], "sources": {"source": "hash"},
            "compiled_artifacts": {"module": "hash"},
            "claim_binding": {"manifest_sha256": blob_digest(json.dumps(EXPECTED_CLAIMS, sort_keys=True, separators=(",", ":")).encode()),
                              "claims": ethereum_proof.CLAIMS,
                              "bound_declarations": len(EXPECTED_CLAIMS["declarations"]),
                              "foundation_references": len(EXPECTED_CLAIMS["foundations"])}}


def test_incomplete_claims_scope_or_different_bytes_are_rejected():
    report = proof_report()
    ethereum_proof.check_report(report, b"runtime", b"creation", EXPECTED_CLAIMS)
    for change in ({"complete_registry_refinement": False}, {"status": "partial"},
                   {"remaining_obligations": ["event correspondence"]}, {"constructor_progress_proved": True},
                   {"attestation_progress": {**ethereum_proof.PROGRESS, "frame_gas": 21000}}, {"replay_scope": ["DovetailEthereum"]},
                   {"covered_forks": ["amsterdam"]}, {"modules": []}, {"sources": {}}, {"compiled_artifacts": {}},
                   {"runtime_sha256": "a" * 64}, {"creation_sha256": "a" * 64},
                   {"creation_sha256": None}, {"schema_version": "dovetail-ethereum-module-check-v2"},
                   {"schema_version": "dovetail-ethereum-module-check-v3"}, {"claim_binding": None},
                   {"claim_binding": {**report["claim_binding"], "claims": []}},
                   {"claim_binding": {**report["claim_binding"], "manifest_sha256": "a" * 64}},
                   {"claim_binding": {**report["claim_binding"], "bound_declarations": 1}}):
        with pytest.raises(DovetailError, match="installed proof target"):
            ethereum_proof.check_report({**report, **change}, b"runtime", b"creation", EXPECTED_CLAIMS)


def test_proof_job_is_idempotent_bounded_and_separate_from_release(project, monkeypatch, tmp_path):
    calls = []
    monkeypatch.setattr(job_control, "launch", lambda _service, job, spec: calls.append((job["id"], spec.limits)))
    before = call(project, "ethereum.assurance", project="ballot")
    assert before["last_check"] is None and before["complete_registry_refinement"] is False
    assert before["available_refinement_complete"] is True
    submitted = call(project, "ethereum.check-proofs", project="ballot", idempotency_key="check")
    assert call(project, "ethereum.check-proofs", project="ballot", idempotency_key="check")["id"] == submitted["id"]
    assert calls[0][1].memory_mib == 2048
    report_digest = project.store.put(proof_report())
    log_digest = project.store.put({"stdout": "checked", "stderr": ""})
    row, spec = project._project("ballot")
    receipt = {"schema_version": "dovetail-ethereum-proof-receipt-v2", "spec_digest": digest(spec),
               "candidate_digest": row["candidate_digest"], "verifier_digest": verification.fingerprint(REPO),
               "report_digest": report_digest, "logs": [log_digest], "complete_registry_refinement": True}
    receipt_digest = project.store.put(receipt)
    result = {"proof_receipt_digest": receipt_digest, "status": "verified", "deployable": False,
              "complete_registry_refinement": True}
    monkeypatch.setattr(ethereum_proof, "verify", lambda *args: result.copy())
    monkeypatch.setattr(worker, "proof_lock_path", lambda: tmp_path / "proof.lock")
    worker.execute(project.store.home, REPO, "alice", submitted["id"])
    status = call(project, "jobs.show", job=submitted["id"])
    assert status["state"] == "succeeded" and status["result"]["deployable"] is False
    assert status["result"]["signature"]["subject_digest"] == receipt_digest
    state = call(project, "project.show", project="ballot")
    assert state["phase"] == "bytecode-evidence-ready" and state["release_digest"] is None
    assert project.store.db.execute("SELECT COUNT(*) FROM records WHERE kind='verification'").fetchone()[0] == 0
    for identity in (report_digest, log_digest, receipt_digest):
        assert call(project, "artifacts.read", project="ballot", digest=identity)["digest"] == identity
    assurance = call(project, "ethereum.assurance", project="ballot")
    assert assurance["complete_registry_refinement"] is True
    checked = assurance["last_check"]
    assert checked["current_implementation"] is True
    monkeypatch.setattr(verification, "fingerprint", lambda _: "f" * 64)
    stale = call(project, "ethereum.assurance", project="ballot")
    assert stale["last_check"]["current_implementation"] is False
    assert stale["complete_registry_refinement"] is False
    with pytest.raises(ValueError):
        VerificationReceipt.model_validate(receipt)


def test_backend_sources_invalidate_implementation_identity(tmp_path):
    root = tmp_path / "ethereum"
    root.mkdir()
    initial = verification.fingerprint(tmp_path)
    (root / "New.lean").write_text("def proof_input := 1\n")
    added = verification.fingerprint(tmp_path)
    assert initial != added
    (root / "New.lean").write_text("def proof_input := 2\n")
    assert added != verification.fingerprint(tmp_path)


def test_sandbox_resolves_the_toolchain_from_its_repository(tmp_path, monkeypatch):
    seen = []
    monkeypatch.setattr(sandbox.shutil, "which", lambda _: "/usr/bin/bwrap")
    def resolve(command, **kwargs):
        seen.append((command, kwargs))
        return SimpleNamespace(stdout="/toolchain/bin/lean\n")
    monkeypatch.setattr(sandbox.subprocess, "run", resolve)
    sandbox.LeanSandbox(tmp_path)
    assert seen[0][1]["cwd"] == tmp_path.resolve()
