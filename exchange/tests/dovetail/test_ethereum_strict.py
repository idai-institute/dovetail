"""Strict releases bind exact proof evidence, EVM rules and sufficient transaction gas."""
from __future__ import annotations

import copy
import os
import time
from pathlib import Path
from types import SimpleNamespace

import pytest
from pydantic import ValidationError

from pxc.dovetail import ethereum_proof, ethereum_strict, ethereum_tools, evm
from pxc.dovetail.encoding import canonical, digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.models import Candidate
from pxc.dovetail.profiles import EthereumParameters, EthereumVerifiedParameters, profile_named
from pxc.dovetail.service import Service
from pxc.dovetail.store import Store
from pxc.dovetail.verification import Verifier, fingerprint

from test_ethereum_proof import proof_report

REPO = Path(__file__).resolve().parents[3]


def call(service, tool, **arguments):
    value = service.invoke(tool, arguments)
    assert value["ok"], value
    return value["result"]


def test_legacy_approvals_remain_distinct_from_strict_profile():
    old = profile_named("ethereum-ballot-v1")
    strict = profile_named("ethereum-ballot-v2")
    assert digest(old) == "4c28d5600939cf841ccc54c9c9054c2d7c913e400bdec12f892ff2329fad5fa1"
    assert "solidity-toolchain" in old.assumptions and "solidity-toolchain" not in strict.assumptions
    assert "evm-refinement" in strict.required_axes and "solidity" not in strict.required_axes
    assert "evm-semantics" in strict.assumptions and "kernel-foundations" in strict.assumptions
    assert EthereumParameters(chain_id=11155111).chain_id == 11155111
    assert EthereumVerifiedParameters(chain_id=11155111).fork == "amsterdam"
    assert EthereumVerifiedParameters(chain_id=11155111).rpc_url == "https://sepolia.gateway.tenderly.co"
    for parameters in ({"chain_id": 11155111, "fork": "prague"}, {"fork": "bogota"}, {"max_gas": 250000},
                       {"accounts": {"alice": "0x" + "0" * 40}}):
        with pytest.raises(ValidationError):
            EthereumVerifiedParameters(**parameters)


def test_active_fork_is_checked_and_unknown_or_forked_nodes_are_rejected():
    info = {"hardFork": "Prague", "network": "ethereum", "environment": {"chainId": 31337},
            "forkConfig": {"forkUrl": None}}
    calls = []
    rpc = SimpleNamespace(chain_id=31337, check_chain=lambda: calls.append("chain"), call=lambda _method: info)
    assert ethereum_strict.check_fork(rpc, "prague")["fork"] == "prague"
    assert calls == ["chain"]
    for key, value in (("hardFork", "Amsterdam"), ("hardFork", None), ("network", "optimism"),
                       ("environment", {}), ("forkConfig", {}), ("forkConfig", {"forkUrl": "https://example.com"})):
        previous = info[key]
        info[key] = value
        with pytest.raises(DovetailError):
            ethereum_strict.check_fork(rpc, "prague")
        info[key] = previous
    rpc.chain_id = 1
    with pytest.raises(DovetailError, match="Sepolia"):
        ethereum_strict.check_fork(rpc, "prague")


def test_gas_floor_and_proof_identity_cannot_be_removed_from_a_plan():
    data = evm.calldata("attest(bytes32,uint8)", ["bytes32", "uint8"], [b"x" * 32, 1])
    raw = bytes.fromhex(data[2:])
    minimum = 1000000 + 21000 + sum(4 if byte == 0 else 16 for byte in raw)
    assert ethereum_strict.attestation_gas(data, "prague") == minimum
    assert ethereum_strict.attestation_gas("0x" + "ff" * 100000, "prague") == 4021000
    spec = SimpleNamespace(parameters={"fork": "prague"})
    value = ethereum_tools.TransactionPlan(schema_version="dovetail-ethereum-plan-v2", fork="prague",
        proof_artifact_digest="a" * 64, action="attest", project="vote", actor="alice", spec_digest="b" * 64,
        release_digest="c" * 64, chain_id=31337, sender="0x" + "1" * 40, nonce=0, data=data,
        gas=minimum, max_fee_per_gas=1, max_priority_fee_per_gas=0, created_at=1, expires_at=2)
    ethereum_strict.check_plan(spec, value, "a" * 64)
    for change in ({"gas": minimum - 1}, {"fork": "osaka"}, {"proof_artifact_digest": "d" * 64},
                   {"proof_artifact_digest": None}, {"schema_version": "dovetail-ethereum-plan-v1"}):
        with pytest.raises(DovetailError):
            ethereum_strict.check_plan(spec, value.model_copy(update=change), "a" * 64)


def test_release_artifact_cannot_replace_bytes_claims_or_progress(tmp_path):
    store = Store(tmp_path / "node")
    try:
        runtime, creation, _claims = ethereum_strict.inputs(REPO)
        report = proof_report(runtime, creation)
        store.put(report)
        value = ethereum_strict.artifact(REPO, report)
        ethereum_strict.check_artifact(REPO, store, value)
        for change in ({"creation_bytecode": "0x00"}, {"runtime_bytecode": "0x00"},
                       {"runtime_code_hash": "0x" + "0" * 64}, {"attestation_progress": {}},
                       {"covered_forks": ["amsterdam"]}):
            with pytest.raises(DovetailError):
                ethereum_strict.check_artifact(REPO, store, {**value, **change})
        altered = copy.deepcopy(report)
        altered["claim_binding"]["claims"] = []
        with pytest.raises(DovetailError):
            ethereum_strict.check_artifact(REPO, store, {**value, "report_digest": store.put(altered)})
    finally:
        store.close()


@pytest.fixture
def project(tmp_path):
    service = Service(tmp_path / "node", repository=REPO)
    participants = [call(service, "identity.create", identity=name) for name in ("alice", "bob", "carol")]
    accounts = {}
    for name in ("alice", "bob", "carol"):
        service.actor = name
        accounts[name] = call(service, "wallet.create")["address"]
    service.actor = "alice"
    profile = profile_named("ethereum-ballot-v2")
    created = call(service, "project.create", project="vote", goal="Deploy exact proved code", profile=profile.id,
                   participants=participants, parameters={"accounts": accounts}, accepted_assumptions=list(profile.assumptions))
    assert created["specification"]["limits"]["timeout_seconds"] == 1800
    for name in accounts:
        signature = service.keys.sign(name, "requirements", created["spec_digest"], created["spec_digest"])
        call(service, "requirements.import-approval", project="vote", approval=signature.model_dump(mode="json"))
    call(service, "candidate.create", project="vote")
    yield service
    service.close()


def test_explicit_timeout_is_preserved(project):
    _row, spec = project._project("vote")
    created = call(project, "project.create", project="short", goal=spec.goal, profile=spec.profile,
                   participants=[participant.model_dump() for participant in spec.participants], parameters=spec.parameters,
                   accepted_assumptions=spec.accepted_assumptions, limits={"timeout_seconds": 30})
    assert created["specification"]["limits"]["timeout_seconds"] == 30


def test_proof_check_uses_remaining_job_budget_without_resetting_it(project, monkeypatch, tmp_path):
    row, spec = project._project("vote")
    candidate = Candidate.model_validate(project.store.get(row["candidate_digest"]))
    verifier = Verifier(project.store, REPO, tmp_path / "worker")
    deadline = time.monotonic() + 30
    verifier.deadline = deadline
    verifier.output_limit = spec.limits.max_output_bytes
    runtime, creation, _claims = ethereum_strict.inputs(REPO)
    report = proof_report(runtime, creation)
    def command(_command, **_kwargs):
        assert verifier.deadline == deadline
        (verifier.workspace / "ethereum-proof.json").write_bytes(canonical(report))
    monkeypatch.setattr(verifier, "command", command)
    checked, source = ethereum_proof.run_check(verifier, spec, candidate)
    assert checked == report and source == fingerprint(REPO)
    assert verifier.deadline == deadline


def test_public_approval_and_submission_recheck_proof_scope(project, monkeypatch):
    row, spec = project._project("vote")
    row["release_digest"] = "c" * 64
    proof = "a" * 64
    runtime, creation, _claims = ethereum_strict.inputs(REPO)
    artifact = {"creation_bytecode": "0x" + creation.hex(), "runtime_bytecode": "0x" + runtime.hex()}
    rpc = SimpleNamespace(chain_id=31337, check_chain=lambda: None, genesis=lambda: "0x" + "d" * 64,
                          call=lambda method, _args: {"eth_estimateGas": "0x186a0", "eth_getTransactionCount": "0x0",
                                                     "eth_getBalance": hex(10**19)}[method])
    monkeypatch.setattr(ethereum_tools, "configuration", lambda *_args: (row, spec, None, proof, artifact, rpc))
    prepared = call(project, "ethereum.plan-deploy", project="vote")
    assert prepared["plan"]["schema_version"] == "dovetail-ethereum-plan-v2"
    assert prepared["plan"]["fork"] == "amsterdam" and prepared["plan"]["proof_artifact_digest"] == proof
    call(project, "ethereum.approve", project="vote", plan_digest=prepared["plan_digest"])
    for mutation in ({"fork": "osaka"}, {"proof_artifact_digest": "e" * 64},
                     {"schema_version": "dovetail-ethereum-plan-v1"}):
        identity = project.store.put({**prepared["plan"], **mutation})
        for tool in ("ethereum.approve", "ethereum.submit"):
            rejected = project.invoke(tool, {"project": "vote", "plan_digest": identity})
            assert rejected["error"]["code"] == "transaction_proof_mismatch", rejected


@pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="requires the pinned local EVM")
@pytest.mark.parametrize("fork", ethereum_proof.FORKS)
def test_exact_bytecode_events_and_gas_on_every_covered_fork(tmp_path, fork):
    store = Store(tmp_path / "node")
    try:
        runtime, creation, _claims = ethereum_strict.inputs(REPO)
        contract = ethereum_strict.artifact(REPO, proof_report(runtime, creation))
        result = evm.regression_tests(store, tmp_path / "evm", contract, fork=fork)
        assert "exact-committed-events" in result["cases"] and "proved-attestation-gas-budget" in result["cases"]
    finally:
        store.close()
