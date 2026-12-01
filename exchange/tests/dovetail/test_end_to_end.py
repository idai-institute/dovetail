"""Real independent builds, local nodes and Ethereum, using only Dovetail tools.

Run serially under scripts/resource_limited_run.py with DOVETAIL_E2E=1.
The Ethereum case requires toolchain.install for solc, z3 and anvil first.
"""
from __future__ import annotations

import os
import time
from pathlib import Path

import pytest

from pxc.dovetail.service import Service

pytestmark = pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1",
                                reason="explicit opt-in for serial independent proof builds")
REPO = Path(__file__).resolve().parents[3]


def call(service, tool, **arguments):
    result = service.invoke(tool, arguments)
    assert result["ok"], result
    return result["result"]


def gossip(services, endpoints, context):
    for name, service in services.items():
        result = call(service, "node.sync", context=context,
                      peers=[{"identity": peer, "url": url} for peer, url in endpoints.items() if peer != name])
        assert all("error" not in peer for peer in result["peers"]), result


def build(service, project, key):
    result = call(service, "candidate.build", project=project, idempotency_key=key)
    job = result["id"]
    deadline = time.monotonic() + call(service, "project.show", project=project)["specification"]["limits"]["timeout_seconds"] + 120
    while True:
        state = call(service, "jobs.show", job=job)
        if state["state"] not in {"queued", "running"}:
            break
        assert time.monotonic() < deadline, state
        time.sleep(0.5)
    assert state["state"] == "succeeded", state
    assert call(service, "candidate.build", project=project, idempotency_key=key)["id"] == job
    return state["result"]["release_digest"]


@pytest.mark.parametrize("ethereum", [False, True, "strict"], ids=["public-ballot", "ethereum-ballot", "ethereum-proof-checked"])
def test_independent_nodes_build_deploy_and_certify(tmp_path, ethereum):
    services = {name: Service(tmp_path / name, name, repository=REPO) for name in ("alice", "bob", "carol")}
    alice = services["alice"]
    try:
        roster = [call(service, "identity.create", identity=name) for name, service in services.items()]
        parameters = {"choices": ["experiment-a", "experiment-b", "experiment-c"]}
        if ethereum:
            wallets = {name: call(service, "wallet.create")["address"] for name, service in services.items()}
            chain = call(alice, "evm.start", **({"fork": "amsterdam"} if ethereum == "strict" else {}))
            if ethereum == "strict":
                assert chain["fork"] == "amsterdam"
            parameters.update(chain_id=31337, rpc_url=chain["rpc_url"], accounts=wallets)
        profile_id = "ethereum-ballot-v2" if ethereum == "strict" else "ethereum-ballot-v1" if ethereum else "voting-unanimous-v1"
        profile = call(alice, "profiles.show", profile=profile_id)
        project = call(alice, "project.create", project="vote", goal="Choose the next experiment.",
                       profile=profile_id, participants=roster, parameters=parameters,
                       accepted_assumptions=list(profile["assumptions"]))
        for service in services.values():
            if service is not alice:
                call(service, "project.import", **call(alice, "project.export", project="vote"))
            approval = call(service, "requirements.approve", project="vote", spec_digest=project["spec_digest"])["approval"]
            call(alice, "requirements.import-approval", project="vote", approval=approval)
        call(alice, "candidate.create", project="vote")
        exported = call(alice, "project.export", project="vote")
        for service in services.values():
            call(service, "project.import", **exported)
        if ethereum:
            call(alice, "evm.fund", project="vote")
        endpoints, releases, deployments = {}, {}, {}
        for name, service in services.items():
            releases[name] = build(service, "vote", "first")
            if ethereum == "strict":
                release = service.store.get(releases[name])
                receipt = service.store.get(release["receipt_digest"])
                assert receipt["axes"]["evm-refinement"]["status"] == "passed" and "solidity" not in receipt["axes"]
                artifact = service.store.get(receipt["axes"]["evm-refinement"]["artifact"])
                proof_report = service.store.get(artifact["report_digest"])
                assert proof_report["status"] == "verified" and len(proof_report["claim_binding"]["claims"]) == 20
                assurance = call(service, "ethereum.assurance", project="vote")
                assert assurance["complete_registry_refinement"] and assurance["local_release"]["status"] == "verified"
                assert call(service, "artifacts.read", project="vote", digest=artifact["report_digest"])["digest"] == artifact["report_digest"]
            plan = call(service, "deploy.plan", project="vote", release_digest=releases[name])["plan_digest"]
            call(service, "deploy.approve", project="vote", plan_digest=plan)
            applied = call(service, "deploy.apply", project="vote", plan_digest=plan)
            deployments[name] = applied["deployment"]
            assert call(service, "deploy.apply", project="vote", plan_digest=plan) == applied
            if name == "alice":
                report = call(alice, "release.export", project="vote", release_digest=releases[name])["report"]
                inspected = call(services["bob"], "release.inspect", project="vote", report=report)
                assert not inspected["deployment_authority_granted"] and inspected["same_runtime_bytes"] is None
                refused = services["bob"].invoke("deploy.plan", {"project": "vote", "release_digest": releases[name]})
                assert refused["error"]["code"] == "local_verification_required"
        compared = call(services["bob"], "release.inspect", project="vote", report=report)
        assert compared["same_runtime_bytes"] and not compared["deployment_authority_granted"]
        for name, service in services.items():
            endpoints[name] = call(service, "node.start")["url"]
        if ethereum:
            plan = call(alice, "ethereum.plan-deploy", project="vote")["plan_digest"]
            call(alice, "ethereum.approve", project="vote", plan_digest=plan)
            transaction = call(alice, "ethereum.submit", project="vote", plan_digest=plan)
            call(alice, "evm.mine", blocks=1)
            assert call(alice, "ethereum.transaction", project="vote", plan_digest=plan)["state"] == "confirmed"
            for service in services.values():
                call(service, "ethereum.bind", project="vote", transaction_hash=transaction["transaction_hash"])
        contexts = [call(service, "voting.open", project="vote", session="first")["context"] for service in services.values()]
        assert len(set(contexts)) == 1
        context = contexts[0]
        for name, service in services.items():
            call(service, "voting.cast", context=context, choice=0 if name == "alice" else 1)
        gossip(services, endpoints, context)
        for service in services.values():
            call(service, "voting.attest", context=context)
        gossip(services, endpoints, context)
        certificates = [call(service, "voting.certify", context=context) for service in services.values()]
        assert len({certificate["certificate_digest"] for certificate in certificates}) == 1
        assert all(certificate["winner"] == 1 for certificate in certificates)
        original_pid = call(alice, "node.status")["pid"]
        assert call(alice, "node.stop")["state"] == "stopped"
        assert call(alice, "node.start")["pid"] != original_pid
        assert not alice.invoke("voting.cast", {"context": context, "choice": 2})["ok"]
        assert call(alice, "voting.certify", context=context)["certificate_digest"] == certificates[0]["certificate_digest"]
        if ethereum:
            for name, service in services.items():
                plan = call(service, "ethereum.plan-attest", project="vote", context=context)["plan_digest"]
                if ethereum == "strict":
                    value = service.store.get(plan)
                    from pxc.dovetail.ethereum_strict import attestation_gas
                    for change, code in [({"gas": attestation_gas(value["data"], value["fork"]) - 1}, "transaction_gas_insufficient"),
                                         ({"proof_artifact_digest": "f" * 64}, "transaction_proof_mismatch"),
                                         ({"fork": "osaka"}, "transaction_proof_mismatch")]:
                        altered = service.store.put({**value, **change})
                        for tool in ("ethereum.approve", "ethereum.submit"):
                            refused = service.invoke(tool, {"project": "vote", "plan_digest": altered})
                            assert refused["error"]["code"] == code, refused
                call(service, "ethereum.approve", project="vote", plan_digest=plan)
                transaction = call(service, "ethereum.submit", project="vote", plan_digest=plan)
                repeated = call(service, "ethereum.submit", project="vote", plan_digest=plan)
                assert repeated["transaction_hash"] == transaction["transaction_hash"]
                if name != "carol":
                    assert not call(service, "ethereum.status", project="vote")["finalized"]
            call(alice, "evm.mine", blocks=1)
            states = [call(service, "ethereum.status", project="vote") for service in services.values()]
            assert all(state["finalized"] and state["winning_choice"] == 1
                       and state["signed"] == [True, True, True] for state in states)
            assert len({state["result_root"] for state in states}) == 1
        else:
            for service in services.values():
                assert call(service, "node.stop")["state"] == "stopped"
            call(alice, "deploy.state", project="vote", deployment=deployments["alice"], state="paused")
            assert not alice.invoke("voting.cast", {"context": context, "choice": 0})["ok"]
            historical = call(alice, "voting.status", context=context)
            assert historical["certificate"] and not historical["execution_enabled"]
            call(alice, "deploy.state", project="vote", deployment=deployments["alice"], state="running")
            assert call(alice, "voting.certify", context=context)["certificate_digest"] == certificates[0]["certificate_digest"]
            revised = call(alice, "project.revise", project="vote", expected_spec_digest=project["spec_digest"],
                           parameters={**parameters, "round": 1})
            assert call(alice, "deploy.show", project="vote")["deployments"][0]["effective_state"] == "blocked"
            proposal = call(alice, "project.export", project="vote")
            for service in services.values():
                if service is not alice:
                    call(service, "project.adopt", **proposal, expected_spec_digest=project["spec_digest"],
                         expected_candidate_digest=call(service, "project.show", project="vote")["candidate_digest"])
                approval = call(service, "requirements.approve", project="vote", spec_digest=revised["spec_digest"])["approval"]
                call(alice, "requirements.import-approval", project="vote", approval=approval)
            call(alice, "candidate.create", project="vote")
            upgraded = build(alice, "vote", "upgrade")
            assert alice.invoke("deploy.plan", {"project": "vote", "release_digest": upgraded})["error"]["code"] == "deployment_conflict"
            plan = call(alice, "deploy.plan", project="vote", release_digest=upgraded, previous_release=releases["alice"])["plan_digest"]
            call(alice, "deploy.approve", project="vote", plan_digest=plan)
            deployment = call(alice, "deploy.apply", project="vote", plan_digest=plan)["deployment"]
            assert alice.invoke("voting.cast", {"context": context, "choice": 0})["error"]["code"] == "session_stale"
            history = call(alice, "voting.status", context=context)
            assert history["certificate"] and not history["execution_enabled"]
            new_context = call(alice, "voting.open", project="vote", session="first")["context"]
            assert new_context != context
            call(alice, "voting.cast", context=new_context, choice=2)
            call(alice, "deploy.state", project="vote", deployment=deployment, state="revoked")
            assert not alice.invoke("deploy.state", {"project": "vote", "deployment": deployment, "state": "running"})["ok"]
            assert not alice.invoke("deploy.apply", {"project": "vote", "plan_digest": plan})["ok"]
            locks = alice.store.db.execute("SELECT COUNT(*) FROM signing_locks WHERE signer='alice'").fetchone()[0]
            assert locks >= 3
    finally:
        alice.invoke("evm.stop")
        for service in services.values():
            service.invoke("node.stop")
            service.close()


def test_private_projection_builds_on_both_participants_and_uses_real_transport(tmp_path):
    services = {name: Service(tmp_path / name, name, repository=REPO) for name in ("alice", "bob")}
    provider, client = services.values()
    try:
        roster = [{**call(service, "identity.create", identity=name), "role": "provider" if name == "alice" else "client"}
                  for name, service in services.items()]
        profile = call(provider, "profiles.show", profile="data-access-v1")
        project = call(provider, "project.create", project="data", goal="Release names while retaining private notes.",
                       profile="data-access-v1", participants=roster, parameters={"allowed_fields": ["name"]},
                       accepted_assumptions=list(profile["assumptions"]))
        call(client, "project.import", **call(provider, "project.export", project="data"))
        for service in services.values():
            approval = call(service, "requirements.approve", project="data", spec_digest=project["spec_digest"])["approval"]
            call(provider, "requirements.import-approval", project="data", approval=approval)
        call(provider, "candidate.create", project="data")
        call(client, "project.import", **call(provider, "project.export", project="data"))
        for service in services.values():
            job = call(service, "jobs.submit", project="data", kind="build", idempotency_key="first")["job"]["id"]
            call(service, "jobs.start", job=job)
            deadline = time.monotonic() + 180
            while True:
                state = call(service, "jobs.show", job=job)
                if state["state"] not in {"queued", "running"}:
                    break
                assert time.monotonic() < deadline, state
                time.sleep(0.25)
            assert state["state"] == "succeeded", state
            plan = call(service, "deploy.plan", project="data", release_digest=state["result"]["release_digest"])["plan_digest"]
            call(service, "deploy.approve", project="data", plan_digest=plan)
            call(service, "deploy.apply", project="data", plan_digest=plan)
        endpoint = call(provider, "node.start")["url"]
        secret = "never-leave-provider-private-sentinel"
        dataset = call(provider, "data.load", project="data", rows=[[["name", "Ada"], ["notes", secret]]])["dataset"]
        arguments = {"project": "data", "dataset": dataset, "fields": ["name", "notes"], "provider_url": endpoint, "request_id": "a" * 32}
        for _attempt in range(40):
            response = client.invoke("data.query", arguments)
            if response["ok"] or response["error"]["code"] != "provider_unavailable":
                break
            time.sleep(0.25)
        assert response["ok"], response
        assert response["result"]["response"]["rows"] == [[["name", "Ada"]]]
        assert call(client, "data.query", **arguments) == response["result"]
        assert secret not in str(call(provider, "project.export", project="data"))
        for service in services.values():
            assert all(secret.encode() not in path.read_bytes() for path in service.store.blobs.iterdir()
                       if path.stat().st_size < 1_000_000)
        call(provider, "data.forget", project="data", dataset=dataset)
        assert not client.invoke("data.query", arguments)["ok"]
    finally:
        for service in services.values():
            service.invoke("node.stop")
            service.close()
