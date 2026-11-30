"""Adversarial peer behavior and crash-safe signing invariants."""
from __future__ import annotations

import copy
import itertools
import os
from pathlib import Path

import pytest

from pxc.dovetail.encoding import blob_digest, digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.identity import KeyStore
from pxc.dovetail.models import Participant, ProjectSpec
from pxc.dovetail.profiles import validate_spec
from pxc.dovetail.runtime import NativeCore
from pxc.dovetail.store import Store
from pxc.dovetail.voting import Ballot, Certificate, Session, SignedBallot, Voting


def specification_oracle(operation, **args):
    if operation == "lock":
        return args["previous"] in (None, args["proposed"])
    if operation == "complete":
        return sorted(args["signers"]) == [0, 1, 2]
    if operation == "tally":
        count, votes = args["choices"], args["ballots"]
        if count < 2 or len(votes) != 3 or any(v < 0 or v >= count for v in votes):
            return None
        return max(range(count), key=votes.count)
    raise AssertionError(operation)


def nodes(root, core=specification_oracle):
    stores = {name: Store(root / name) for name in ("alice", "bob", "carol")}
    keys = {name: KeyStore(store.home) for name, store in stores.items()}
    roster = [Participant(**keys[name].create(name)) for name in stores]
    spec = validate_spec(ProjectSpec(project="ballot", goal="Choose the next experiment.",
                                     profile="voting-unanimous-v1", participants=roster,
                                     parameters={"choices": ["raft", "paxos", "hotstuff"]}, library_commit="0" * 40))
    session = Session(spec_digest=digest(spec), candidate_digest="a" * 64, session="experiment")
    result = {name: Voting(stores[name], keys[name], name, spec, session, core) for name in stores}
    for node in result.values():
        node.open()
    return result


@pytest.fixture
def committee(tmp_path):
    parties = nodes(tmp_path)
    yield parties
    for node in parties.values():
        node.store.close()


def deliver(parties, messages):
    for node, message in itertools.product(parties.values(), messages):
        node.receive(message)


def complete_ballot(parties):
    deliver(parties, [node.cast(choice) for node, choice in zip(parties.values(), [2, 1, 2])])
    deliver(parties, [node.attest() for node in parties.values()])
    certificates = [node.certify() for node in parties.values()]
    assert len({c["certificate_digest"] for c in certificates}) == 1
    assert certificates[0]["winner"] == 2
    return certificates[0]["certificate"]


def test_three_separate_nodes_certify_and_verify_the_same_result(committee):
    certificate = complete_ballot(committee)
    for node in committee.values():
        assert node.verify_certificate(Certificate.model_validate(certificate))["valid"]
        assert node.status()["state"] == "certified"
        assert len(list(node.keys.root.glob("*.ed25519"))) == 1


def test_signing_lock_survives_restart_and_retries_are_idempotent(committee):
    alice = committee["alice"]
    first = alice.cast(1)
    assert alice.cast(1) == first
    home = alice.store.home
    alice.store.close()
    alice.store = Store(home)
    with pytest.raises(DovetailError, match="already signed"):
        alice.cast(2)
    assert alice.cast(1) == first


def test_withholding_does_not_produce_a_certificate(committee):
    deliver(committee, [committee["alice"].cast(0), committee["bob"].cast(1)])
    with pytest.raises(DovetailError) as error:
        committee["alice"].attest()
    assert error.value.code == "ballots_missing"
    assert committee["alice"].status()["certificate"] is None


def test_invalid_signatures_rosters_contexts_and_tallies_are_rejected(committee):
    certificate = complete_ballot(committee)
    for node in committee.values():
        changed = copy.deepcopy(certificate)
        changed["proposal"]["winner"] = 0
        with pytest.raises(DovetailError, match="disagrees"):
            node.receive(changed)
        changed = copy.deepcopy(certificate)
        changed["signatures"][1] = changed["signatures"][0]
        with pytest.raises(DovetailError, match="entire roster"):
            node.receive(changed)
        changed = copy.deepcopy(certificate)
        changed["proposal"]["ballots"][0]["signature"]["signature"] = "00" * 64
        with pytest.raises(DovetailError, match="verification failed"):
            node.receive(changed)
        changed = copy.deepcopy(certificate)
        changed["proposal"]["context"] = "0" * 64
        with pytest.raises(DovetailError, match="another protocol instance"):
            node.receive(changed)


def test_byzantine_equivocation_is_preserved_and_blocks_automatic_attestation(committee):
    deliver(committee, [node.cast(0) for node in committee.values()])
    malicious = committee["bob"]
    alternate = Ballot(context=malicious.context, voter="bob", choice=1)
    signed = SignedBallot(ballot=alternate, signature=malicious.keys.sign("bob", "ballot", digest(alternate), malicious.context))
    committee["alice"].receive(signed.model_dump(mode="json"))
    with pytest.raises(DovetailError) as error:
        committee["alice"].attest()
    assert error.value.code == "equivocation"
    assert len(committee["alice"].status()["ballots"]) == 4


def test_attestation_lock_rejects_another_signed_ballot_set(committee):
    deliver(committee, [node.cast(0) for node in committee.values()])
    alice = committee["alice"]
    attestation = alice.attest()
    assert alice.attest() == attestation
    with pytest.raises(DovetailError) as error:
        alice._locked_signature("attestation", "f" * 64)
    assert error.value.code == "signing_locked"
    home = alice.store.home
    alice.store.close()
    alice.store = Store(home)
    with pytest.raises(DovetailError):
        alice._locked_signature("attestation", "f" * 64)


@pytest.mark.skipif(os.environ.get("DOVETAIL_NATIVE_TESTS") != "1", reason="requires the built native ballot core")
def test_real_native_core_and_three_node_round_trip(tmp_path):
    from pxc.core.config import dovetail_source

    path = dovetail_source() / ".lake/build/bin/dovetail-node-core"
    core = NativeCore(path, blob_digest(path.read_bytes()))
    parties = nodes(tmp_path, core)
    try:
        complete_ballot(parties)
        for count in [2, 3, 16]:
            for votes in ([0, 0, 0], [count - 1] * 3, [0, 1, count - 1], [count, 0, 0], []):
                assert core("tally", choices=count, ballots=votes) == specification_oracle("tally", choices=count, ballots=votes)
    finally:
        for node in parties.values():
            node.store.close()


def test_runtime_hash_is_checked_before_execution(tmp_path):
    file = tmp_path / "runtime"
    file.write_bytes(b"wrong binary")
    with pytest.raises(DovetailError, match="differs"):
        NativeCore(Path(file), "0" * 64)("tally", choices=2, ballots=[0, 0, 0])
