"""Lifecycle identities must survive transport and reject tampering, ambiguity and stale requests."""
from __future__ import annotations

import os
import sys
import time

import pytest
from pydantic import ValidationError

from pxc.dovetail.encoding import canonical, decode, digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.identity import KeyStore, verify
from pxc.dovetail.models import Candidate, Limits, SourceFile
from pxc.dovetail.store import Store, file_digest


@pytest.fixture
def store(tmp_path):
    value = Store(tmp_path / "dovetail")
    yield value
    value.close()


def test_json_has_one_unambiguous_identity():
    assert digest({"a": 1, "b": ["λ"]}) == digest(decode('{"b":["λ"],"a":1}'))
    for value in ('{"a":1,"a":2}', '{"v":NaN}', '{"v":Infinity}', '{"v":1e999}', '"\\ud800"'):
        with pytest.raises(DovetailError, match="JSON"):
            decode(value)
    with pytest.raises(DovetailError):
        canonical({"v": float("nan")})


def test_artifacts_are_verified_when_read_and_never_follow_links(store, tmp_path):
    identity = store.put({"requirements": ["one"]})
    assert store.get(identity) == {"requirements": ["one"]}
    target = store.blobs / identity
    os.chmod(target, 0o600)
    target.write_bytes(b'{}')
    with pytest.raises(DovetailError, match="digest"):
        store.get(identity)
    target.unlink()
    outside = tmp_path / "outside"
    outside.write_bytes(b'{}')
    target.symlink_to(outside)
    with pytest.raises(DovetailError, match="symbolic"):
        store.get(identity)
    with pytest.raises(DovetailError):
        store.get("../../outside")


def test_large_artifact_copies_verify_content_before_installing(store, tmp_path):
    source = tmp_path / "build-output"
    source.write_bytes(b"executable payload\n" * 100000)
    identity = store.put_file(source)
    destination = tmp_path / "installed"
    store.copy_artifact(identity, destination, 0o500)
    assert file_digest(destination) == identity
    assert destination.stat().st_mode & 0o777 == 0o500
    artifact = store.blobs / identity
    os.chmod(artifact, 0o600)
    artifact.write_bytes(b"corrupt")
    with pytest.raises(DovetailError, match="digest"):
        store.copy_artifact(identity, destination, 0o500)
    assert file_digest(destination) == identity
    assert not list(tmp_path.glob(".installed.*.tmp"))


def test_signatures_bind_the_roster_purpose_context_and_artifact(store):
    keys = KeyStore(store.home)
    alice, bob = keys.create("alice"), keys.create("bob")
    roster = {"alice": alice["public_key"], "bob": bob["public_key"]}
    subject, context = digest({"result": 1}), digest({"project": "ballot"})
    signed = keys.sign("alice", "attestation", subject, context)
    verify(signed, purpose="attestation", subject=subject, context=context, trusted_keys=roster)
    for changes in ({"purpose": "requirements"}, {"subject_digest": digest({"result": 0})},
                    {"context_digest": digest({"project": "other"})}, {"signer": "bob"},
                    {"signature": "00" * 64}):
        with pytest.raises(DovetailError):
            verify(signed.model_copy(update=changes), purpose="attestation", subject=subject,
                   context=context, trusted_keys=roster)
    with pytest.raises(DovetailError):
        verify(signed, purpose="attestation", subject=subject, context=context,
               trusted_keys={"alice": bob["public_key"]})
    assert (keys.root / "alice.ed25519").stat().st_mode & 0o777 == 0o600
    with pytest.raises(DovetailError, match="already exists"):
        keys.create("alice")


def test_job_idempotency_does_not_reuse_a_result_for_changed_inputs(store):
    job, created = store.start_job("verify", "demo", "a" * 64, {"value": 1}, "request1")
    assert created
    duplicate, created = store.start_job("verify", "demo", "a" * 64, {"value": 1}, "request1")
    assert not created and duplicate["id"] == job["id"]
    with pytest.raises(DovetailError, match="different request"):
        store.start_job("verify", "demo", "b" * 64, {"value": 1}, "request1")
    store.transition_job(job["id"], "queued", "running")
    store.transition_job(job["id"], "running", "succeeded", result={"passed": True})
    assert store.get(store.job(job["id"])["result_digest"]) == {"passed": True}
    with pytest.raises(DovetailError):
        store.transition_job(job["id"], "queued", "running")
    with pytest.raises(DovetailError):
        store.transition_job(job["id"], "succeeded", "running")


def test_paths_and_limits_cannot_escape_the_approved_build_boundary():
    for path in ("../Keys.lean", "/tmp/Input.lean", "a/../Input.lean", ".lake/Input.lean", "a\\Input.lean", "a//Input.lean"):
        with pytest.raises(ValidationError):
            SourceFile(path=path, sha256="a" * 64)
    with pytest.raises(ValidationError):
        Limits(memory_mib=4096)
    with pytest.raises(ValidationError):
        Candidate(spec_digest="a" * 64, profile_digest="b" * 64,
                  files=[SourceFile(path="a.lean", sha256="c" * 64)] * 2)


def test_subprocess_deadline_kills_descendants_after_the_leader_exits(tmp_path):
    from pxc.dovetail.node import process_identity
    from pxc.dovetail.process import run

    marker = tmp_path / "child.pid"
    script = "import os,sys,time; child=os.fork(); " \
             "open(sys.argv[1], 'w').write(str(child)) if child else None; " \
             "os._exit(0) if child else time.sleep(60)"
    with pytest.raises(DovetailError, match="time budget"):
        run([sys.executable, "-c", script, str(marker)], timeout=0.5)
    pid = int(marker.read_text())
    deadline = time.monotonic() + 3
    while process_identity(pid) and time.monotonic() < deadline:
        time.sleep(0.05)
    assert not process_identity(pid)


def test_nonce_history_survives_store_migration_and_scopes_new_chain_instances(tmp_path):
    import sqlite3

    home = tmp_path / "legacy"
    home.mkdir(mode=0o700)
    with sqlite3.connect(home / "state.sqlite3") as db:
        db.execute("CREATE TABLE ethereum_transactions (plan_digest TEXT PRIMARY KEY, project TEXT NOT NULL, actor TEXT NOT NULL, "
                   "chain_id INTEGER NOT NULL, sender TEXT NOT NULL, nonce INTEGER NOT NULL, transaction_hash TEXT NOT NULL, "
                   "signed_digest TEXT NOT NULL, created_at REAL NOT NULL, UNIQUE(chain_id,sender,nonce))")
        db.execute("INSERT INTO ethereum_transactions VALUES('old','p','alice',31337,'account',0,'tx','signed',1)")
    store = Store(home)
    try:
        previous = store.db.execute("SELECT * FROM ethereum_transactions WHERE plan_digest='old'").fetchone()
        assert previous["transaction_hash"] == "tx" and previous["genesis_hash"] == ""
        for genesis in ("a" * 64, "b" * 64):
            store.db.execute("INSERT INTO ethereum_transactions VALUES(?,?,?,?,?,?,?,?,?,?)",
                             (genesis, "p", "alice", 31337, "account", 1, "tx", "signed", 1, genesis))
        with pytest.raises(sqlite3.IntegrityError):
            store.db.execute("INSERT INTO ethereum_transactions VALUES(?,?,?,?,?,?,?,?,?,?)",
                             ("duplicate", "p", "alice", 31337, "account", 1, "tx", "signed", 1, "a" * 64))
    finally:
        store.close()
