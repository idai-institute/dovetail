"""Host proof reuse requires explicit policy, authentic cache bytes and unchanged inputs."""
import copy
import os
from pathlib import Path
from types import SimpleNamespace

import pytest
from pydantic import ValidationError

from pxc.dovetail import ethereum_strict, host_cache, verification
from pxc.dovetail.encoding import canonical, decode, digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.models import Candidate, ProjectSpec, SourceFile
from pxc.dovetail.profiles import EthereumCachedParameters, profile_named, validate_spec
from pxc.dovetail.store import Store
from pxc.host import showcase_ethereum

from test_ethereum_proof import proof_report

REPO = Path(__file__).resolve().parents[3]


@pytest.fixture
def cache(tmp_path, monkeypatch):
    root = tmp_path / "cache"
    monkeypatch.setenv("DOVETAIL_HOST_PROOF_CACHE", str(root))
    inputs = {"source": "approved", "dependency": "approved", "checker": "approved"}
    monkeypatch.setattr(host_cache, "inventory", lambda _: dict(inputs))
    runtime, creation, _ = ethereum_strict.inputs(REPO)
    value = {"schema_version": "dovetail-host-proof-cache-v1", "inputs": dict(inputs),
             "kernel": {"status": "verified"}, "compiled_code_audit": {"status": "verified"},
             "evm_report": proof_report(runtime, creation), "started_at": "2026-01-01T00:00:00Z",
             "finished_at": "2026-01-01T00:10:00Z"}
    host_cache.publish(root, value)
    return root, inputs, value


def specification(profile_id=host_cache.PROFILE):
    profile = profile_named(profile_id)
    names = ("alice", "bob", "carol")
    return validate_spec(ProjectSpec(project="vote", goal="Use the reviewed local Ethereum ballot",
        profile=profile.id, participants=[{"identity": name, "public_key": f"{i + 1:02x}" * 32} for i, name in enumerate(names)],
        parameters={"choices": ["one", "two", "three"], "accounts": {name: "0x" + f"{i + 1:02x}" * 20 for i, name in enumerate(names)}},
        requirements=[{"id": name, "description": text} for name, text in profile.guarantees.items()],
        accepted_assumptions=list(profile.assumptions), library_commit="a" * 40))


def test_cached_profile_requires_distinct_explicit_host_trust_and_local_chain():
    strict, cached = profile_named("ethereum-ballot-v2"), profile_named(host_cache.PROFILE)
    assert digest(strict) == "fd957e61490b483c7ecd8656fc107e98e8cba0eb459cfea2a0774f9413a836dc"
    assert host_cache.ASSUMPTION not in strict.assumptions and host_cache.ASSUMPTION in cached.assumptions
    assert "host-cache" in cached.required_axes and "host-cache" not in strict.required_axes
    with pytest.raises(ValidationError):
        EthereumCachedParameters(chain_id=11155111)


def test_hit_is_authenticated_and_reports_original_check_time(cache):
    root, _, value = cache
    loaded = host_cache.load(REPO)
    assert loaded["provenance"]["entry_digest"] == digest(value)
    assert loaded["provenance"]["proof_finished_at"] == value["finished_at"]
    assert loaded["provenance"]["mode"] == "trusted-host-cache"
    assert "did not independently replay" in loaded["provenance"]["boundary"]
    envelope = decode((root / "entry.json").read_bytes())
    envelope["entry"]["kernel"]["status"] = "forged"
    (root / "entry.json").write_bytes(canonical(envelope))
    with pytest.raises(DovetailError, match="authentication failed"):
        host_cache.load(REPO)


@pytest.mark.parametrize("changed", ["source", "dependency", "checker"])
def test_changed_input_fails_without_falling_back_to_replay(cache, changed):
    _, inputs, _ = cache
    inputs[changed] = "changed"
    with pytest.raises(DovetailError, match="will not silently replay"):
        host_cache.load(REPO)


def test_missing_cache_is_actionable_and_read_only(tmp_path):
    root = tmp_path / "missing"
    with pytest.raises(DovetailError, match="showcase cache warm"):
        host_cache.load(REPO, root=root)
    assert not root.exists()


@pytest.mark.parametrize("unsafe", ["symlink", "hardlink", "public", "directory", "root-symlink"])
def test_untrusted_filesystem_entries_are_rejected(cache, tmp_path, unsafe):
    root, _, _ = cache
    path = root / "entry.json"
    if unsafe == "symlink":
        saved = root / "saved"
        path.rename(saved)
        path.symlink_to(saved)
    elif unsafe == "hardlink":
        os.link(path, root / "linked")
    elif unsafe == "public":
        path.chmod(0o644)
    elif unsafe == "directory":
        path.unlink()
        path.mkdir(mode=0o700)
    else:
        link = tmp_path / "link"
        link.symlink_to(root, target_is_directory=True)
        root = link
    with pytest.raises(DovetailError):
        host_cache.load(REPO, root=root)


def test_authenticated_but_incomplete_or_wrong_proof_target_is_rejected(cache):
    root, _, value = cache
    changed = copy.deepcopy(value)
    changed["evm_report"]["runtime_sha256"] = "a" * 64
    host_cache.publish(root, changed)
    with pytest.raises(DovetailError):
        host_cache.load(REPO)
    changed = copy.deepcopy(value)
    del changed["kernel"]
    host_cache.publish(root, changed)
    with pytest.raises(DovetailError, match="incomplete"):
        host_cache.load(REPO)


def test_inventory_checks_source_dependencies_and_executed_binaries(tmp_path, monkeypatch):
    repository, toolchain = tmp_path / "repo", tmp_path / "toolchain"
    paths = [repository / "exchange/src/pxc/demo.py", toolchain / "bin/lean", toolchain / "lib/lean/libLean.so",
             toolchain / "src/lean/Init.lean", repository / ".lake/build/bin/dovetail-node-core.rsp"]
    for base in (repository, repository / "ethereum"):
        paths += [base / ".lake/packages/example/Proof.lean", base / ".lake/packages/example/.lake/build/lib/lean/Proof.olean",
                  base / ".lake/build/lib/lean/Local.olean"]
        paths += [base / ".lake/build/bin" / name for name in ("dovetail-audit", "dovetail-node-core", "dovetail-evm-audit")]
    paths += [repository / ".lake/build/ir" / name for name in
              ("DovetailNodeCore.c", "Dovetail/Runtime/Ballot.c", "Dovetail/Runtime/Projection.c")]
    for path in paths:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("original")
    monkeypatch.setattr(host_cache.subprocess, "run", lambda *a, **k: SimpleNamespace(stdout=str(toolchain / "bin/lean")))
    original = host_cache.inventory(repository)
    for path in paths[:5] + [repository / ".lake/packages/example/Proof.lean", repository / ".lake/build/bin/dovetail-node-core"]:
        previous = path.stat()
        path.write_text("modified")
        os.utime(path, ns=(previous.st_atime_ns, previous.st_mtime_ns))
        assert host_cache.inventory(repository) != original, path
        path.write_text("original")
        assert host_cache.inventory(repository) == original
    (repository / ".lake/packages/example/.lake/build/lib/lean/Proof.olean").write_text("not loaded on a cache hit")
    assert host_cache.inventory(repository) == original


def test_quick_verifier_skips_proof_processes_but_runs_runtime_tests(cache, tmp_path, monkeypatch):
    from pxc.dovetail import evm
    spec = specification()
    candidate = Candidate(spec_digest=digest(spec), profile_digest=spec.profile_digest,
                          implementation={"source_digest": verification.fingerprint(REPO)})
    ran = []
    monkeypatch.setattr(verification, "NativeCore", lambda *_: object())
    monkeypatch.setattr(host_cache, "runtime_inputs", lambda _: {"native/bin/dovetail-node-core": tmp_path / "native"})
    (tmp_path / "native").write_bytes(b"native")
    root, inputs, value = cache
    inputs["native/bin/dovetail-node-core"] = host_cache.file_hash(tmp_path / "native")
    value["inputs"] = dict(inputs)
    host_cache.publish(root, value)
    monkeypatch.setattr(verification, "native_checks", lambda _core, choices: ran.append(("native", choices)) or {})
    monkeypatch.setattr(evm, "regression_tests", lambda *a, **k: ran.append(("evm", k["fork"])) or {})
    store = Store(tmp_path / "node")
    monkeypatch.setattr(store, "put_file", lambda _: store.put_bytes(b"native"))
    try:
        verifier = verification.Verifier(store, REPO, tmp_path / "work")
        monkeypatch.setattr(verifier, "command", lambda *a, **k: pytest.fail("quick cache hit started a proof process"))
        result = verifier.verify(spec, candidate)
        assert result["deployable"] and ran == [("native", 3), ("evm", "amsterdam")]
        axes = result["receipt"]["axes"]
        assert all(axis["status"] == "passed" for axis in axes.values())
        assert store.get(axes["host-cache"]["artifact"])["mode"] == "trusted-host-cache"
        assert "no independent EVM replay" in axes["evm-refinement"]["summary"]
        for invalid_spec, invalid_candidate in (
            (spec.model_copy(update={"accepted_assumptions": []}), candidate),
            (spec, candidate.model_copy(update={"files": [SourceFile(path="Candidate.lean", sha256="a" * 64)]})),
        ):
            invalid_candidate = invalid_candidate.model_copy(update={"spec_digest": digest(invalid_spec)})
            with pytest.raises(DovetailError, match="explicit host trust"):
                verifier.verify(invalid_spec, invalid_candidate)
    finally:
        store.close()


def test_strict_verification_never_uses_host_cache(cache, tmp_path, monkeypatch):
    spec = specification("ethereum-ballot-v2")
    candidate = Candidate(spec_digest=digest(spec), profile_digest=spec.profile_digest,
                          implementation={"source_digest": verification.fingerprint(REPO)})
    monkeypatch.setattr(host_cache, "load", lambda *_: pytest.fail("strict verification consulted the host cache"))
    store = Store(tmp_path / "node")
    try:
        verifier = verification.Verifier(store, REPO, tmp_path / "work")
        def proof_command(*_args, **_kwargs):
            raise RuntimeError("strict proof build reached")
        monkeypatch.setattr(verifier, "command", proof_command)
        with pytest.raises(RuntimeError, match="strict proof build reached"):
            verifier.verify(spec, candidate)
    finally:
        store.close()


def test_quick_prompt_and_bootstrap_disclose_reuse_and_do_not_approve_protocols(tmp_path):
    root = tmp_path / "quick"
    config = showcase_ethereum.initialize(SimpleNamespace(dir=root, workspace=REPO, backend="codex", lean="real",
        model=None, task=None, accept_demo_assumptions=True, verification="trusted-host-cache"))
    assert config["profile"] == host_cache.PROFILE
    prompt = showcase_ethereum.prompt("alice", config)
    assert "never claim independent proof replay" in prompt and "timeout_seconds=600" in prompt
    assert not (root / "runtime.json").exists()
