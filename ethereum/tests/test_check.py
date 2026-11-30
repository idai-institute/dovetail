"""Negative cases for dependency completeness and immutable replay inputs."""
from __future__ import annotations

import copy
import importlib.util
from pathlib import Path

import pytest

SPEC = importlib.util.spec_from_file_location("ethereum_check", Path(__file__).parents[1] / "check.py")
checker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(checker)


def inventory():
    return {"status": "inventory", "replay_scope": checker.SCOPE,
            "modules": [{"module": "Jaune.Basic", "imports": ["Mathlib.Data.Nat.Basic"],
                         "file": "/cache/Jaune/Basic.olean"},
                        {"module": checker.TARGET, "imports": ["Jaune.Basic"],
                         "file": "/cache/DovetailEthereum/Audit.olean"}]}


def test_inventory_requires_complete_ordered_graph():
    value = inventory()
    assert len(checker.check_inventory(value)) == 2
    invalid = [None, [], {}, {**value, "replay_scope": ["DovetailEthereum"]},
               {**value, "modules": []}, {**value, "modules": [None]},
               {**value, "modules": value["modules"][1:]},
               {**value, "modules": value["modules"][::-1]},
               {**value, "modules": value["modules"] + value["modules"]}]
    for item in invalid:
        with pytest.raises(ValueError):
            checker.check_inventory(item)


@pytest.mark.parametrize("change", [
    {"module": "Evil.Audit"}, {"module": "Dovetail.../escape"},
    {"file": "/cache/Other/Basic.olean"}, {"file": "Jaune/Basic.olean"},
    {"file": None}, {"imports": "Jaune.Basic"}, {"imports": [1]},
    {"imports": ["Jaune.Missing"]}, {"imports": ["DovetailEthereum.Audit"]},
])
def test_inventory_rejects_path_scope_and_dependency_substitution(change):
    value = inventory()
    value["modules"][0].update(change)
    with pytest.raises(ValueError):
        checker.check_inventory(value)


def reports():
    replay = {"status": "replayed-module", "module": checker.TARGET,
              "roots": ["DovetailEthereum.theorem"], "kernel_checked_declarations": 1,
              "imports_require_replay": True, "axioms_require_audit": True,
              "complete_registry_refinement": False}
    audit = {"status": "audited-module", "module": checker.TARGET,
             "roots": replay["roots"], "axiom_walk_declarations": 2,
             "axioms": ["propext", "Quot.sound"], "complete_registry_refinement": False}
    return replay, audit


def test_paired_reports_are_complete_and_do_not_claim_full_refinement():
    replay, audit = reports()
    checker.validate_results(checker.TARGET, replay, audit)
    for side, changes in [(0, {"kernel_checked_declarations": True}),
                          (0, {"kernel_checked_declarations": 0}),
                          (0, {"imports_require_replay": False}),
                          (0, {"axioms_require_audit": False}),
                          (0, {"complete_registry_refinement": True}),
                          (1, {"module": "Jaune.Basic"}), (1, {"roots": []}),
                          (1, {"axioms": ["sorryAx"]}), (1, {"axioms": ["Lean.ofReduceBool"]}),
                          (1, {"axioms": [{}]}), (1, {"axiom_walk_declarations": True}),
                          (1, {"axiom_walk_declarations": 0}),
                          (1, {"complete_registry_refinement": True})]:
        pair = copy.deepcopy((replay, audit))
        pair[side].update(changes)
        with pytest.raises(ValueError):
            checker.validate_results(checker.TARGET, *pair)


def test_frozen_artifacts_are_copies_and_reject_changes_during_copy(tmp_path):
    source = tmp_path / "source"
    source.write_bytes(b"original")
    paths = {"DovetailEthereum.Audit.olean": source, "checker": source}
    hashes = checker.snapshot(paths)
    target = tmp_path / "frozen"
    checker.freeze_artifacts(paths, hashes, target)
    compiled = target / "DovetailEthereum/Audit.olean"
    assert compiled.read_bytes() == b"original"
    assert compiled.stat().st_ino != source.stat().st_ino
    assert compiled.stat().st_mode & 0o777 == 0o400
    assert (target / "checker").stat().st_mode & 0o777 == 0o500
    source.write_bytes(b"changed")
    assert compiled.read_bytes() == b"original"
    with pytest.raises(ValueError, match="changed"):
        checker.freeze_artifacts(paths, hashes, tmp_path / "changed")
    for identity in ("../escape.olean", "Dovetail/escape.olean", "Dovetail.A.olean.bad"):
        with pytest.raises(ValueError, match="identity"):
            checker.freeze_artifacts({identity: source}, {identity: checker.sha256(source)}, tmp_path / "bad")


def test_companions_and_new_sources_change_the_snapshot(tmp_path, monkeypatch):
    monkeypatch.setattr(checker, "ROOT", tmp_path)
    compiled = tmp_path / "DovetailEthereum/Audit.olean"
    compiled.parent.mkdir()
    compiled.write_bytes(b"module")
    rows = [{"module": checker.TARGET, "file": str(compiled)}]
    before = checker.artifacts(rows)
    compiled.with_name(compiled.name + ".private").write_bytes(b"private")
    assert set(checker.artifacts(rows)) - set(before) == {checker.TARGET + ".olean.private"}
    before_sources = set(checker.sources())
    (tmp_path / "New.lean").write_text("def added := 1\n")
    assert set(checker.sources()) - before_sources == {"ethereum/New.lean"}


def test_bytecode_manifest_rejects_stale_source_and_modified_artifacts(tmp_path, monkeypatch):
    import hashlib
    import json

    root = tmp_path / "ethereum"
    artifacts = root / "artifacts"
    artifacts.mkdir(parents=True)
    monkeypatch.setattr(checker, "ROOT", root)
    source = tmp_path / "exchange/src/pxc/dovetail/contracts/UnanimousBallot.sol"
    source.parent.mkdir(parents=True)
    source.write_bytes(b"contract Target {}")
    manifest = {"schema_version": "dovetail-ethereum-proof-input-v1",
                "source_sha256": checker.sha256(source)}
    for kind, content in (("runtime", b"\x60\x00"), ("creation", b"\x60\x01")):
        (artifacts / (kind + ".hex")).write_text(content.hex() + "\n")
        manifest.update({kind + "_sha256": hashlib.sha256(content).hexdigest(), kind + "_bytes": len(content)})
    (artifacts / "manifest.json").write_text(json.dumps(manifest))
    assert checker.verify_inputs() == ("6000", "6001")
    source.write_bytes(b"contract Other {}")
    with pytest.raises(ValueError, match="Solidity source"):
        checker.verify_inputs()
    source.write_bytes(b"contract Target {}")
    for value in ("6001", "600", "FF00", "not hex"):
        (artifacts / "runtime.hex").write_text(value)
        with pytest.raises(ValueError):
            checker.verify_inputs()


def claim_structure():
    return {"schema_version": "dovetail-ethereum-claim-structure-v1", "claims": checker.CLAIMS,
            "declarations": [{"name": name, "module": "DovetailEthereum.Ballot.Refinement",
                              "descriptor": [name, [], ["const", "ExpectedSpecification"], ["theorem"]]}
                             for name in checker.CLAIMS] +
                            [{"name": "DovetailEthereum.Specification", "module": "DovetailEthereum.Ballot.Specification",
                              "descriptor": ["definition", ["forall", "execution", "correct transition"]]}],
            "foundations": [{"name": "True", "module": "Init.Prelude", "identity": ["str", "True"]}]}


def test_claim_binding_rejects_different_theorems_and_semantic_substitution():
    value = claim_structure()
    expected = checker.summarize_claims(value)
    assert checker.check_claims(value, expected)["claims"] == checker.CLAIMS
    substituted_type = copy.deepcopy(value)
    substituted_type["declarations"][0]["descriptor"][2] = ["const", "True"]
    substituted_semantics = copy.deepcopy(value)
    substituted_semantics["declarations"][-1]["descriptor"] = ["definition", "True"]
    missing = copy.deepcopy(value)
    missing["declarations"].pop()
    duplicate = copy.deepcopy(value)
    duplicate["declarations"].append(duplicate["declarations"][0])
    wrong_boundary = copy.deepcopy(value)
    wrong_boundary["declarations"][-1]["module"] = "Mathlib.Disguised"
    for changed in (substituted_type, substituted_semantics, missing, duplicate, wrong_boundary,
                    {**value, "claims": checker.CLAIMS[:-1]}, {**value, "foundations": []}):
        with pytest.raises(ValueError):
            checker.check_claims(changed, expected)
