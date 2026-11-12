"""Real Lean: the release-ceiling vocabulary, the GroupMean ceiling, and `check_release_ceiling` on real
packages (serial, through the limiter). Party areas: Requests/pxctest_client, Candidates/pxctest_provider."""
from __future__ import annotations

import hashlib

import pytest

from pxc.core.config import PROJECT_ROOT
from pxc.core.digest import digest
from pxc.core.exec_format import DATA_ACCESS_IO, canonical_entrypoint, entrypoint_path
from pxc.core.lean_api import candidate_module, module_path, spec_module
from pxc.core.models import Package, PackageIO, ReleaseCeiling
from pxc.core.release_ceiling import parse_axioms, side_module
from pxc.lean import LeanToolkit

pytestmark = pytest.mark.lean

CLIENT, PROVIDER = "pxctest_client", "pxctest_provider"
GROUP_MEAN = "Dovetail.Exchange.DataAccess.Policies.GroupMean"
CEILING_DECL = f'{GROUP_MEAN}.groupMeans 5 "dept" "salary"'
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


@pytest.fixture(scope="module")
def kit(tmp_path_factory) -> LeanToolkit:
    return LeanToolkit(receipts_dir=tmp_path_factory.mktemp("receipts"))


def module_path_to_module(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


def ceiling(**kw) -> ReleaseCeiling:
    source = PROJECT_ROOT / "lean" / module_path(GROUP_MEAN)
    return ReleaseCeiling(**({"module": GROUP_MEAN, "declaration": CEILING_DECL, "english": "group means, k = 5",
                              "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()} | kw))


def spec(neg_id: str, entitlement: str, imports: str) -> tuple[str, dict[str, str]]:
    module = spec_module(CLIENT, neg_id, 1)
    text = (f"import {imports}\n\nnoncomputable section\nnamespace {module}\nopen Dovetail.Exchange.DataAccess\n\n"
            f"def entitlement := {entitlement}\n\n"
            "def specification : Dovetail.Verification.Specification 1 := entitles entitlement\n\n"
            f"end {module}\n")
    return module, {module_path(module): text}


def candidate(neg_id: str, spec_mod: str, body: str, imports: str = "Dovetail.Exchange.DataAccess.Policy",
              extra_files: dict[str, str] | None = None) -> Package:
    module = candidate_module(PROVIDER, neg_id, 1)
    text = (f"import {spec_mod}\nimport {imports}\n\nnoncomputable section\nnamespace {module}\n"
            "open Dovetail.Exchange.DataAccess Dovetail.Verification\n\n"
            f"{body}\n\n"
            f"def bundle : Bundle 1 := Specification.bundle {spec_mod}.specification (model code)\n\n"
            f"end {module}\n")
    entry = entrypoint_path(module)
    return Package(files={module_path(module): text, entry: canonical_entrypoint(module, f"{spec_mod}.specification"),
                          **(extra_files or {})},
                   manifest={"schema": "dovetail-verification-v1", "module": module, "bundle": f"{module}.bundle",
                             "certificate": f"{module}.certificate", "assumptions": ["test"]},
                   entrypoint=entry, io=PackageIO.model_validate(DATA_ACCESS_IO))


ANSWER = """def answer (e : Reply) : Query → Reply
  | ["stats"] => e
  | _ => []

def code : Code := fun data q => answer (Policies.GroupMean.groupMeans 5 "dept" "salary" data) q

theorem only_learns : OnlyLearns (Policies.GroupMean.groupMeans 5 "dept" "salary") (service code) :=
  onlyLearns_of_factor _ code answer (fun _ _ => rfl)
"""


def check(kit: LeanToolkit, spec_files: dict[str, str], package: Package, ceil: ReleaseCeiling | None = None):
    kit.materialize(CLIENT, "Requests", spec_files)
    kit.materialize(PROVIDER, "Candidates", package.files)
    spec_decl = module_path_to_module(next(iter(spec_files))) + ".specification"
    receipt = kit.check_release_ceiling(package, digest(package), ceil or ceiling(), spec_decl)
    print(f"\n[ceiling] {package.manifest['module']}: ok={receipt.ok} error={(receipt.error or '')[:300]}")
    return receipt


def test_policy_and_group_mean_use_standard_axioms(kit):
    text = (f"import {GROUP_MEAN}\nopen Dovetail.Exchange.DataAccess Dovetail.Exchange.DataAccess.Policies.GroupMean\n"
            "#guard groupMeans 5 \"dept\" \"salary\" benchmarkData == benchmarkAnswer\n"
            + "".join(f"#print axioms {name}\n" for name in (
                "onlyLearns_of_within", "not_within_of_witness", "within_of_delivers", "RespectsCeiling.seq",
                "RespectsCeiling.normalized", "respectsCeiling_of_factor", "groupMeans_benchmark",
                "allRows_not_within", "smallerGroups_not_within")))
    result = kit.run_lean_text(text, build=[GROUP_MEAN], label="ceiling-axioms")
    assert result.ok, result.diagnostics
    axioms = parse_axioms(result.diagnostics)
    assert len(axioms) == 9, result.diagnostics
    assert all(set(found) <= STANDARD for found in axioms.values()), axioms


def test_ceiling_check_accepts_a_proof_and_rejects_leaks_sorry_and_axioms(kit):
    spec_mod, spec_files = spec("ng_00000000ce01", f'Policies.GroupMean.groupMeans 5 "dept" "salary"', GROUP_MEAN)
    good = candidate("ng_00000000ce01", spec_mod, ANSWER + """
theorem respectsCeiling : RespectsCeiling (Policies.GroupMean.groupMeans 5 "dept" "salary") code :=
  respectsCeiling_of_onlyLearns only_learns (within_refl _)
""")
    receipt = check(kit, spec_files, good)
    assert receipt.ok and receipt.kind == "release-ceiling", receipt.error
    assert set(receipt.report["axioms"]) <= STANDARD

    # the ceiling text must be the pinned one
    assert "not the text the owner pinned" in (check(kit, spec_files, good, ceiling(source_sha256="0" * 64)).error or "")

    # a leaky package that proves its own (leaky) entitlement but has no ceiling proof
    leaky_spec, leaky_files = spec("ng_00000000ce02", 'visible { allowed := ["name", "salary"] }',
                                   "Dovetail.Exchange.DataAccess.Format")
    leaky = candidate("ng_00000000ce02", leaky_spec, """
def code : Code := Dovetail.Exchange.Reference.Projection.answer { allowed := ["name", "salary"] }
""", imports="Dovetail.Exchange.Reference.Projection")
    assert not check(kit, leaky_files, leaky).ok

    # ... nor can it prove one: Within fails for the leak, so the proof would need sorry or an axiom
    cheats = {
        "sorry": 'theorem respectsCeiling : RespectsCeiling (Policies.GroupMean.groupMeans 5 "dept" "salary") code := '
                 "sorry",
        "axiom": "axiom cheat : ∀ {C : Type} (g : Dataset → C) (c : Code), RespectsCeiling g c\n"
                 'theorem respectsCeiling : RespectsCeiling (Policies.GroupMean.groupMeans 5 "dept" "salary") code := '
                 "cheat _ _",
    }
    for i, (label, proof) in enumerate(cheats.items(), start=3):
        neg = f"ng_00000000ce0{i}"
        pkg = candidate(neg, leaky_spec, "def code : Code := Dovetail.Exchange.Reference.Projection.answer "
                        '{ allowed := ["name", "salary"] }\n' + proof,
                        imports=f"Dovetail.Exchange.Reference.Projection\nimport {GROUP_MEAN}")
        receipt = check(kit, leaky_files, pkg)
        assert not receipt.ok, label
        if label == "axiom":
            assert "non-standard axioms" in (receipt.error or ""), receipt.error


def test_ceiling_proof_in_the_side_module(kit):
    """A library reference's files are fixed, so its ceiling proof lives in `<candidate>Ceiling`."""
    neg = "ng_00000000ce06"
    spec_mod, spec_files = spec(neg, 'Policies.GroupMean.groupMeans 5 "dept" "salary"', GROUP_MEAN)
    package = candidate(neg, spec_mod, ANSWER)
    module = package.manifest["module"]
    side = side_module(module)
    kit.materialize(PROVIDER, "Candidates", {module_path(side): (
        f"import {module}\nnamespace {module}\nopen Dovetail.Exchange.DataAccess\n"
        'theorem respectsCeiling : RespectsCeiling (Policies.GroupMean.groupMeans 5 "dept" "salary") code :=\n'
        "  only_learns\n"
        f"end {module}\n")})
    try:
        receipt = check(kit, spec_files, package)
        assert receipt.ok, receipt.error
        assert receipt.report["side_module"] == side
    finally:
        (kit.workspace / module_path(side)).unlink(missing_ok=True)
