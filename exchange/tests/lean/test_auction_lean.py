"""Real Lean for the SATS auction family (docs/design/negotiation-loop.md). Run with
`env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/lean/test_auction_lean.py -m lean -s`."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from pxc.core.config import PROJECT_ROOT
from pxc.lean import LeanToolkit

from lean_render import instantiate_models

pytestmark = pytest.mark.lean

CLIENT, PROVIDER = "pxctest_client", "pxctest_provider"
ENTRY = json.loads((PROJECT_ROOT / "library" / "catalog" / "auction-sats.json").read_text())
FIXTURE = json.loads((PROJECT_ROOT / "eval" / "sats" / "fixtures" / "gsvm-004.json").read_text())
STANDARD = ["auction/truthful", "auction/individually-rational", "auction/efficient"]


@pytest.fixture(scope="module")
def kit(tmp_path_factory) -> LeanToolkit:
    return LeanToolkit(receipts_dir=tmp_path_factory.mktemp("receipts"))


@pytest.fixture(scope="module")
def seals(tmp_path_factory) -> Path:
    return tmp_path_factory.mktemp("seals")


def seal_and_check(kit: LeanToolkit, seals: Path, properties: list[str], neg_id: str):
    inst = instantiate_models(ENTRY, {"properties": properties}, CLIENT, neg_id, 1, PROVIDER, 1)
    spec, package = inst["spec_source"], inst["package"]
    kit.materialize(CLIENT, "Requests", spec.files)
    compiled = kit.compile(spec.module)
    assert compiled.ok, compiled.diagnostics
    assert kit.check_spec_format(spec.module, spec.declaration).ok
    seal = kit.seal_spec(spec.module, spec.declaration, seals / f"{neg_id}.json")
    kit.materialize(PROVIDER, "Candidates", package.files)
    receipt = kit.check_request(package, inst["package_sha256"], seal, inst["spec_source_sha256"])
    return inst, seal, receipt


def test_reference_vcg_verified_and_runs(kit, seals):
    inst, _, receipt = seal_and_check(kit, seals, STANDARD, "ng_00000000c001")
    assert receipt.ok and receipt.request_satisfied, receipt.error
    assert receipt.report["specification_status"] == "matched"
    assert receipt.report["executor_format"] == "satisfied"
    assert receipt.report["requirements"] == ["auction/fixed-model", "auction/truthful",
                                              "auction/individually-rational", "auction/efficient"]
    stdin = json.dumps({"others": FIXTURE["bids"][1:], "bid": FIXTURE["bids"][0]})
    run = kit.run_entrypoint(inst["package"].entrypoint, stdin)
    assert run.ok, run.stderr
    assert json.loads(run.stdout) == {"bundle": [2], "payment": "27"}


def test_reference_meets_exact_vcg(kit, seals):
    _, _, receipt = seal_and_check(kit, seals, STANDARD + ["auction/exact-vcg"], "ng_00000000c002")
    assert receipt.ok and receipt.request_satisfied, receipt.error


def test_adequacy_j2(kit, seals):
    """J2: the standard spec implies the owner's condition; a truthful-only spec does not."""
    for props, neg_id, expected in ((STANDARD, "ng_00000000c003", True),
                                    (["auction/truthful"], "ng_00000000c004", False)):
        inst = instantiate_models(ENTRY, {"properties": props}, CLIENT, neg_id, 1, PROVIDER, 1)
        spec = inst["spec_source"]
        kit.materialize(CLIENT, "Requests", spec.files)
        assert kit.compile(spec.module).ok
        done = kit.check_adequacy(spec.module, spec.declaration, STANDARD)
        assert done.ok is expected, done.diagnostics


@pytest.mark.parametrize("size", [{"bidders": 2, "items": 1, "bound": 3},
                                 {"bidders": 3, "items": 3, "bound": 10}])
def test_combinatorial_adequacy_rejects_weakened_requests(kit, size):
    """Owner properties must follow from the sealed spec, even when the candidate happens to be VCG."""
    entry = json.loads((PROJECT_ROOT / "library/catalog/auction-combinatorial.json").read_text())
    required = ["combinatorial/" + name for name in
                ("truthful", "individually-rational", "efficient", "exact-vcg")]
    for index, properties in enumerate((required, required[:1])):
        neg_id = f"ng_00000000d{size['bidders']:02d}{index}"
        inst = instantiate_models(entry, {**size, "properties": properties}, CLIENT, neg_id, 1, PROVIDER, 1)
        spec = inst["spec_source"]
        kit.materialize(CLIENT, "Requests", spec.files)
        compiled = kit.compile(spec.module)
        assert compiled.ok, compiled.diagnostics
        done = kit.check_adequacy(spec.module, spec.declaration, required)
        assert done.ok is (index == 0), done.diagnostics
