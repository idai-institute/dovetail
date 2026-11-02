"""Real Lean through the limiter (serial, minutes). Run with
`env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/lean -m lean -s` after `pxc setup-dovetail`.

Party areas used: Requests/pxctest_client, Candidates/pxctest_provider (fixed negotiation ids,
so reruns rewrite the same modules). Seals go to a fresh temporary directory each run."""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

from pxc.core.config import PROJECT_ROOT
from pxc.core.digest import digest
from pxc.core.lean_api import candidate_module, module_path
from pxc.core.models import Package
from pxc.lean import LeanToolkit

from lean_render import instantiate_models

pytestmark = pytest.mark.lean

CLIENT, PROVIDER = "pxctest_client", "pxctest_provider"
CATALOG = PROJECT_ROOT / "library" / "catalog"
FIXTURES = PROJECT_ROOT / "lean" / "Dovetail" / "Exchange" / "Fixtures"
DATASET = [
    {"name": "Ann", "age": "31", "country": "CH", "ssn": "756-1"},
    {"name": "Bob", "age": 40, "country": "DE", "ssn": "756-2"},
    {"name": "Cem", "age": "27", "country": "CH", "ssn": "756-3"},
]
TIMINGS: dict[str, float] = {}


@pytest.fixture(scope="module")
def kit(tmp_path_factory) -> LeanToolkit:
    return LeanToolkit(receipts_dir=tmp_path_factory.mktemp("receipts"))


@pytest.fixture(scope="module")
def seals(tmp_path_factory) -> Path:
    return tmp_path_factory.mktemp("seals")


def timed(name: str, seconds: float) -> None:
    TIMINGS[name] = seconds
    print(f"\n[timing] {name}: {seconds:.1f}s")


def instance(name: str, params: dict, neg_id: str) -> dict:
    entry = json.loads((CATALOG / f"data-access-{name}.json").read_text())
    return instantiate_models(entry, params, CLIENT, neg_id, 1, PROVIDER, 1)


def seal_and_check(kit: LeanToolkit, seals: Path, inst: dict, label: str):
    spec, package = inst["spec_source"], inst["package"]
    kit.materialize(CLIENT, "Requests", spec.files)
    compiled = kit.compile(spec.module)
    assert compiled.ok, compiled.diagnostics
    timed(f"{label}: compile spec", compiled.duration_s)
    seal = kit.seal_spec(spec.module, spec.declaration, seals / f"{label}.json")
    timed(f"{label}: seal", json.loads(sorted((kit.receipts_dir / "seals").glob("*.json"))[-1].read_text())["duration_s"])
    kit.materialize(PROVIDER, "Candidates", package.files)
    compiled = kit.compile(package.manifest["module"])
    assert compiled.ok, compiled.diagnostics
    timed(f"{label}: compile candidate", compiled.duration_s)
    receipt = kit.check_request(package, inst["package_sha256"], seal, inst["spec_source_sha256"])
    timed(f"{label}: check-request", (receipt.finished_at - receipt.started_at).total_seconds())
    return seal, receipt


def run_exec(kit: LeanToolkit, package: Package, queries: list) -> dict:
    result = kit.run_entrypoint(package.entrypoint, json.dumps({"dataset": DATASET, "queries": queries}))
    assert result.ok, result.stderr
    timed("entrypoint run", result.duration_s)
    return json.loads(result.stdout)


def as_candidate(fixture: str, neg_id: str) -> Package:
    """Re-home a negative fixture as a provider candidate (its own module name)."""
    module = candidate_module(PROVIDER, neg_id, 1)
    old = f"Dovetail.Exchange.Fixtures.{fixture}"
    text = (FIXTURES / f"{fixture}.lean").read_text()
    text = re.sub(rf"^(namespace|end) {re.escape(old)}$", rf"\1 {module}", text, flags=re.MULTILINE)
    return Package(files={module_path(module): text},
                   manifest={"schema": "dovetail-verification-v1", "module": module,
                             "bundle": module + ".bundle", "certificate": module + ".certificate",
                             "assumptions": [f"negative fixture {fixture}"]})


# --- BinarySurvey smoke (mirrors dovetail/tests/test_audit_extension_request.py) -------------

def survey_candidate(neg_id: str, bundle: str, certificate: str, imports: list[str]) -> Package:
    module = candidate_module(PROVIDER, neg_id, 1)
    text = "".join(f"import {m}\n" for m in imports) + f"""
noncomputable section
namespace {module}
def bundle := {bundle}
theorem certificate : Dovetail.Verification.Certificate bundle := {certificate}
end {module}
"""
    return Package(files={module_path(module): text},
                   manifest={"schema": "dovetail-verification-v1", "module": module,
                             "bundle": module + ".bundle", "certificate": module + ".certificate",
                             "assumptions": ["BinarySurvey smoke test"]})


def test_binary_survey_seal_and_check_request(kit, seals):
    seal = kit.seal_spec("Dovetail.Requests.BinarySurvey", "Dovetail.Requests.BinarySurvey.specification",
                         seals / "binary-survey.json")
    assert "Dovetail.Requests.BinarySurvey" in seal.local_modules
    good = survey_candidate("ng_00000000b501", "Dovetail.Requests.BinarySurvey.bundle",
                            "Dovetail.Requests.BinarySurvey.certificate", ["Dovetail.Requests.BinarySurvey"])
    receipt = kit.check_request(good, digest(good), seal, "survey-source")
    assert receipt.ok and receipt.request_satisfied, receipt.error
    assert receipt.report["status"] == "verified"
    assert receipt.report["specification_status"] == "matched"
    assert receipt.report["requirement_count"] == 1
    # A digest the requester did not supply is refused.
    wrong = kit.check_request(good, digest(good), seal.model_copy(update={"sha256": "0" * 64}), "x")
    assert not wrong.ok
    # A valid self-declared certificate (randomized response) does not satisfy this request.
    substituted = survey_candidate(
        "ng_00000000b502", "Dovetail.Examples.UseCases.RandomizedResponse.bundle",
        "Dovetail.Examples.UseCases.RandomizedResponse.certificate",
        ["Dovetail.Requests.BinarySurvey", "Dovetail.Examples.UseCases.RandomizedResponse"])
    rejected = kit.check_request(substituted, digest(substituted), seal, "survey-source")
    assert not rejected.ok and not rejected.request_satisfied


# --- data access ----------------------------------------------------------------------------

def test_projection_reference_verified_and_runs(kit, seals):
    inst = instance("projection", {"allowed_fields": ["name", "age"]}, "ng_00000000a001")
    seal, receipt = seal_and_check(kit, seals, inst, "projection")
    assert receipt.ok and receipt.request_satisfied, receipt.error
    assert receipt.report["status"] == "verified" and receipt.report["specification_status"] == "matched"
    assert receipt.report["requirements"] == ["data-access/fixed-model", "data-access/only-learns-visible",
                                              "data-access/delivers-visible"]
    assert receipt.package_sha256 == inst["package_sha256"] and receipt.spec_seal_sha256 == seal.sha256
    out = run_exec(kit, inst["package"], [["name", "ssn"], ["age", "name", "country"], []])
    assert out == {"answers": [
        [{"name": "Ann"}, {"name": "Bob"}, {"name": "Cem"}],
        [{"age": "31", "name": "Ann"}, {"age": "40", "name": "Bob"}, {"age": "27", "name": "Cem"}],
        [{}, {}, {}],
    ]}
    assert "756" not in json.dumps(out) and "country" not in json.dumps(out)


def test_row_filter_reference_verified_and_runs(kit, seals):
    params = {"allowed_fields": ["name"], "filter_field": "country", "filter_op": "eq", "filter_value": "CH"}
    inst = instance("row-filter", params, "ng_00000000a002")
    _, receipt = seal_and_check(kit, seals, inst, "row-filter")
    assert receipt.ok and receipt.request_satisfied, receipt.error
    out = run_exec(kit, inst["package"], [["name", "age"]])
    assert out == {"answers": [[{"name": "Ann"}, {"name": "Cem"}]]}


@pytest.fixture(scope="module")
def fixture_seal(kit, seals):
    compiled = kit.compile("Dovetail.Exchange.Fixtures.Spec")
    assert compiled.ok, compiled.diagnostics
    return kit.seal_spec("Dovetail.Exchange.Fixtures.Spec", "Dovetail.Exchange.Fixtures.Spec.specification",
                         seals / "fixture-spec.json")


def test_leaky_candidate_rejected(kit, fixture_seal):
    package = as_candidate("Leaky", "ng_00000000b001")
    kit.materialize(PROVIDER, "Candidates", package.files)
    compiled = kit.compile(package.manifest["module"])
    assert not compiled.ok and "declaration uses 'sorry'" in compiled.diagnostics
    assert "build failed" not in compiled.diagnostics  # it builds; only the sorry is wrong
    receipt = kit.check_request(package, digest(package), fixture_seal, "fixture")
    assert not receipt.ok and not receipt.request_satisfied
    assert "sorryAx" in receipt.error


def test_model_swap_candidate_rejected(kit, fixture_seal):
    package = as_candidate("ModelSwap", "ng_00000000b002")
    kit.materialize(PROVIDER, "Candidates", package.files)
    assert kit.compile(package.manifest["module"]).ok  # a genuine proof, of the wrong request
    receipt = kit.check_request(package, digest(package), fixture_seal, "fixture")
    assert not receipt.ok and not receipt.request_satisfied
    assert "do not match the trusted specification" in receipt.error


def test_compile_reports_errors(kit):
    module = candidate_module(PROVIDER, "ng_00000000b003", 1)
    kit.materialize(PROVIDER, "Candidates", {module_path(module): "theorem broken : 1 = 2 := rfl\n"})
    result = kit.compile(module)
    assert not result.ok and "error" in result.diagnostics
    assert "KernelArena" not in result.diagnostics  # upstream noise is filtered


def test_capability_normalize_matches_python(kit):
    """The executor's normalization (Python) is Lean `Schema.normalize` on the same rows, and the
    capability theorems use only the standard axioms."""
    from pxc.core.capabilities import normalize, value_text
    from pxc.core.models import FieldDecl

    schema = [FieldDecl(name="dept"), FieldDecl(name="salary", format="digits"), FieldDecl(name="level", format=["L1", "L2"])]
    rows = [{"name": "ann", "dept": "eng", "salary": "100", "level": "L3"}, {"dept": "eng", "salary": "withheld", "level": "L1"},
            {"salary": "", "dept": ""}, {"salary": "12.5"}, {"salary": "007"}]

    def lean_str(s: str) -> str:
        return json.dumps(s)

    def lean_row(row: dict) -> str:  # Lean's glue reads JSON objects in sorted key order
        return "[" + ", ".join(f"({lean_str(k)}, {lean_str(value_text(v))})" for k, v in sorted(row.items())) + "]"

    fmt = {"text": ".text", "digits": ".digits"}
    lean_schema = "[" + ", ".join(
        f"⟨{lean_str(f.name)}, {fmt[f.format] if isinstance(f.format, str) else '.oneOf ' + json.dumps(f.format)}, "
        "⟨.only [\"bob\"], []⟩⟩" for f in schema) + "]"
    expected = [{k: value_text(v) for k, v in sorted(r.items())} for r in normalize(schema, rows)]
    text = ("import Dovetail.Exchange.DataAccess.Capability\nopen Dovetail.Exchange.DataAccess\n"
            f"def s : Schema := {lean_schema}\n"
            f"def rows : Dataset := [{', '.join(lean_row(r) for r in rows)}]\n"
            f"def expected : Dataset := [{', '.join(lean_row(r) for r in expected)}]\n"
            "#guard s.normalize rows == expected\n"
            "#print axioms onlyLearns_seq\n#print axioms onlyLearns_schema\n#print axioms declassifies_of_onlyLearns\n")
    result = kit.run_lean_text(text, build=["Dovetail.Exchange.DataAccess.Capability"], label="capability")
    assert result.ok, result.diagnostics
    axioms = set(re.findall(r"\b(propext|Classical\.choice|Quot\.sound|sorryAx)\b", result.diagnostics))
    assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, result.diagnostics
