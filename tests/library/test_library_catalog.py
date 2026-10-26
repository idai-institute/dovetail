import json
import re
from pathlib import Path

import pytest

from pxc.core.lean_api import candidate_module, module_path, spec_module
from pxc.library.catalog import CatalogError, load_catalog
from pxc.library.properties import BY_LEAN, PROPERTIES, properties
from pxc.library.render import instantiate

ROOT = Path(__file__).resolve().parents[2]
CATALOG = ROOT / "library" / "catalog"
DOVETAIL = ROOT / "dovetail"
NEG = "ng_00000000abcd"
OURS = {"survey/randomized-response", "auction/sealed", "broadcast/reliable",
        "consensus/quorum-commit", "aggregate/private-selection", "bitcoin/consensus",
        "infra/shared-cost"}
needs_dovetail = pytest.mark.skipif(not (DOVETAIL / "protocols").is_dir(), reason="no dovetail submodule")


@pytest.fixture(scope="module")
def catalog():
    return load_catalog(CATALOG)


def sample_value(schema: dict):
    """A small value satisfying the supported schema subset (enough for real catalog entries)."""
    if "default" in schema:
        return schema["default"]
    if "enum" in schema:
        return schema["enum"][0]
    kind = schema.get("type")
    kind = kind[0] if isinstance(kind, list) else kind
    if kind == "string":
        return "f" * max(1, schema.get("minLength", 1))
    if kind in ("integer", "number"):
        return schema.get("minimum", 1)
    if kind == "boolean":
        return True
    if kind == "array":
        items = schema.get("items", {"type": "string"})
        count = max(1, schema.get("minItems", 1))
        values = [sample_value(items) for _ in range(count)]
        return [f"{v}{i}" for i, v in enumerate(values)] if schema.get("uniqueItems") and \
            all(isinstance(v, str) for v in values) else values
    if kind == "object":
        return {key: sample_value(sub) for key, sub in schema.get("properties", {}).items()
                if key in schema.get("required", [])}
    return None


def sample_params(entry) -> dict:
    schema = entry.params_schema
    if schema.get("examples"):
        return schema["examples"][0]
    return sample_value(schema | {"type": "object"})


def test_real_catalog_loads(catalog):
    assert OURS <= set(catalog)
    for entry_id, entry in catalog.items():
        assert (CATALOG / f"{entry.file_stem}.json").is_file()
        assert entry.cost.strip() and entry.english.strip()
        if entry_id in OURS:
            assert entry.validated is False and entry.cost in {"seconds", "minutes", "hours"}
            assert entry.properties and all(p in BY_LEAN for p in entry.properties), entry_id


def test_every_entry_instantiates(catalog):
    """Covers data-access-*.json from the lean area too, whenever params can be sampled."""
    for entry in catalog.values():
        params = sample_params(entry)
        result = instantiate(entry, params, "alice", NEG, 1, "bob", 1)
        assert result.spec_source.module == spec_module("alice", NEG, 1)
        assert module_path(result.spec_source.module) in result.spec_source.files
        if entry.reference is not None:
            assert result.package is not None
            if entry.kind == "request":
                assert result.package.manifest["module"] == candidate_module("bob", NEG, 1)
        package_files = result.package.files if result.package else {}
        texts = [*result.spec_source.files.values(), *package_files.values()]
        for text in texts:
            assert not re.search(r"@@[A-Za-z0-9_.]+@@", text) or "@@" in json.dumps(params)


def test_data_access_entries_if_present(catalog):
    for entry in (e for e in catalog.values() if e.family == "data-access"):
        assert entry.kind == "request" and entry.spec.declaration
        assert entry.reference is not None, f"{entry.entry_id} should ship a reference package"


def dovetail_manifests() -> list[tuple[Path, dict]]:
    return [(path, json.loads(path.read_text())) for path in sorted((DOVETAIL / "protocols").rglob("*.json"))]


@needs_dovetail
def test_certified_manifests_match_dovetail(catalog):
    manifests = dovetail_manifests()
    certified = [e for e in catalog.values() if e.kind == "certified"]
    assert len(certified) >= 6
    for entry in certified:
        same = [(p, m) for p, m in manifests if m.get("module") == entry.reference.manifest["module"]]
        assert len(same) == 1, entry.entry_id
        path, manifest = same[0]
        assert entry.reference.manifest == manifest, f"{entry.entry_id} differs from {path}"
        assert entry.reference.files == {}
        assert (DOVETAIL / module_path(manifest["module"])).is_file()
        wrapper = next(iter(entry.spec.files.values()))
        assert wrapper.startswith(f"import {manifest['module']}\n")
        assert manifest["bundle"] in wrapper and str(path.relative_to(DOVETAIL)) in wrapper


@needs_dovetail
def test_survey_entry_reuses_binary_survey(catalog):
    entry = catalog["survey/randomized-response"]
    source = (DOVETAIL / "Dovetail/Requests/BinarySurvey.lean").read_text()
    assert "namespace Dovetail.Requests.BinarySurvey" in source
    for decl in ("def request : FixedInterfaceRequest 1", "def specification : Specification 1",
                 "def bundle : Bundle 1", "theorem certificate : Certificate bundle"):
        assert decl in source
    assert "def honest" in (DOVETAIL / "Dovetail/Examples/UseCases/RandomizedResponse.lean").read_text()
    result = instantiate(entry, {}, "alice", NEG, 3, "bob", 2)
    spec_text = result.spec_source.files[module_path(spec_module("alice", NEG, 3))]
    assert spec_text.startswith("import Dovetail.Requests.BinarySurvey\n")
    assert ("def specification : Dovetail.Verification.Specification 1 :=\n"
            "  Dovetail.Requests.BinarySurvey.specification") in spec_text
    assert result.spec_source.declaration == spec_module("alice", NEG, 3) + ".specification"
    cand = candidate_module("bob", NEG, 2)
    assert result.package is not None
    text = result.package.files[module_path(cand)]
    assert text.startswith(f"import {spec_module('alice', NEG, 3)}\n")  # check-request requires it
    assert f"namespace {cand}" in text and "theorem certificate" in text
    assert result.package.manifest["certificate"] == cand + ".certificate"
    assert result.package.manifest["assumptions"]


def write_entry(directory: Path, data: dict, name: str | None = None) -> None:
    stem = name or data["entry_id"].replace("/", "-")
    (directory / f"{stem}.json").write_text(json.dumps(data))


BAD_ENTRIES = {
    "unknown placeholder": (lambda d: d["spec"]["files"].update({"@@spec_path@@": "@@nope@@"})),
    "provider in spec": (lambda d: d["spec"]["files"].update({"@@spec_path@@": "-- @@provider@@"})),
    "param in path": (lambda d: d["reference"]["files"].update({"@@candidate_dir@@/@@param.x@@.lean": "x"})),
    "undeclared param": (lambda d: d["spec"]["files"].update({"@@spec_path@@": "@@param.nope@@"})),
    "optional param without default": (lambda d: d["params_schema"]["properties"].update(
        {"opt": {"type": "string"}}) or d["spec"]["files"].update({"@@spec_path@@": "@@param.opt@@"})),
    "request without declaration": (lambda d: d["spec"].pop("declaration")),
    "params schema not object": (lambda d: d.update(params_schema={"type": "array"})),
    "unsupported schema keyword": (lambda d: d["params_schema"].update({"oneOf": []})),
    "bad kind": (lambda d: d.update(kind="offer")),
    "extra field": (lambda d: d.update(notes="x")),
    "family mismatch": (lambda d: d.update(family="other")),
    "bad entry id": (lambda d: d.update(entry_id="Toy Projection")),
    "spec outside requests": (lambda d: d["spec"]["files"].update({"Dovetail/Core.lean": "x"})),
    "spec module elsewhere": (lambda d: d["spec"].update(module="Dovetail.X")),
    "declaration elsewhere": (lambda d: d["spec"].update(declaration="Dovetail.X.specification")),
    "reference outside candidates": (lambda d: d["reference"]["files"].update(
        {"Dovetail/Exchange/Candidates/mallory/X.lean": "x"})),
    "non-lean reference file": (lambda d: d["reference"]["files"].update({"@@candidate_dir@@/x.py": "x"})),
    "missing spec import": (lambda d: d["reference"]["files"].update(
        {"@@candidate_path@@": "namespace @@candidate_module@@\nend @@candidate_module@@\n"})),
    "manifest without bundle": (lambda d: d["reference"]["manifest"].pop("bundle")),
    "request reference module elsewhere": (lambda d: d["reference"]["manifest"].update(module="Dovetail.X")),
    "entrypoint not shipped": (lambda d: d["reference"].update(entrypoint="@@candidate_dir@@/Other.lean")),
    "bad io role": (lambda d: d["reference"]["io"]["inputs"].update({"x": "executor"})),
    "stray @@": (lambda d: d["spec"]["files"].update({"@@spec_path@@": "a @@ b"})),
    "certified without reference": (lambda d: d.update(kind="certified", reference=None)),
}


@pytest.mark.parametrize("case", sorted(BAD_ENTRIES))
def test_loader_rejects_bad_entries(tmp_path: Path, toy_entry, case: str):
    data = toy_entry()
    BAD_ENTRIES[case](data)
    write_entry(tmp_path, data, "toy-projection")
    with pytest.raises(CatalogError):
        load_catalog(tmp_path)


def test_loader_checks_file_names_and_duplicates(tmp_path: Path, toy_entry):
    write_entry(tmp_path, toy_entry())
    assert list(load_catalog(tmp_path)) == ["toy/projection"]
    write_entry(tmp_path, toy_entry(), "toy-projection-copy")
    with pytest.raises(CatalogError, match="named toy-projection.json"):
        load_catalog(tmp_path)
    (tmp_path / "toy-projection-copy.json").unlink()
    (tmp_path / "toy-broken.json").write_text("{not json")
    with pytest.raises(CatalogError, match="toy-broken.json"):
        load_catalog(tmp_path)
    with pytest.raises(CatalogError):
        load_catalog(tmp_path / "missing")


def test_certified_entry_may_omit_declaration(tmp_path: Path, toy_entry):
    data = toy_entry(kind="certified")
    data["spec"].pop("declaration")
    data["spec"]["files"] = {"@@spec_path@@": "import Dovetail.Examples.X\n"}
    data["reference"] = {"files": {}, "manifest": {
        "schema": "dovetail-verification-v1", "module": "Dovetail.Examples.X",
        "bundle": "Dovetail.Examples.X.bundle", "certificate": "Dovetail.Examples.X.certificate"}}
    write_entry(tmp_path, data)
    entry = load_catalog(tmp_path)["toy/projection"]
    result = instantiate(entry, {"label": "x", "fields": ["age"]}, "alice", NEG, 1, "bob", 1)
    assert result.spec_source.declaration == "Dovetail.Examples.X.bundle"


def test_property_vocabulary():
    assert 40 <= len(PROPERTIES) <= 60
    assert len(BY_LEAN) == len(PROPERTIES) == len({p.name for p in PROPERTIES})
    for lean in ("Dovetail.Verification.Model.Safety", "Dovetail.Verification.Model.ConfidentialUntil",
                 "Dovetail.Verification.FixedInterfaceRequest", "Dovetail.Properties.Linearizable",
                 "Dovetail.Privacy.ReleasePolicy.Confidential", "Dovetail.StrategicGame.StrongNash",
                 "Dovetail.BayesianGame.ExPostIC", "Dovetail.StutteringSimulation"):
        assert lean in BY_LEAN
    privacy = properties("privacy")
    assert privacy and all("privacy" in p.families for p in privacy)
    assert properties("PRIVACY") == privacy and properties("") == list(PROPERTIES)
    assert properties("no-such-family") == []


@needs_dovetail
def test_property_names_exist_in_dovetail():
    for p in PROPERTIES:
        path = DOVETAIL / module_path(p.module)
        assert path.is_file(), p.lean
        last = p.lean.rsplit(".", 1)[1]
        pattern = rf"^\s*(noncomputable )?(def|structure|abbrev|class|inductive) {re.escape(last)}\b"
        assert re.search(pattern, path.read_text(), re.M), p.lean
