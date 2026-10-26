import json
from pathlib import Path

import pytest

from pxc.core.digest import digest
from pxc.core.lean_api import candidate_module, module_path, relative_dir, spec_module
from pxc.library.catalog import load_catalog
from pxc.library.render import (
    RenderError,
    check_schema,
    instantiate,
    json_literal,
    lean_literal,
    lean_string,
    placeholders,
    placement,
    validate_params,
)
from pxc.library.server import trusted_package_sha256, verify_library_trust

NEG = "ng_0123456789ab"

PARAMS = {"label": 'say "hi"\\\n', "fields": ["age", "zip"]}


def test_lean_string_escapes():
    assert lean_string('a"b\\c') == '"a\\"b\\\\c"'
    assert lean_string("x\ny\tz\r") == '"x\\ny\\tz\\r"'
    assert lean_string("\x01\x7f") == '"\\x01\\x7f"'
    assert lean_string("héllo λ") == '"héllo λ"'
    assert lean_string("@@client@@ -/ /-") == '"@@client@@ -/ /-"'


def test_lean_literals():
    assert lean_literal(True) == "true" and lean_literal(False) == "false"
    assert lean_literal(7) == "7" and lean_literal(-3) == "(-3)"
    assert lean_literal(["a", 1, [True]]) == '["a", 1, [true]]'
    assert lean_literal({"b": 1, "a": "x"}) == lean_string('{"a":"x","b":1}')
    assert json_literal(["a", {"y": 1, "x": 2}]) == lean_string('["a",{"x":2,"y":1}]')
    with pytest.raises(RenderError):
        lean_literal(None)
    with pytest.raises(RenderError):
        lean_literal(float("nan"))


def test_placeholders_must_be_well_formed():
    assert placeholders("a @@client@@ b @@param.x@@") == ["client", "param.x"]
    for bad in ("@@client", "@@ client@@", "x @@@@ y"):
        with pytest.raises(RenderError):
            placeholders(bad)


def test_placement_validation():
    values = placement("alice", NEG, 2, "bob", 3)
    assert values["spec_module"] == spec_module("alice", NEG, 2)
    assert values["spec_path"] == module_path(spec_module("alice", NEG, 2))
    assert values["candidate_module"] == candidate_module("bob", NEG, 3)
    assert values["candidate_dir"] == relative_dir("bob", "Candidates")
    assert values["neg"] == "N0123456789ab"
    assert "provider" not in placement("alice", NEG)
    for args in [("Alice", NEG), ("alice", "ng_xyz"), ("alice", NEG, 0)]:
        with pytest.raises(ValueError):
            placement(*args)
    with pytest.raises(RenderError):
        placement("alice", NEG, 1, "bob", None)
    with pytest.raises(RenderError):
        placement("alice", NEG, 1, "bob", 0)


def test_validate_params_errors_and_defaults(schema):
    got = validate_params(schema, {"label": "x", "fields": ["age"]})
    assert got == {"label": "x", "fields": ["age"], "limit": 10, "strict": True, "meta": {}}
    cases = [
        ({"fields": ["age"]}, "label is required"),
        ({"label": 3, "fields": ["age"]}, "type string"),
        ({"label": "x", "fields": []}, "at least 1 items"),
        ({"label": "x", "fields": ["ssn"]}, "must be one of"),
        ({"label": "x", "fields": ["age", "age"]}, "unique"),
        ({"label": "x", "fields": ["age"], "limit": 0}, ">= 1"),
        ({"label": "x", "fields": ["age"], "limit": 101}, "<= 100"),
        ({"label": "x", "fields": ["age"], "limit": True}, "type integer"),
        ({"label": "x", "fields": ["age"], "meta": {"k": 1, "j": 2}}, "j is not allowed"),
        ({"label": "x" * 41, "fields": ["age"]}, "at most 40"),
        ({"label": "x", "fields": ["age"], "extra": 1}, "not a declared parameter"),
    ]
    for params, message in cases:
        with pytest.raises(RenderError, match=message):
            validate_params(schema, params)
    with pytest.raises(RenderError):
        validate_params(schema, ["not", "an", "object"])  # type: ignore[arg-type]


def test_check_schema_rejects_unsupported_or_bad_schemas(schema):
    check_schema(schema)
    for bad in ({"type": "object", "properties": {"x": {"type": "string", "format": "email"}}},
                {"type": "object", "required": ["missing"]},
                {"type": "object", "properties": {"x": {"type": "integer", "default": "1"}}},
                {"type": "tuple"},
                {"type": "object", "properties": {"x": {"type": "string", "pattern": "("}}}):
        with pytest.raises(RenderError):
            check_schema(bad)


def test_instantiate_renders_and_places(entry):
    result = instantiate(entry, PARAMS, "alice", NEG, 2, "bob", 3)
    spec = result.spec_source
    assert spec.module == spec_module("alice", NEG, 2)
    assert spec.declaration == spec.module + ".specification"
    assert list(spec.files) == [module_path(spec.module)]
    text = spec.files[module_path(spec.module)]
    assert 'def label : String := "say \\"hi\\"\\\\\\n"' in text
    assert 'def fields : List String := ["age", "zip"]' in text
    assert "def limit : Nat := 10" in text and "def strict : Bool := true" in text
    assert 'def meta : String := "{}"' in text
    assert 'def raw : String := "[\\"age\\",\\"zip\\"]"' in text
    assert "@@" not in text
    assert spec.library and spec.library.entry_id == "toy/projection"
    assert spec.library.params["limit"] == 10  # defaults are recorded, so digests are canonical
    assert result.spec_source_sha256 == digest(spec)

    package = result.package
    assert package is not None and result.package_sha256 == digest(package)
    cand = candidate_module("bob", NEG, 3)
    exec_path = "Dovetail/Exchange/Candidates/bob/N0123456789abR3Exec.lean"
    assert set(package.files) == {module_path(cand), exec_path}
    assert package.files[module_path(cand)].startswith(f"import {spec.module}\nnamespace {cand}\n")
    assert "for alice by bob, round 3 of N0123456789ab (spec v2)" in package.files[module_path(cand)]
    assert package.manifest["module"] == cand and package.manifest["bundle"] == cand + ".bundle"
    assert package.manifest["assumptions"] == ["label is " + json_literal(PARAMS["label"])]
    assert package.entrypoint == exec_path
    assert package.io and package.io.inputs == {"dataset": "provider", "queries": "client"}
    assert package.library == spec.library


def test_param_text_is_never_re_expanded(entry):
    result = instantiate(entry, {"label": "@@client@@", "fields": ["age"]}, "alice", NEG)
    assert 'def label : String := "@@client@@"' in next(iter(result.spec_source.files.values()))


def test_instantiate_is_deterministic(entry):
    a = instantiate(entry, PARAMS, "alice", NEG, 1, "bob", 1)
    b = instantiate(entry, dict(reversed(list(PARAMS.items()))), "alice", NEG, 1, "bob", 1)
    c = instantiate(entry, PARAMS | {"limit": 10, "strict": True, "meta": {}}, "alice", NEG, 1, "bob", 1)
    assert a == b == c
    assert a.spec_source_sha256 == b.spec_source_sha256 and a.package_sha256 == c.package_sha256
    assert json.dumps(a.model_dump(mode="json")) == json.dumps(b.model_dump(mode="json"))
    others = [instantiate(entry, PARAMS | {"limit": 11}, "alice", NEG, 1, "bob", 1),
              instantiate(entry, PARAMS, "alice", NEG, 1, "bob", 2),
              instantiate(entry, PARAMS, "alice", NEG, 1, "carol", 1),
              instantiate(entry, PARAMS, "alice", NEG, 1, "bob", 1, library_id="other-lib")]
    assert len({a.package_sha256, *(o.package_sha256 for o in others)}) == 5
    assert others[1].spec_source_sha256 == a.spec_source_sha256  # the spec ignores the round


def test_package_needs_provider_and_round(entry):
    result = instantiate(entry, PARAMS, "alice", NEG)
    assert result.package is None and result.package_sha256 is None
    with pytest.raises(RenderError):
        instantiate(entry, PARAMS, "alice", NEG, 1, "bob", None)


def test_trust_helpers_agree_with_instantiate(entry):
    result = instantiate(entry, PARAMS, "alice", NEG, 1, "bob", 2)
    sha = result.package_sha256
    assert sha is not None
    assert trusted_package_sha256(entry, PARAMS, "alice", NEG, 1, "bob", 2) == sha
    spec = result.spec_source

    def trust(spec, sha, round=2, library_id="pxc-library") -> bool:
        return verify_library_trust(entry, spec, sha, client="alice", neg_id=NEG, spec_version=1,
                                    provider="bob", round=round, library_id=library_id)

    assert trust(spec, sha)
    assert not trust(spec, "0" * 64)
    assert not trust(spec, sha, round=3)
    assert not trust(spec, sha, library_id="other-lib")
    assert not trust(spec.model_copy(update={"files": {k: v + "\n-- x" for k, v in spec.files.items()}}), sha)
    assert not trust(spec.model_copy(update={"library": None}), sha)


def test_certified_entry_package_is_the_manifest():
    catalog = load_catalog(Path(__file__).resolve().parents[2] / "library" / "catalog")
    entry = catalog["auction/sealed"]
    result = instantiate(entry, {}, "alice", NEG, 1, "bob", 1)
    assert entry.reference is not None and result.package is not None
    assert result.spec_source.declaration == entry.reference.manifest["bundle"]
    assert result.package.files == {} and result.package.manifest == entry.reference.manifest
    assert trusted_package_sha256(entry, None, "alice", NEG, 1, "bob", 1) == result.package_sha256
    with pytest.raises(RenderError):
        instantiate(entry, {"x": 1}, "alice", NEG)
