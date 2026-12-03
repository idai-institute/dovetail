import json

import pytest
from pathlib import Path

from pxc.core.exec_format import (DATA_ACCESS_IO, canonical_entrypoint, entrypoint_path, format_check_module,
                                  is_executable, normalize_lean, spec_check_module, structural_problems)
from pxc.core.models import Package, PackageIO

ROOT = Path(__file__).resolve().parents[2]
CAND = "Dovetail.Exchange.Candidates.bob.N00000000c0deR1"
SPEC = "Dovetail.Exchange.Requests.alice.N00000000c0deV1.specification"


def package(entry_text: str | None = None, io: dict | None = DATA_ACCESS_IO, entry: str | None = None) -> Package:
    entry = entry or entrypoint_path(CAND)
    return Package(files={CAND.replace(".", "/") + ".lean": "-- candidate\n",
                          entry: entry_text if entry_text is not None else canonical_entrypoint(CAND, SPEC)},
                   manifest={"module": CAND, "bundle": f"{CAND}.bundle", "certificate": f"{CAND}.certificate"},
                   entrypoint=entry, io=PackageIO.model_validate(io) if io else None)


def test_canonical_package_has_no_problems():
    assert structural_problems(package(), SPEC) == []


def test_comments_and_whitespace_do_not_matter_but_code_does():
    text = canonical_entrypoint(CAND, SPEC).replace("def main", "-- the entry\n\ndef   main")
    assert structural_problems(package(text), SPEC) == []
    namespaced = f"namespace X\n{canonical_entrypoint(CAND, SPEC)}\nend X\n"
    assert any("canonical" in p for p in structural_problems(package(namespaced), SPEC))
    other_code = canonical_entrypoint(CAND, SPEC).replace(f"serve {CAND}.code", "serve otherCode")
    assert structural_problems(package(other_code), SPEC)
    other_spec = canonical_entrypoint(CAND, "Other.specification")
    assert structural_problems(package(other_spec), SPEC)


def test_io_and_path_must_be_the_executor_format():
    assert any("io must be" in p for p in structural_problems(
        package(io={"inputs": {"rows": "provider"}, "outputs": {"answers": "client"}}), SPEC))
    assert any("entrypoint must be" in p for p in structural_problems(
        package(entry="Dovetail/Exchange/Candidates/bob/Main.lean"), SPEC))


def test_normalize_lean_strips_nested_block_and_line_comments():
    assert normalize_lean("a /- x /- y -/ z -/ b -- c\n  d") == "a b d"


def test_library_reference_entrypoint_is_canonical():
    """The data-access library's reference entrypoint must pass the same check as generated ones."""
    entry = json.loads((ROOT / "library" / "catalog" / "data-access-projection.json").read_text())["reference"]
    text = entry["files"]["@@candidate_dir@@/@@neg@@R@@round@@Exec.lean"]
    text = text.replace("@@candidate_module@@", CAND).replace("@@spec_module@@.specification", SPEC)
    assert normalize_lean(text) == normalize_lean(canonical_entrypoint(CAND, SPEC))


def test_generated_check_modules_import_what_they_name():
    spec_module = SPEC.rsplit(".", 1)[0]
    text = format_check_module("", spec_module, SPEC, CAND)
    assert f"import {spec_module}\nimport {CAND}\nimport Dovetail.Exchange.DataAccess.Format" in text
    assert "OnExecutorFormat" in text and f"(Dovetail.Exchange.DataAccess.model {CAND}.code) := rfl" in text
    assert "⟨_, _, rfl⟩" in spec_check_module("", spec_module, SPEC)


def test_auction_family_by_io():
    from pxc.core.exec_format import AUCTION, AUCTION_IO, family_of_io
    assert family_of_io(AUCTION_IO) is AUCTION
    good = package(canonical_entrypoint(CAND, SPEC, AUCTION), io=AUCTION_IO)
    assert structural_problems(good, SPEC) == []
    assert "Dovetail.Exchange.Auction.Exec.serve" in canonical_entrypoint(CAND, SPEC, AUCTION)
    assert any("canonical" in p for p in structural_problems(package(io=AUCTION_IO), SPEC))
    wrong = package(canonical_entrypoint(CAND, SPEC, AUCTION))
    assert any("canonical" in p for p in structural_problems(wrong, SPEC))
    text = format_check_module("", "S", SPEC, CAND, AUCTION)
    assert "Dovetail.Exchange.Auction.OnExecutorFormat" in text and "Dovetail.Exchange.Auction.model" in text


def test_open_auction_family_serves_the_whole_outcome():
    from pxc.core.exec_format import AUCTION, AUCTION_OPEN, AUCTION_OPEN_IO, family_of_io
    assert family_of_io(AUCTION_OPEN_IO) is AUCTION_OPEN
    entry = canonical_entrypoint(CAND, SPEC, AUCTION_OPEN)
    assert "Dovetail.Exchange.Auction.Exec.serveOpen" in entry
    assert structural_problems(package(entry, io=AUCTION_OPEN_IO), SPEC) == []
    closed = package(canonical_entrypoint(CAND, SPEC, AUCTION), io=AUCTION_OPEN_IO)
    assert any("serveOpen" in p for p in structural_problems(closed, SPEC))


def test_every_catalog_reference_package_has_a_registered_format():
    """A library reference must pass the gateway's structural checks, as a provider's package would: its
    io is one registered family's and its entrypoint is that family's canonical one."""
    from pxc.core.config import PROJECT_ROOT
    from pxc.library.catalog import load_catalog
    from pxc.library.render import instantiate
    required = {"data-access/projection": {"allowed_fields": ["name", "age"]},
                "data-access/row-filter": {"allowed_fields": ["name"], "filter_field": "country", "filter_op": "eq",
                                           "filter_value": "CH"}}
    checked = []
    for entry_id, entry in load_catalog(PROJECT_ROOT / "library" / "catalog").items():
        examples = (entry.params_schema or {}).get("examples") or [{}]
        params = required.get(entry_id, examples[0])
        result = instantiate(entry, params, "alice", "ng_0123456789ab", 1, "bob", 1)
        if result.package is None or not is_executable(result.package):
            continue
        assert structural_problems(result.package, result.spec_source.declaration) == [], entry_id
        checked.append(entry_id)
    assert {"auction/sats", "auction/sats-open", "auction/combinatorial", "data-access/projection",
            "data-access/row-filter"} <= set(checked)


def test_combinatorial_family_renders_its_size_into_the_package():
    from pxc.core.config import PROJECT_ROOT
    from pxc.core.exec_format import COMBINATORIAL, family_of_io
    from pxc.library.catalog import load_catalog
    from pxc.library.render import instantiate
    entry = load_catalog(PROJECT_ROOT / "library" / "catalog")["auction/combinatorial"]
    params = {"bidders": 4, "items": 2, "bound": 20, "properties": ["combinatorial/truthful"]}
    result = instantiate(entry, params, "alice", "ng_0123456789ab", 1, "bob", 1)
    package = result.package
    assert package is not None and family_of_io(package.io.model_dump()) is COMBINATORIAL
    spec_text = next(iter(result.spec_source.files.values()))
    assert 'Combinatorial.request 4 2 20 ["combinatorial/truthful"]' in spec_text
    assert "Combinatorial.Code 4 2 20" in package.files[package.manifest["module"].replace(".", "/") + ".lean"]
    assert any("4 bidders, 2 items" in a for a in package.manifest["assumptions"])


@pytest.mark.parametrize("properties", [["unknown/truthful"], ["auction/truthful", "combinatorial/efficient"]])
def test_adequacy_rejects_unknown_or_mixed_families(properties):
    from pxc.core.exec_format import adequacy_check_module

    with pytest.raises(ValueError):
        adequacy_check_module("Request", "Request.spec", properties)
