"""Seed parser, entry model, store round trip, generated doc and search (no git, no Lean)."""
import json
from datetime import UTC, datetime
from pathlib import Path

import pytest

from pxc.library.catalog import load_catalog
from pxc.library.leanindex import index_text
from pxc.library.search import search
from pxc.library.seed import RANKED_DOC, parse_ranked, seed_entries
from pxc.library.store import (Entry, LibraryStore, Review, Reviewer, contributed_module, from_catalog,
                               pascal, render_doc, status_label)

from library_fixtures import CATALOG_DIR, DOVETAIL


@pytest.fixture(scope="module")
def seeds() -> list[Entry]:
    return seed_entries(DOVETAIL, CATALOG_DIR)


def test_seed_parses_20_10_10_with_lean_names(seeds):
    by_kind = {k: [e for e in seeds if e.kind == k] for k in ("property", "proof", "primitive", "template")}
    assert [len(by_kind[k]) for k in ("property", "proof", "primitive")] == [20, 10, 10]
    assert len(by_kind["template"]) == len(load_catalog(CATALOG_DIR))
    for kind in ("property", "proof", "primitive"):
        assert [e.rank for e in by_kind[kind]] == list(range(1, len(by_kind[kind]) + 1))
    assert len({e.id for e in seeds}) == len(seeds)
    assert all(e.source == "dovetail" and not e.review.human_reviewed and e.check.status == "unchecked"
               for e in seeds)

    safety = next(e for e in seeds if e.id == "safety-and-invariant-preservation")
    assert safety.title == "Safety and invariant preservation"
    assert "\\forall \\rho\\in R" in safety.meaning and not safety.meaning.startswith("**Meaning")
    names = {d.name: d.module for d in safety.lean}
    assert names["Dovetail.Properties.Safety"] == "Dovetail/Properties/Trace.lean"
    assert names["Dovetail.Verification.Model.Safety"] == "Dovetail/Protocol/Verification.lean"

    proof = next(e for e in seeds if e.kind == "proof" and e.rank == 1)
    assert [d.name for d in proof.lean] == ["Dovetail.Consensus.ReliableBroadcast.cross_time_agreement"]
    assert proof.lean[0].module == "Dovetail/Consensus/ReliableBroadcast/Safety.lean"
    assert proof.boundary.startswith("ideal session authentication") and "Boundary" not in proof.meaning
    assert proof.meaning.startswith("For arbitrary finite membership")
    assert all(e.boundary for e in by_kind["proof"]) and all(e.lean for e in by_kind["proof"])

    dsl = next(e for e in by_kind["primitive"] if e.rank == 2)
    assert {"Dovetail.Protocol.Interface", "Dovetail.Protocol.Program"} <= {d.name for d in dsl.lean}
    assert sum(bool(e.lean) for e in seeds if e.kind != "template") == 40

    template = next(e for e in by_kind["template"] if e.id == "auction-sealed")
    assert template.template["entry_id"] == "auction/sealed" and template.catalog_entry.kind == "certified"
    assert "dominant-strategy-incentive-compatibility" in template.related


def test_parse_ranked_minimal(tmp_path: Path):
    (tmp_path / "Dovetail").mkdir()
    (tmp_path / "Dovetail" / "Foo.lean").write_text("namespace Dovetail.Foo\ndef Good : Prop := True\n"
                                                    "theorem good_thm : Good := trivial\nend Dovetail.Foo\n")
    doc = """# x
## Top 2 general properties
### 1. Good things
**Meaning.** Good happens: \\[ G \\]
See [`Foo.Good`](../Dovetail/Foo.lean) and `good_thm`.
## Top 1 individual proofs
### 1. A theorem
**Theorem:**
[`Dovetail.Foo.good_thm`](../Dovetail/Foo.lean)

It holds.

**Boundary:** only here.
## How to use the ranking
ignored
"""
    entries = parse_ranked(doc, tmp_path)
    assert [(e.kind, e.id) for e in entries] == [("property", "good-things"), ("proof", "a-theorem")]
    assert [d.name for d in entries[0].lean] == ["Dovetail.Foo.Good", "Dovetail.Foo.good_thm"]
    assert entries[1].meaning == "It holds." and entries[1].boundary == "only here."
    assert (DOVETAIL / RANKED_DOC).is_file()


def test_lean_index_namespaces():
    index = index_text("namespace Dovetail\nnamespace A\n/- def Hidden -/\n@[simp] theorem t : True := trivial\n"
                       "end A\nstructure S where\n  x : Nat\nend Dovetail\nnamespace Dovetail.Library.X\n"
                       "noncomputable def Y.z : Nat := 0\nend Dovetail.Library.X\n", "Dovetail/T.lean")
    assert index.declarations == {"Dovetail.A.t", "Dovetail.S", "Dovetail.Library.X.Y.z"}
    assert index.resolve("A.t") == ("Dovetail.A.t", "declaration")
    assert index.resolve("A") == ("Dovetail.A", "namespace")
    assert index.resolve("Hidden") is None


def test_store_round_trip_and_doc(tmp_path: Path, seeds):
    store = LibraryStore(tmp_path)
    assert not store.initialized()
    for entry in seeds:
        store.save(entry)
    assert store.initialized()
    loaded = store.load()
    assert list(loaded) == [e.id for e in sorted(seeds, key=lambda e: (["property", "proof", "primitive",
                                                                        "template"].index(e.kind), e.rank or 0,
                                                                       e.id))]
    assert loaded["agreement"] == next(e for e in seeds if e.id == "agreement")
    path = tmp_path / "library/entries/properties/agreement.json"
    assert json.loads(path.read_text())["review"] == {"human_reviewed": False, "reviewers": []}
    assert set(store.catalog()) == set(load_catalog(CATALOG_DIR))
    assert store.catalog()["auction/sealed"] == load_catalog(CATALOG_DIR)["auction/sealed"]

    reviewed = loaded["agreement"].model_copy(update={"review": Review(human_reviewed=True, reviewers=[
        Reviewer(name="Ada", at=datetime(2026, 10, 2, tzinfo=UTC), note="quantifiers ok")])})
    store.save(reviewed)
    store.write_doc()
    doc = (tmp_path / "docs/LIBRARY.md").read_text()
    for heading in ("## Top general properties", "## Individual proofs", "## Reusable primitives",
                    "## Request templates"):
        assert heading in doc
    assert "### 1. Safety and invariant preservation" in doc and "**Meaning.**" in doc
    assert "**Boundary.**" in doc and "**Theorem:**" in doc
    assert "[`Dovetail.Properties.Safety`](../Dovetail/Properties/Trace.lean)" in doc
    assert doc.count("Not machine-checked — not human reviewed") == len(seeds) - 1
    assert "Human reviewed (by Ada); not machine-checked" in doc and "quantifiers ok" in doc

    path.write_text(path.read_text().replace('"agreement"', '"other-id"', 1))
    with pytest.raises(ValueError, match="must be"):
        LibraryStore(tmp_path).load()


def test_status_labels_and_model_rules(seeds):
    entry = seeds[0]
    assert status_label(entry) == "Not machine-checked — not human reviewed"
    checked = entry.model_copy(update={"check": entry.check.model_copy(update={"status": "machine-checked"})})
    assert checked.status_label == "Machine-checked only — not human reviewed"
    failed = entry.model_copy(update={"check": entry.check.model_copy(update={"status": "failed"})})
    assert failed.status_label == "Machine check failed — not human reviewed"
    assert entry.summary()["status_label"] == entry.view()["status_label"]
    for bad in ({"id": "Bad Id"}, {"kind": "theorem"}, {"meaning": " "}, {"source": "me"},
                {"tags": ["Not A Slug"]}, {"kind": "template"}):
        with pytest.raises(ValueError):
            Entry.model_validate(entry.model_dump() | bad)
    assert pascal("my-tiny-prop") == "MyTinyProp" and pascal("2pc") == "E2pc"
    assert contributed_module("my-tiny-prop") == "Dovetail/Library/MyTinyProp.lean"
    catalog = load_catalog(CATALOG_DIR)["data-access/projection"]
    assert from_catalog(catalog).catalog_entry == catalog


def test_search_ranks_filters_and_snippets(seeds):
    hits = search(seeds, "agreement")
    assert hits[0]["id"] == "agreement"
    assert {"reliable-broadcast-cross-time-agreement", "broadcast-reliable"} <= {h["id"] for h in hits}
    assert all(h["score"] > 0 for h in hits) and hits == sorted(hits, key=lambda h: -h["score"])
    assert "agreement" in hits[0]["snippet"].lower() or hits[0]["snippet"]
    assert [h["id"] for h in search(seeds, "agreement", kind="proof")][0] == \
        "reliable-broadcast-cross-time-agreement"
    assert search(seeds, "Dovetail.Properties.DifferentialPrivacy")[0]["id"] == "differential-privacy"
    assert search(seeds, "zzzz-nothing") == []
    assert len(search(seeds)) == len(seeds) and len(search(seeds, limit=3)) == 3
    assert {h["id"] for h in search(seeds, family="auction", kind="template")} == {"auction-sealed"}
    assert search(seeds, reviewed=True) == [] and len(search(seeds, checked="unchecked")) == len(seeds)
    assert all("privacy" in h["tags"] for h in search(seeds, tags=["privacy"]))
    hit = search(seeds, "Byzantine agreement", kind="template")
    assert {"broadcast-reliable", "consensus-quorum-commit"} <= {h["id"] for h in hit}
    assert hit[0]["entry_id"] in ("broadcast/reliable", "consensus/quorum-commit")


def test_render_doc_empty_sections():
    doc = render_doc([])
    assert "(none yet)" in doc and "0 entries" in doc
