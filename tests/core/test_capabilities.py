"""The runtime twin of Lean `DataAccess.Capability`: propagation and schema normalization."""
from datetime import UTC, datetime

from pxc.core import capabilities as caps
from pxc.core.models import Agreement, FieldDecl, Package, PackageIO

SCHEMA = [FieldDecl(name="dept"), FieldDecl(name="salary", format="digits"),
          FieldDecl(name="level", format=["L1", "L2"])]


def test_meet_and_join_follow_camel():
    assert caps.meet("anyone", ["bob"]) == ["bob"]
    assert caps.meet(["alice", "bob"], ["bob"]) == ["bob"]
    assert caps.meet(["alice"], ["bob"]) == []
    joined = caps.join(caps.cap(["alice", "bob"], ["party:alice"]), caps.cap(["bob"], ["tool:bob.dataset", "party:alice"]))
    assert joined == {"readers": ["bob"], "sources": ["party:alice", "tool:bob.dataset"]}
    assert caps.allows("anyone", "eve") and not caps.allows(["bob"], "alice")


def test_formats_match_lean_accepts():
    assert caps.accepts("digits", "0123") and not caps.accepts("digits", "")
    assert not caps.accepts("digits", "12.5") and not caps.accepts("digits", "withheld")
    assert not caps.accepts("digits", "١٢")  # non-ASCII digits: Lean Char.isDigit is ASCII only
    assert not caps.accepts("digits", " 12") and caps.accepts("text", "")
    assert caps.accepts(["L1", "L2"], "L1") and not caps.accepts(["L1", "L2"], "L3")


def test_normalize_drops_undeclared_and_malformed_and_is_idempotent():
    rows = [{"name": "ann", "dept": "eng", "salary": "100", "level": "L3"},
            {"dept": "eng", "salary": "withheld", "level": "L1"}, {"salary": 90}, "not a row"]
    out = caps.normalize(SCHEMA, rows)
    assert out == [{"dept": "eng", "salary": "100"}, {"dept": "eng", "level": "L1"}, {"salary": 90}, {}]
    assert caps.normalize(SCHEMA, out) == out
    assert caps.normalize_report(SCHEMA, rows) == {"name (undeclared)": 1, "level": 1, "salary": 1}


def test_package_interface_does_not_change_old_digests():
    plain = PackageIO(inputs={"dataset": "provider"}, outputs={"answers": "client"})
    assert "interface" not in plain.model_dump(mode="json")
    labelled = PackageIO(inputs={"dataset": "provider"}, outputs={"answers": "client"},
                         interface={"data_schema": [{"name": "salary", "format": "digits"}]})
    assert labelled.model_dump(mode="json")["interface"]["data_schema"][0]["readers"] == ["provider"]


def test_run_capabilities_declassify_only_what_leaves_the_provider():
    now = datetime(2026, 1, 1, tzinfo=UTC)
    agreement = Agreement(exchange_id="x", neg_id="ng_0123456789ab", round=1, spec_version=1,
                          spec_source_sha256="s" * 64, package_sha256="p" * 64, executor=None,
                          client="alice", provider="bob", at=now, expires_at=now)
    package = Package(files={}, manifest={}, io=PackageIO(
        inputs={"dataset": "provider", "queries": "client"}, outputs={"answers": "client", "log": "provider"},
        interface={"data_schema": [{"name": "dept", "readers": "anyone"}, {"name": "salary", "format": "digits"}]}))
    result = caps.run_capabilities(package, "p" * 64, agreement, 3)
    assert result["inputs"]["dataset"]["readers"] == ["bob"]
    assert "tool:bob.dataset#salary" in result["inputs"]["dataset"]["sources"]
    assert result["derived"]["readers"] == ["bob"]
    assert result["outputs"]["answers"]["readers"] == ["alice"]
    assert result["outputs"]["answers"]["declassified_by"]["spec_source_sha256"] == "s" * 64
    assert "run:ng_0123456789ab#3" in result["outputs"]["answers"]["sources"]
    assert "declassified_by" not in result["outputs"]["log"]
