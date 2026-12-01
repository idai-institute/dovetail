"""Remote machine-check records must contain complete evidence for the entry they describe."""
from copy import deepcopy
from types import SimpleNamespace

import pytest

from pxc.library.store import CheckRecord
from pxc.library.trust import _recheck, judge_record


@pytest.fixture
def entry():
    return {"lean": [{"name": "Dovetail.Library.Example.holds", "module": "Dovetail/Library/Example.lean"}],
            "check": {"status": "machine-checked", "declarations": [
                {"name": "Dovetail.Library.Example.holds", "kind": "declaration", "found": True, "axioms": []}]}}


def test_complete_evidence_is_accepted(entry):
    assert judge_record(entry) == []
    entry["check"]["declarations"][0]["axioms"] = ["propext", "Classical.choice", "Quot.sound"]
    assert judge_record(entry) == []


@pytest.mark.parametrize("field,value", [
    ("name", "Dovetail.Library.Other.holds"), ("kind", "module"), ("kind", "unknown"),
    ("kind", None), ("found", False), ("found", "true"), ("axioms", None),
    ("axioms", ["sorryAx"]), ("axioms", "propext"), ("axioms", [None]),
])
def test_mismatched_or_incomplete_declaration_is_rejected(entry, field, value):
    entry["check"]["declarations"][0][field] = value
    assert judge_record(entry)


@pytest.mark.parametrize("evidence", [None, [], {}, [None]])
def test_missing_or_malformed_evidence_is_rejected(entry, evidence):
    entry["check"]["declarations"] = evidence
    assert judge_record(entry)


def test_duplicate_and_extra_evidence_is_rejected(entry):
    duplicate = deepcopy(entry["check"]["declarations"][0])
    entry["check"]["declarations"].append(duplicate)
    assert judge_record(entry)
    duplicate["name"] = "Dovetail.Library.Other.holds"
    assert judge_record(entry)


@pytest.mark.parametrize("lean", [None, [], {}, [None]])
def test_missing_or_malformed_entry_declarations_are_rejected(entry, lean):
    entry["lean"] = lean
    assert judge_record(entry)


def test_duplicate_entry_declarations_are_rejected(entry):
    entry["lean"] *= 2
    entry["check"]["declarations"] *= 2
    assert judge_record(entry)


@pytest.mark.parametrize("kind", ["module", "namespace"])
def test_module_and_namespace_evidence_does_not_require_axioms(entry, kind):
    entry["lean"][0]["kind"] = kind
    entry["check"]["declarations"][0].update(kind=kind, axioms=None)
    assert judge_record(entry) == []


@pytest.mark.parametrize("existing", ["matching", "different", "symlink", "new", "exception"])
def test_recheck_preserves_installed_sources_and_cleans_temporary_files(entry, tmp_path, existing):
    entry.update(id="example", kind="proof", title="Example", meaning="Example", boundary="Example")
    rel = entry["lean"][0]["module"]
    path = tmp_path / rel
    path.parent.mkdir(parents=True)
    if existing in {"matching", "different"}:
        path.write_text("source" if existing == "matching" else "installed")
    elif existing == "symlink":
        path.symlink_to("missing.lean")
    calls = []

    def check(value, files):
        calls.append(files)
        for name, text in files.items():
            (tmp_path / name).write_text(text)
        if existing == "exception":
            raise RuntimeError("interrupted")
        return CheckRecord(status="machine-checked")

    def discard(files):
        for name in files:
            (tmp_path / name).unlink()

    checker = SimpleNamespace(workspace=tmp_path, check=check, discard=discard)
    if existing == "exception":
        with pytest.raises(RuntimeError, match="interrupted"):
            _recheck(entry, {rel: "source"}, lambda: checker)
    else:
        report = _recheck(entry, {rel: "source"}, lambda: checker)
        assert report["ok"] == (existing in {"matching", "new"})
    if existing == "matching":
        assert path.read_text() == "source" and calls == [{}]
    elif existing == "different":
        assert path.read_text() == "installed" and calls == []
    elif existing == "symlink":
        assert path.is_symlink() and calls == []
    else:
        assert not path.exists()
