"""Real Lean machine checks (slow; `-m lean`). Lean runs in the shared `work/dovetail` tree through the
limiter and lock; the commits go to a throwaway worktree, never the real submodule."""
import pytest

from pxc.library.checker import LeanChecker, check_source
from pxc.library.service import Library
from pxc.library.store import Entry, LeanDecl

pytestmark = pytest.mark.lean


def test_machine_check_two_seeded_entries(library: Library):
    library._checker = LeanChecker()
    result = library.check(["agreement", "finality-and-persistence"])
    for entry_id in ("agreement", "finality-and-persistence"):
        record = library.get(entry_id).check
        assert record.status == "machine-checked", record.diagnostics
        assert all(d.found and set(d.axioms or []) <= {"propext", "Classical.choice", "Quot.sound"}
                   for d in record.declarations)
        assert record.lean_toolchain.startswith("leanprover/lean4:") and len(record.dovetail_commit) == 40
        assert library.get(entry_id).status_label == "Machine-checked only — not human reviewed"
    assert result["commit"]


def test_machine_check_rejects_unknown_names():
    entry = Entry(id="ghost", kind="property", title="Ghost", meaning="Does not exist.",
                  lean=[LeanDecl(name="Dovetail.Properties.Safety", module="Dovetail/Properties/Trace.lean"),
                        LeanDecl(name="Dovetail.Properties.NoSuchThing", module="Dovetail/Properties/Trace.lean")])
    assert "#print axioms Dovetail.Properties.NoSuchThing" in check_source(entry)
    record = LeanChecker().check(entry, {})
    assert record.status == "failed" and "NoSuchThing" in record.diagnostics
    assert [d.found for d in record.declarations] == [True, False]
