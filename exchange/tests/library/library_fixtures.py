"""Shared helpers for the library tests (constants and a fake checker; no Lean)."""
from datetime import UTC, datetime
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2]
DOVETAIL = PROJECT.parent
CATALOG_DIR = PROJECT / "library" / "catalog"
COPIED = ("docs/theory/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md", "Dovetail/Properties/Trace.lean",
          "Dovetail/Temporal.lean", "lean-toolchain")



class FakeChecker:
    """Passes unless the entry id contains 'bad' or the Lean text contains 'BAD'. No Lean."""

    def __init__(self):
        self.calls: list[tuple[str, dict]] = []
        self.discarded: list[dict] = []

    def check(self, entry, files):
        from pxc.library.store import CheckedDecl, CheckRecord
        self.calls.append((entry.id, dict(files)))
        bad = "bad" in entry.id or any("BAD" in text for text in files.values())
        return CheckRecord(
            status="failed" if bad else "machine-checked",
            declarations=[CheckedDecl(name=d.name, kind=d.kind, found=not bad,
                                      axioms=[] if d.kind == "declaration" and not bad else None)
                          for d in entry.lean],
            lean_toolchain="leanprover/lean4:fake", dovetail_commit="0" * 40,
            checked_at=datetime(2026, 10, 26, tzinfo=UTC), duration_s=0.01,
            diagnostics="<check>:3:0: error: unknown constant 'X'" if bad else None)

    def discard(self, files):
        self.discarded.append(dict(files))
