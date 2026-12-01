"""Shared fakes for the author tests: a fake Lean that mimics the library's checks, scripted coders, a fake library."""
import re
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path

from pxc.author.service import Author
from pxc.coding.clients import FakeCoder
from pxc.core.clock import FakeClock

NS = "Dovetail.Library.MiniEscrow"
SPEC = f"""import Dovetail.Properties.Trace

namespace {NS}

structure Escrow where
  buyer : Nat
  held : Nat
  seller : Nat

def total (s : Escrow) : Nat := s.buyer + s.held + s.seller

def release (s : Escrow) : Escrow := {{ s with held := 0, seller := s.seller + s.held }}

def Statement : Prop := ∀ s, total (release s) = total s

end {NS}
"""
PROOF = SPEC.replace(f"end {NS}",
                     f"theorem holds : Statement := by\n  intro s\n  simp [total, release]; omega\n\nend {NS}")


@dataclass
class Result:
    ok: bool
    diagnostics: str


class FakeLean:
    """Compiles unless a file or the check says BAD; `#print axioms X` finds X iff the module defines its last name."""

    def __init__(self, tree: Path):
        self.workspace = tree
        self.runs: list[tuple[str, dict]] = []
        self.removed: list[str] = []

    def run_lean_text(self, text, *, files=None, build=(), timeout_s=900, label="scratch"):
        files = dict(files or {})
        self.runs.append((text, files))
        body = "".join(files.values())
        if "BAD" in body:
            return Result(False, "x.lean:1:1: error: fake failure")
        for name in re.findall(r"example : Prop := (\S+)", text):
            if not re.search(rf"\bdef\s+{name.rsplit('.', 1)[-1]}\b", body):
                return Result(False, f"check.lean:3:1: error: unknown identifier '{name}'")
        if ".holds" in text and "theorem holds" not in body:
            return Result(False, "check.lean:3:1: error: unknown identifier 'holds'")
        out = []
        for name in re.findall(r"#print axioms (\S+)", text):
            short = name.rsplit(".", 1)[-1]
            if re.search(rf"\b(def|theorem)\s+{short}\b", body):
                out.append(f"'{name}' depends on axioms: [propext]")
        return Result(True, "\n".join(out))

    def remove_library_files(self, rels):
        self.removed += rels


class FakeLibrary:
    def __init__(self, verdict="committed"):
        self.verdict, self.submitted = verdict, []

    def entry_exists(self, entry_id):
        return entry_id == "taken"

    def submit(self, entry, lean_text):
        self.submitted.append((entry, lean_text))
        return {"submission_id": "sub_1", "status": "queued", "note": "", "agent_id": "anonymous"}

    def submission(self, submission_id):
        return {"status": self.verdict, "commit_sha": "abc", "error": "nope" if self.verdict == "rejected" else None}


def named(text, suffix):
    return text.replace(NS, NS + suffix)


def write(text):
    return [("Write", {"file_path": "mine/Main.lean", "content": text})]


def make(tmp_path, tree, scripts, library=None):
    coders = [FakeCoder(s, model="deepseek-chat") for s in scripts]
    return Author(tmp_path / "state", FakeLean(tree), lambda tracker: coders.pop(0), library=library,
                  clock=FakeClock(datetime(2026, 11, 26, 12, tzinfo=UTC)))
