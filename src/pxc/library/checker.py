"""Machine check of a library entry in real Lean (through `pxc.lean`, the limiter and the lock).

For an entry we generate one small file:

    import <every declared module>
    open <namespace> in example : True := trivial        -- for each declared namespace
    #print axioms <name>                                 -- for each declared declaration

The entry is machine-checked iff the file compiles, every declared name exists, and every
declaration's axioms are among `propext`, `Classical.choice` and `Quot.sound` (so no `sorryAx`
and no custom axiom). This checks that the Lean side of the entry is real and closed; it says
nothing about whether the prose describes it well — that is what human review is for.
"""
from __future__ import annotations

import re
import subprocess
from datetime import UTC, datetime
from pathlib import Path
from typing import Protocol

from pxc.core.clock import Clock, SystemClock

from .store import ALLOWED_AXIOMS, CheckedDecl, CheckRecord, Entry

DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")
CLIP = 4000


class Checker(Protocol):
    def check(self, entry: Entry, files: dict[str, str]) -> CheckRecord:
        """Machine-check `entry`. `files` are contributed Lean modules (paths below
        `Dovetail/Library/`) that must be placed in the checking tree first."""
        ...


def check_source(entry: Entry) -> str:
    modules = sorted({d.module_name for d in entry.lean})
    lines = [f"import {m}" for m in modules] + [""]
    for decl in entry.lean:
        if decl.kind == "namespace":
            lines.append(f"open {decl.name} in example : True := trivial")
        elif decl.kind == "declaration":
            lines.append(f"#print axioms {decl.name}")
    return "\n".join(lines) + "\n"


def parse_axioms(output: str) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for name, axioms in DEPENDS.findall(output):
        found[name] = [a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()]
    for name in NO_AXIOMS.findall(output):
        found[name] = []
    return found


def judge(entry: Entry, compiled: bool, output: str) -> tuple[bool, list[CheckedDecl], str | None]:
    """(passed, per-declaration records, reason when failed)."""
    axioms = parse_axioms(output)
    records: list[CheckedDecl] = []
    problems: list[str] = []
    for decl in entry.lean:
        if decl.kind == "declaration":
            got = axioms.get(decl.name)
            records.append(CheckedDecl(name=decl.name, kind=decl.kind, found=got is not None, axioms=got))
            if got is None:
                problems.append(f"{decl.name}: not found")
            elif bad := sorted(set(got) - set(ALLOWED_AXIOMS)):
                problems.append(f"{decl.name}: uses disallowed axioms {bad}")
        else:
            records.append(CheckedDecl(name=decl.name, kind=decl.kind, found=compiled))
    if not entry.lean:
        problems.append("the entry declares no Lean names")
    if not compiled:
        problems.insert(0, "the check file did not compile")
    return not problems, records, "; ".join(problems) or None


class LeanChecker:
    """The real checker, over the shared built tree `work/dovetail` (`pxc.lean.LeanToolkit`)."""

    def __init__(self, toolkit: object | None = None, clock: Clock | None = None, timeout_s: int = 900):
        if toolkit is None:
            from pxc.lean.toolkit import LeanToolkit
            toolkit = LeanToolkit()
        self.toolkit = toolkit
        self.clock = clock or SystemClock()
        self.timeout_s = timeout_s

    @property
    def workspace(self) -> Path:
        return Path(self.toolkit.workspace)  # type: ignore[attr-defined]

    def toolchain(self) -> str | None:
        path = self.workspace / "lean-toolchain"
        return path.read_text().strip() if path.is_file() else None

    def commit(self) -> str | None:
        done = subprocess.run(["git", "-C", str(self.workspace), "rev-parse", "HEAD"], capture_output=True,
                              text=True)
        return done.stdout.strip() or None

    def check(self, entry: Entry, files: dict[str, str]) -> CheckRecord:
        build = [rel.removesuffix(".lean").replace("/", ".") for rel in files]
        result = self.toolkit.run_lean_text(  # type: ignore[attr-defined]
            check_source(entry), files=files, build=build, timeout_s=self.timeout_s,
            label=f"library-{entry.id}")
        compiled = result.ok and not re.search(r"(^|\n)\S*:\d+:\d+: error", result.diagnostics)
        passed, records, reason = judge(entry, compiled, result.diagnostics)
        diagnostics = None
        if not passed:
            diagnostics = (f"{reason}\n\n{result.diagnostics}".strip())[-CLIP:]
        return CheckRecord(status="machine-checked" if passed else "failed", declarations=records,
                           lean_toolchain=self.toolchain(), dovetail_commit=self.commit(),
                           checked_at=self.clock.now().astimezone(UTC), duration_s=result.duration_s,
                           diagnostics=diagnostics)

    def discard(self, files: dict[str, str]) -> None:
        """Remove a rejected contribution's modules from the checking tree."""
        self.toolkit.remove_library_files(list(files))  # type: ignore[attr-defined]


def now_utc(clock: Clock | None = None) -> datetime:
    return (clock or SystemClock()).now().astimezone(UTC)
