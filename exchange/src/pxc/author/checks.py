"""Whether a statement or a finished module fits the current library: the library's own submission rules, then Lean.

`check_statement` is what a Lean spec sent directly, and every draft of an English one, must pass: the library's
rules for contributed modules, a compile against this tree, and `<namespace>.<statement>` being a `Prop`.
`check_module` is the library's machine check itself (`pxc.library.checker`), run here before anything is
submitted, plus `holds : <statement>` and the agreed statement left unchanged.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from pxc.coding.workbench import rule_problems
from pxc.lean.lock import workspace_lock
from pxc.library.checker import LeanChecker, check_source, judge
from pxc.library.store import Entry
from pxc.library.submissions import SubmissionError, check_lean_text

from .session import Session

DIAGNOSTIC_CHARS = 4_000


@dataclass(frozen=True)
class Verdict:
    ok: bool
    report: str

    def text(self) -> str:
        return ("ok: " if self.ok else "FAILED: ") + self.report


class Lean(Protocol):
    workspace: Path

    def run_lean_text(self, text: str, *, files: dict[str, str] | None = None, build: list[str] | tuple[str, ...] = (),
                      timeout_s: int = 900, label: str = "scratch") -> object: ...

    def remove_library_files(self, rels: list[str]) -> None: ...


def frozen_prefix(spec_text: str, namespace: str) -> str:
    """The agreed statement without its closing `end <namespace>`: an implementation must start with it."""
    match = list(re.finditer(rf"^\s*end\s+{re.escape(namespace)}\s*$", spec_text, re.MULTILINE))
    if not match:
        raise SubmissionError(f"the module must close its namespace with `end {namespace}`")
    return spec_text[:match[-1].start()]


def proof_entry(session: Session, english: str | None = None) -> Entry:
    module = session.library_path
    meaning = (english or session.english or session.title).strip()
    return Entry.model_validate({
        "id": session.entry_id, "kind": "proof", "title": session.title,
        "meaning": f"{meaning}\n\nAgreed statement: `{session.namespace}.{session.statement}`; proof: "
                   f"`{session.namespace}.holds`.",
        "boundary": session.boundary or f"Exactly what `{session.namespace}.{session.statement}` states, as agreed "
                                         f"with {session.requester}.",
        "lean": [{"name": f"{session.namespace}.{session.statement}", "module": module},
                 {"name": f"{session.namespace}.holds", "module": module}],
        "tags": ["authored"], "source": f"agent:{session.requester}"})


class Checks:
    def __init__(self, lean: Lean, timeout_s: int = 900):
        self.lean, self.timeout_s = lean, timeout_s

    @property
    def tree(self) -> Path:
        return Path(self.lean.workspace)

    def where(self) -> str:
        info = LeanChecker(self.lean)
        return f"Lean {info.toolchain() or 'unknown'}, Dovetail {(info.commit() or 'unknown')[:12]}"

    def _rules(self, session: Session, text: str) -> Verdict | None:
        try:
            check_lean_text(text, session.library_path, session.namespace, self.tree)
        except SubmissionError as error:
            return Verdict(False, f"not compatible with the library's rules: {error}")
        if problems := rule_problems(text):
            return Verdict(False, "; ".join(f"line {n}: {what}" for n, what in problems[:10]))
        return None

    def _run(self, session: Session, text: str, check: str, label: str) -> tuple[bool, str]:
        files = {session.library_path: text if text.endswith("\n") else text + "\n"}
        with workspace_lock(self.tree):
            path = self.tree / session.library_path
            if path.exists() or path.is_symlink():
                return False, f"refusing to overwrite existing library module: {session.library_path}"
            try:
                result = self.lean.run_lean_text(check, files=files, build=[session.library_module],
                                                 timeout_s=self.timeout_s, label=label)
            finally:
                self.lean.remove_library_files(list(files))
        diagnostics = str(getattr(result, "diagnostics", ""))
        compiled = bool(getattr(result, "ok", False)) and not re.search(r"(^|\n)\S*:\d+:\d+: error", diagnostics)
        return compiled, diagnostics

    def check_statement(self, session: Session, text: str) -> Verdict:
        if failed := self._rules(session, text):
            return failed
        try:
            frozen_prefix(text, session.namespace)
        except SubmissionError as error:
            return Verdict(False, str(error))
        if re.search(r"\b(theorem|lemma)\s+holds\b", text):
            return Verdict(False, "the statement must not prove anything yet: leave `holds` to the implementation")
        check = f"import {session.library_module}\n\nexample : Prop := {session.namespace}.{session.statement}\n"
        compiled, diagnostics = self._run(session, text, check, f"author-spec-{session.entry_id}")
        if not compiled:
            return Verdict(False, f"does not compile against the current library ({self.where()}), or "
                                  f"`{session.namespace}.{session.statement}` is not a Prop:\n"
                                  + diagnostics[-DIAGNOSTIC_CHARS:])
        return Verdict(True, f"{session.namespace}.{session.statement} is a Prop and compiles against the current "
                             "library")

    def check_module(self, session: Session, text: str) -> Verdict:
        if failed := self._rules(session, text):
            return failed
        if not text.startswith(frozen_prefix(session.spec_text, session.namespace)):
            return Verdict(False, "the agreed statement was changed: keep it verbatim and add only after it, before "
                                  f"`end {session.namespace}`")
        entry = proof_entry(session)
        check = (check_source(entry)
                 + f"\nexample : {session.namespace}.{session.statement} := {session.namespace}.holds\n")
        compiled, diagnostics = self._run(session, text, check, f"author-proof-{session.entry_id}")
        passed, _, reason = judge(entry, compiled, diagnostics)
        if not passed:
            return Verdict(False, f"{reason}\n{diagnostics[-DIAGNOSTIC_CHARS:]}".strip())
        return Verdict(True, f"holds : {session.statement} is proved with standard axioms only; the library's check "
                             "passes here")
