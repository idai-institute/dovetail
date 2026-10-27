"""Library entries: the data model, one-JSON-per-entry storage and the generated `docs/LIBRARY.md`.

The library lives inside a Dovetail checkout (the `library/proposals` worktree):

    library/entries/{properties,proofs,primitives,templates}/<id>.json
    docs/LIBRARY.md                                  generated, ranked-doc style

Entry kinds are the three sections of Dovetail's `docs/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md`
(`property`, `proof`, `primitive`) plus `template`, a request template from `library/catalog`
kept verbatim under `template` so instantiation digests do not change.

Review is binary and human only (`review.human_reviewed`). Everything not human reviewed is
labelled as such wherever an entry is shown (`status_label`).
"""
from __future__ import annotations

import json
import re
from datetime import datetime
from functools import cached_property
from pathlib import Path
from typing import Any, Literal

from pydantic import Field, field_validator, model_validator

from pxc.core.models import Model

from .catalog import CatalogEntry, CatalogError

Kind = Literal["property", "proof", "primitive", "template"]
KINDS: tuple[str, ...] = ("property", "proof", "primitive", "template")
SUBMITTABLE_KINDS: tuple[str, ...] = ("property", "proof", "primitive")
KIND_DIRS = {"property": "properties", "proof": "proofs", "primitive": "primitives",
             "template": "templates"}
SECTIONS = {"property": "Top general properties", "proof": "Individual proofs",
            "primitive": "Reusable primitives", "template": "Request templates"}
ENTRY_ID = re.compile(r"^[a-z0-9]+(?:-[a-z0-9]+)*$")
LEAN_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*$")
MODULE_PATH = re.compile(r"^Dovetail(?:/[A-Za-z_][A-Za-z0-9_]*)+\.lean$")
SOURCE = re.compile(r"^(?:dovetail|agent:[a-z][a-z0-9_]{0,31})$")
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
ENTRIES_DIR = "library/entries"
DOC_PATH = "docs/LIBRARY.md"
NOT_REVIEWED = "not human reviewed"


class LeanDecl(Model):
    name: str  # fully qualified Lean name (or the module name for kind "module")
    module: str  # file inside the Dovetail tree, e.g. Dovetail/Properties/Trace.lean
    kind: Literal["declaration", "namespace", "module"] = "declaration"

    @field_validator("name")
    @classmethod
    def _name(cls, value: str) -> str:
        if not LEAN_NAME.fullmatch(value):
            raise ValueError(f"not a Lean name: {value!r}")
        return value

    @field_validator("module")
    @classmethod
    def _module(cls, value: str) -> str:
        if not MODULE_PATH.fullmatch(value):
            raise ValueError(f"module must be a Dovetail/....lean path: {value!r}")
        return value

    @property
    def module_name(self) -> str:
        return self.module.removesuffix(".lean").replace("/", ".")


class CheckedDecl(Model):
    name: str
    kind: str = "declaration"
    found: bool
    axioms: list[str] | None = None  # None for namespaces/modules or unknown names


class CheckRecord(Model):
    status: Literal["unchecked", "machine-checked", "failed"] = "unchecked"
    declarations: list[CheckedDecl] = Field(default_factory=list)
    lean_toolchain: str | None = None
    dovetail_commit: str | None = None
    checked_at: datetime | None = None
    duration_s: float | None = None
    diagnostics: str | None = None  # Lean output on failure (clipped)


Verdict = Literal["good", "risks", "problems"]
VERDICTS: tuple[str, ...] = ("good", "risks", "problems")  # best to worst
VERDICT_LABEL = {"good": "looks good", "risks": "some risks", "problems": "clear problems"}


class Reviewer(Model):
    name: str
    at: datetime
    note: str = ""
    verdict: Verdict | None = None  # the audit scale: 🟩 good, 🟨 risks, 🟥 problems




class Review(Model):
    """Binary human review. Machines never set `human_reviewed`."""
    human_reviewed: bool = False
    reviewers: list[Reviewer] = Field(default_factory=list)

    @property
    def verdict(self) -> str | None:
        """The worst verdict any reviewer gave, so one reviewer's problems are never hidden."""
        given = [r.verdict for r in self.reviewers if r.verdict]
        return max(given, key=VERDICTS.index) if given else None


class Entry(Model):
    id: str
    kind: Kind
    title: str
    rank: int | None = None
    meaning: str
    lean: list[LeanDecl] = Field(default_factory=list)
    boundary: str = ""
    tags: list[str] = Field(default_factory=list)
    related: list[str] = Field(default_factory=list)
    source: str = "dovetail"
    check: CheckRecord = Field(default_factory=CheckRecord)
    review: Review = Field(default_factory=Review)
    template: dict[str, Any] | None = None  # kind "template": the catalog entry, verbatim

    @field_validator("id")
    @classmethod
    def _id(cls, value: str) -> str:
        if not ENTRY_ID.fullmatch(value) or len(value) > 80:
            raise ValueError(f"id must be a lowercase slug (a-z, 0-9, '-'), at most 80 chars: {value!r}")
        return value

    @field_validator("source")
    @classmethod
    def _source(cls, value: str) -> str:
        if not SOURCE.fullmatch(value):
            raise ValueError(f"source must be 'dovetail' or 'agent:<agent id>': {value!r}")
        return value

    @model_validator(mode="after")
    def _check(self) -> Entry:
        if not self.title.strip():
            raise ValueError("title must not be empty")
        if not self.meaning.strip():
            raise ValueError("meaning must not be empty")
        if (self.kind == "template") != (self.template is not None):
            raise ValueError("exactly the template entries carry a `template`")
        if self.template is not None:
            try:
                catalog = CatalogEntry.model_validate(self.template)
            except ValueError as error:
                raise ValueError(f"template: {error}") from None
            if catalog.file_stem != self.id:
                raise ValueError(f"a template's id must be {catalog.file_stem!r}")
        for tag in self.tags + self.related:
            if not ENTRY_ID.fullmatch(tag):
                raise ValueError(f"tags and related ids must be slugs: {tag!r}")
        return self

    # --- views -----------------------------------------------------------------------------

    @cached_property
    def catalog_entry(self) -> CatalogEntry | None:
        return CatalogEntry.model_validate(self.template) if self.template is not None else None

    @property
    def rel_path(self) -> str:
        return f"{ENTRIES_DIR}/{KIND_DIRS[self.kind]}/{self.id}.json"

    @property
    def status_label(self) -> str:
        return status_label(self)

    def summary(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "id": self.id, "kind": self.kind, "title": self.title, "rank": self.rank,
            "tags": self.tags, "source": self.source, "lean": [d.name for d in self.lean],
            "human_reviewed": self.review.human_reviewed, "verdict": self.review.verdict,
            "check_status": self.check.status,
            "status_label": self.status_label}
        if self.catalog_entry is not None:  # the fields the old catalog search returned
            out |= self.catalog_entry.summary() | {"kind": "template",
                                                   "template_kind": self.catalog_entry.kind}
        return out

    def view(self) -> dict[str, Any]:
        dumped = self.model_dump(mode="json")
        dumped["review"]["verdict"] = self.review.verdict
        return dumped | {"status_label": self.status_label}


def status_label(entry: Entry) -> str:
    """The review/check status, phrased so nobody mistakes a machine check for a human review."""
    check = entry.check.status
    if entry.review.human_reviewed:
        names = ", ".join(r.name for r in entry.review.reviewers) or "a human"
        suffix = {"machine-checked": "; machine-checked", "failed": "; machine check FAILED",
                  "unchecked": "; not machine-checked"}[check]
        verdict = entry.review.verdict
        found = f": {VERDICT_LABEL[verdict]}" if verdict else ""
        return f"Human reviewed (by {names}){found}{suffix}"
    return {"machine-checked": f"Machine-checked only — {NOT_REVIEWED}",
            "failed": f"Machine check failed — {NOT_REVIEWED}",
            "unchecked": f"Not machine-checked — {NOT_REVIEWED}"}[check]


def pascal(slug: str) -> str:
    """`my-tiny-prop` -> `MyTinyProp` (a valid Lean identifier component)."""
    text = "".join(part[:1].upper() + part[1:] for part in slug.split("-"))
    return text if text[:1].isalpha() else "E" + text


def contributed_module(entry_id: str) -> str:
    """Module path for a contributed Lean module: Dovetail/Library/<PascalSlug>.lean."""
    return f"Dovetail/Library/{pascal(entry_id)}.lean"


def sort_key(entry: Entry) -> tuple[int, int, int, str]:
    return (KINDS.index(entry.kind), 0 if entry.rank is not None else 1, entry.rank or 0, entry.id)


def from_catalog(catalog: CatalogEntry) -> Entry:
    """A template entry wrapping a catalog entry verbatim. Lean names come from its properties."""
    from .properties import BY_LEAN

    lean = []
    for name in catalog.properties:
        prop = BY_LEAN.get(name)
        if prop is not None:
            lean.append(LeanDecl(name=name, module=prop.module.replace(".", "/") + ".lean"))
    return Entry(id=catalog.file_stem, kind="template", title=catalog.title, meaning=catalog.english,
                 lean=lean, tags=[catalog.family], source="dovetail",
                 template=catalog.model_dump(mode="json"))


# --- storage -----------------------------------------------------------------------------------

class StoreError(ValueError):
    pass


class LibraryStore:
    """Entries under `<root>/library/entries/`, cached until any entry file changes on disk."""

    def __init__(self, root: str | Path):
        self.root = Path(root)
        self._cache: tuple[tuple, dict[str, Entry]] | None = None

    @property
    def entries_dir(self) -> Path:
        return self.root / ENTRIES_DIR

    @property
    def doc_path(self) -> Path:
        return self.root / DOC_PATH

    def initialized(self) -> bool:
        return self.entries_dir.is_dir()

    def _files(self) -> list[Path]:
        return sorted(p for kind in KINDS for p in (self.entries_dir / KIND_DIRS[kind]).glob("*.json"))

    def load(self) -> dict[str, Entry]:
        """All entries keyed by id, in display order (kind, rank, id)."""
        files = self._files()
        signature = tuple((str(p), p.stat().st_mtime_ns, p.stat().st_size) for p in files)
        if self._cache is not None and self._cache[0] == signature:
            return self._cache[1]
        entries: dict[str, Entry] = {}
        for path in files:
            try:
                entry = Entry.model_validate(json.loads(path.read_text()))
            except (ValueError, OSError) as error:
                raise StoreError(f"{path.relative_to(self.root)}: {error}") from None
            if path.parent.name != KIND_DIRS[entry.kind] or path.stem != entry.id:
                raise StoreError(f"{path.relative_to(self.root)}: must be {entry.rel_path}")
            if entry.id in entries:
                raise StoreError(f"duplicate entry id {entry.id!r}")
            entries[entry.id] = entry
        ordered = {e.id: e for e in sorted(entries.values(), key=sort_key)}
        self._cache = (signature, ordered)
        return ordered

    def get(self, entry_id: str) -> Entry | None:
        return self.load().get(entry_id)

    def save(self, entry: Entry) -> str:
        """Write one entry (pretty JSON, trailing newline); returns its path relative to root."""
        path = self.root / entry.rel_path
        path.parent.mkdir(parents=True, exist_ok=True)
        data = entry.model_dump(mode="json", exclude_none=False)
        path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        self._cache = None
        return entry.rel_path

    def write_doc(self, entries: dict[str, Entry] | None = None) -> str:
        path = self.doc_path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(render_doc(list((entries or self.load()).values())))
        return DOC_PATH

    def catalog(self) -> dict[str, CatalogEntry]:
        """The template entries as catalog entries, keyed by catalog `entry_id`."""
        out: dict[str, CatalogEntry] = {}
        for entry in self.load().values():
            if entry.catalog_entry is not None:
                out[entry.catalog_entry.entry_id] = entry.catalog_entry
        if not out:
            raise CatalogError(f"{self.entries_dir} has no template entries")
        return out


# --- generated markdown ------------------------------------------------------------------------

def _link(decl: LeanDecl) -> str:
    return f"[`{decl.name}`](../{decl.module})"


def _status_line(entry: Entry) -> str:
    parts = [f"**Status.** {entry.status_label}."]
    if entry.review.human_reviewed:
        for reviewer in entry.review.reviewers:
            note = f": {reviewer.note}" if reviewer.note else ""
            verdict = f" ({VERDICT_LABEL[reviewer.verdict]})" if reviewer.verdict else ""
            parts.append(f"Reviewed by {reviewer.name} on {reviewer.at.date().isoformat()}{verdict}{note}.")
    check = entry.check
    if check.status != "unchecked" and check.checked_at is not None:
        commit = f" at Dovetail `{check.dovetail_commit[:12]}`" if check.dovetail_commit else ""
        toolchain = f" with `{check.lean_toolchain}`" if check.lean_toolchain else ""
        parts.append(f"Machine check {check.checked_at.date().isoformat()}{commit}{toolchain}.")
    return " ".join(parts)


def _axioms(entry: Entry) -> str | None:
    decls = [d for d in entry.check.declarations if d.axioms is not None]
    if entry.check.status != "machine-checked" or not decls:
        return None
    used = sorted({a for d in decls for a in d.axioms or []})
    return "**Axioms.** " + (", ".join(f"`{a}`" for a in used) if used else "none") + "."


def render_entry(entry: Entry, number: int | None) -> str:
    heading = f"### {number}. {entry.title}" if number is not None else f"### {entry.title}"
    lines = [heading, "", f"`{entry.id}` · source `{entry.source}`", "", _status_line(entry), ""]
    if entry.kind == "proof" and entry.lean:
        lines += ["**Theorem:**", ", ".join(_link(d) for d in entry.lean), ""]
    lines += [f"**Meaning.** {entry.meaning.strip()}", ""]
    if entry.lean and entry.kind != "proof":
        lines += ["**Lean.** " + ", ".join(_link(d) for d in entry.lean), ""]
    if entry.boundary.strip():
        lines += [f"**Boundary.** {entry.boundary.strip()}", ""]
    if entry.catalog_entry is not None:
        catalog = entry.catalog_entry
        lines += [f"**Template.** `{catalog.entry_id}` ({catalog.kind}, verification cost {catalog.cost}; "
                  f"{'with' if catalog.reference else 'no'} reference package).", ""]
    if axioms := _axioms(entry):
        lines += [axioms, ""]
    if entry.tags:
        lines += ["Tags: " + ", ".join(f"`{t}`" for t in entry.tags) + ".", ""]
    if entry.related:
        lines += ["Related: " + ", ".join(f"`{r}`" for r in entry.related) + ".", ""]
    return "\n".join(lines)


def render_doc(entries: list[Entry]) -> str:
    entries = sorted(entries, key=sort_key)
    reviewed = sum(e.review.human_reviewed for e in entries)
    checked = sum(e.check.status == "machine-checked" for e in entries)
    out = [
        "# Dovetail library", "",
        "This file is generated by `pxc library` from the entries under `library/entries/`; do not",
        "edit it by hand. It follows the style of",
        "[Ranked properties, proofs and primitives](RANKED_PROPERTIES_PROOFS_PRIMITIVES.md).", "",
        "Every entry states its review status. **Human reviewed** means a named person reviewed the",
        "entry. **Machine-checked only — not human reviewed** means Lean compiled a check file that",
        "imports the declared modules, every declared name exists, and `#print axioms` shows only",
        f"{', '.join(f'`{a}`' for a in ALLOWED_AXIOMS)}; it does not mean the prose is right. Entries",
        "that are not human reviewed must not be presented as reviewed.", "",
        f"{len(entries)} entries: {reviewed} human reviewed, {checked} machine-checked.", ""]
    for kind in KINDS:
        section = [e for e in entries if e.kind == kind]
        out += [f"## {SECTIONS[kind]}", ""]
        if not section:
            out += ["(none yet)", ""]
            continue
        for entry in section:
            out.append(render_entry(entry, entry.rank))
    return "\n".join(out).rstrip() + "\n"
