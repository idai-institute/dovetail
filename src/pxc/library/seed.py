"""Seed entries from Dovetail's ranked doc and from the request-template catalog.

`docs/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md` has three sections ("Top 20 general properties",
"Top 10 individual proofs", "Top 10 reusable primitives") of `### N. Title` entries. For each we
keep the title, rank, the meaning (markdown with TeX), the boundary (proofs) and the Lean names.
Lean names come from the backtick link texts (`[`Properties.Safety`](../Dovetail/Properties/Trace.lean)`)
and the `**Theorem:**` links; modules come from the link targets. Short names are resolved to full
names with a static index of the target file (`leanindex`); a bare backtick name elsewhere in the
entry is added when it resolves in one of the entry's linked files. Seeds start
`check.status = "unchecked"` and `review.human_reviewed = false`.
"""
from __future__ import annotations

import re
from pathlib import Path

from .catalog import load_catalog
from .leanindex import LeanIndex, index_file, module_name
from .store import Entry, LeanDecl, from_catalog

RANKED_DOC = "docs/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md"
SECTION_KINDS = (("general properties", "property"), ("individual proofs", "proof"),
                 ("reusable primitives", "primitive"))
HEADING = re.compile(r"^### (\d+)\. (.+?)\s*$")
LINK = re.compile(r"\[([^\]]*)\]\((?:\.\./)?(Dovetail/[^)\s]+\.lean)\)")
BACKTICK = re.compile(r"`([^`\s]+)`")
LABEL = re.compile(r"^\*\*(Meaning|Theorem|Boundary)[.:]?\*\*:?\s*", re.MULTILINE)
SLUG_DROP = re.compile(r"[^a-z0-9]+")
TAG_WORDS: dict[str, tuple[str, ...]] = {
    "safety": ("safety", "invariant"), "liveness": ("liveness", "eventually", "termination", "response"),
    "consensus": ("consensus", "agreement", "quorum", "committee", "finality"),
    "broadcast": ("broadcast",), "privacy": ("privacy", "confidential"),
    "game-theory": ("incentive", "nash", "coalition", "strategy", "rational", "welfare", "mechanism"),
    "auction": ("auction",), "bitcoin": ("bitcoin",),
    "finance": ("stablecoin", "collateral", "budget", "solvency", "settlement", "payment"),
    "byzantine": ("byzantine",), "refinement": ("refinement", "realization"),
    "probability": ("probabilit", "measure", "pmf"),
    "security": ("authentication", "replay", "integrity", "fabrication"),
    "fairness": ("fairness", "fair "), "resources": ("resource", "complexity", "asymptotic"),
    "concurrency": ("concurrent", "channel", "asynchronous"),
    "verification": ("certificate", "bundle", "audit", "kernel"),
}


def slugify(title: str) -> str:
    return SLUG_DROP.sub("-", title.lower()).strip("-")[:80].strip("-")


def tags_for(text: str) -> list[str]:
    lower = text.lower()
    return sorted(tag for tag, words in TAG_WORDS.items() if any(w in lower for w in words))


class Resolver:
    """Resolves names against static indices of the Dovetail tree, caching per file."""

    def __init__(self, root: Path):
        self.root = Path(root)
        self._cache: dict[str, LeanIndex | None] = {}

    def index(self, module_path: str) -> LeanIndex | None:
        if module_path not in self._cache:
            self._cache[module_path] = index_file(self.root, module_path)
        return self._cache[module_path]

    def linked(self, text: str, module_path: str) -> LeanDecl:
        index = self.index(module_path)
        hit = index.resolve(text) if index is not None else None
        if hit is not None:
            return LeanDecl(name=hit[0], module=module_path, kind=hit[1])  # type: ignore[arg-type]
        stem = module_path.removesuffix(".lean").rsplit("/", 1)[-1]
        if text.rsplit(".", 1)[-1] == stem:  # the link names the module itself
            return LeanDecl(name=module_name(module_path), module=module_path, kind="module")
        name = text if text.startswith("Dovetail.") else f"Dovetail.{text}"
        return LeanDecl(name=name, module=module_path)  # unresolved: the machine check decides

    def bare(self, text: str, modules: list[str]) -> LeanDecl | None:
        for module_path in modules:
            index = self.index(module_path)
            hit = index.resolve(text) if index is not None else None
            if hit is not None and hit[1] == "declaration":
                return LeanDecl(name=hit[0], module=module_path)
        return None


def lean_names(body: str, resolver: Resolver) -> list[LeanDecl]:
    decls: list[LeanDecl] = []
    modules: list[str] = []
    linked_spans = []
    for match in LINK.finditer(body):
        linked_spans.append(match.span())
        module_path = match.group(2)
        modules.append(module_path)
        for text in BACKTICK.findall(match.group(1)):
            decls.append(resolver.linked(text, module_path))
    rest = "".join(ch if not any(a <= i < b for a, b in linked_spans) else " " for i, ch in enumerate(body))
    for text in BACKTICK.findall(rest):
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", text) and (decl := resolver.bare(text, modules)):
            decls.append(decl)
    unique: dict[str, LeanDecl] = {}
    for decl in decls:
        unique.setdefault(decl.name, decl)
    return list(unique.values())


def _split_labels(body: str) -> dict[str, str]:
    """Split an entry body on **Meaning.** / **Theorem:** / **Boundary:** labels."""
    parts: dict[str, str] = {}
    marks = list(LABEL.finditer(body))
    head = body[:marks[0].start()] if marks else body
    if head.strip():
        parts["intro"] = head.strip()
    for i, mark in enumerate(marks):
        end = marks[i + 1].start() if i + 1 < len(marks) else len(body)
        parts[mark.group(1).lower()] = body[mark.end():end].strip()
    return parts


def parse_ranked(text: str, dovetail_root: Path) -> list[Entry]:
    resolver = Resolver(dovetail_root)
    entries: list[Entry] = []
    kind: str | None = None
    current: tuple[int, str] | None = None
    body: list[str] = []

    def flush() -> None:
        if kind is None or current is None:
            return
        rank, title = current
        raw = "\n".join(body).strip()
        parts = _split_labels(raw)
        if kind == "proof":
            theorem = parts.get("theorem", "")
            # the first paragraph after **Theorem:** is the link; the rest is the meaning
            link, _, meaning = theorem.partition("\n\n")
            meaning = meaning.strip() or link
        else:
            link = ""
            meaning = parts.get("meaning") or parts.get("intro") or raw
            if "meaning" in parts and "intro" in parts:
                meaning = parts["intro"] + "\n\n" + meaning
        boundary = parts.get("boundary", "")
        decls = lean_names(link + "\n" + raw, resolver)
        entries.append(Entry(id=slugify(title), kind=kind, title=title, rank=rank,  # type: ignore[arg-type]
                             meaning=meaning, lean=decls, boundary=boundary,
                             tags=tags_for(title + " " + meaning), source="dovetail"))

    for line in text.splitlines():
        if line.startswith("## "):
            flush()
            current, body = None, []
            heading = line[3:].lower()
            kind = next((k for words, k in SECTION_KINDS if words in heading), None)
            continue
        if kind is not None and (m := HEADING.match(line)):
            flush()
            current, body = (int(m.group(1)), m.group(2)), []
            continue
        if current is not None:
            body.append(line)
    flush()
    link_related(entries)
    return entries


def link_related(entries: list[Entry], limit: int = 5) -> None:
    """Entries sharing a Lean name are related (both ways)."""
    names = {e.id: {d.name for d in e.lean if d.kind == "declaration"} for e in entries}
    for entry in entries:
        related = [o.id for o in entries if o.id != entry.id and names[entry.id] & names[o.id]]
        entry.related = sorted(set(entry.related) | set(related[:limit]))


def seed_entries(dovetail_root: Path, catalog_dir: Path) -> list[Entry]:
    """The ranked-doc entries plus one template entry per catalog file."""
    ranked = parse_ranked((Path(dovetail_root) / RANKED_DOC).read_text(), Path(dovetail_root))
    templates = [from_catalog(c) for c in load_catalog(catalog_dir).values()]
    by_name: dict[str, list[str]] = {}
    for entry in ranked:
        for decl in entry.lean:
            by_name.setdefault(decl.name, []).append(entry.id)
    ranked_by_id = {e.id: e for e in ranked}
    for template in templates:
        template.related = sorted({i for d in template.lean for i in by_name.get(d.name, [])})[:5]
        for other in template.related:
            ranked_by_id[other].related = sorted(set(ranked_by_id[other].related) | {template.id})
    ids = [e.id for e in ranked + templates]
    duplicates = {i for i in ids if ids.count(i) > 1}
    if duplicates:
        raise ValueError(f"seed ids collide: {sorted(duplicates)}")
    return ranked + templates
