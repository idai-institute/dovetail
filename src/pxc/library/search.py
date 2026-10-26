"""Ranked text search over library entries, with filters and snippets."""
from __future__ import annotations

import re
from typing import Any

from .store import Entry

WORD = re.compile(r"[\w.'-]+", re.UNICODE)
# field -> weight; a term found in a heavier field counts more
WEIGHTS = (("title", 6.0), ("id", 4.0), ("lean", 4.0), ("tags", 3.0), ("meaning", 2.0),
           ("boundary", 1.0), ("template", 1.5))
SNIPPET = 160


def _fields(entry: Entry) -> dict[str, str]:
    catalog = entry.catalog_entry
    template = ""
    if catalog is not None:
        template = " ".join([catalog.entry_id, catalog.family, catalog.english, *catalog.properties])
    return {"title": entry.title, "id": entry.id.replace("-", " ") + " " + entry.id,
            "lean": " ".join(d.name + " " + d.name.rsplit(".", 1)[-1] for d in entry.lean),
            "tags": " ".join(entry.tags), "meaning": entry.meaning, "boundary": entry.boundary,
            "template": template}


def snippet(text: str, terms: list[str]) -> str:
    flat = " ".join(text.split())
    if not flat:
        return ""
    lower = flat.lower()
    positions = [lower.find(t) for t in terms if lower.find(t) >= 0]
    start = max(0, min(positions) - SNIPPET // 3) if positions else 0
    piece = flat[start:start + SNIPPET]
    return ("…" if start else "") + piece + ("…" if start + SNIPPET < len(flat) else "")


def matches_filters(entry: Entry, kind: str = "", tags: list[str] | None = None,
                    reviewed: bool | None = None, checked: str = "", family: str = "") -> bool:
    if kind and entry.kind != kind:
        return False
    if tags and not set(tags) <= set(entry.tags):
        return False
    if reviewed is not None and entry.review.human_reviewed != reviewed:
        return False
    if checked and entry.check.status != checked:
        return False
    if family:
        catalog = entry.catalog_entry
        if (catalog.family if catalog is not None else None) != family and family not in entry.tags:
            return False
    return True


def search(entries: list[Entry], query: str = "", *, kind: str = "", tags: list[str] | None = None,
           reviewed: bool | None = None, checked: str = "", family: str = "",
           limit: int | None = None) -> list[dict[str, Any]]:
    """Entries containing every query term (case-insensitive substring) in some field, best first.

    Score = sum over terms of the heaviest field weight it hits, plus bonuses for an exact title,
    for how much of the title the query covers, and (slightly) for ranked entries. An empty query
    lists the filtered entries in order."""
    terms = [t.lower() for t in WORD.findall(query)]
    results: list[tuple[float, int, dict[str, Any]]] = []
    for order, entry in enumerate(entries):
        if not matches_filters(entry, kind, tags, reviewed, checked, family):
            continue
        fields = {name: text.lower() for name, text in _fields(entry).items()}
        score = 0.0
        matched_fields: set[str] = set()
        for term in terms:
            hits = [(weight, name) for name, weight in WEIGHTS if term in fields[name]]
            if not hits:
                break
            weight, name = max(hits)
            score += weight + 0.1 * len(hits)
            matched_fields.update(n for _, n in hits)
        else:
            if terms:
                title = fields["title"]
                phrase = " ".join(terms)
                if phrase == title or phrase.replace(" ", "-") == entry.id:
                    score += 5.0  # exact title or id
                covered = sum(len(t) for t in terms if t in title)
                score += 2.0 * covered / max(len(title), 1)  # prefer short, focused titles
                if entry.rank is not None:
                    score += 0.3 + 0.5 / entry.rank
            source = next((n for n in ("meaning", "boundary", "template") if n in matched_fields), "meaning")
            text = _fields(entry)[source] or entry.meaning
            item = entry.summary() | {"score": round(score, 3), "snippet": snippet(text, terms)}
            results.append((-score, order, item))
    results.sort(key=lambda r: (r[0], r[1]) if terms else (0, r[1]))
    found = [item for _, _, item in results]
    return found[:limit] if limit else found
