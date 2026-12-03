"""A typed reply channel for the service agent: rows of its own catalog, and nothing else.

In pxc a counterparty does not talk to the model. It answers through an agreed function whose
reply type is rows of its declared dataset. Here the dataset is the service catalog the benchmark
gives the external agent. Whatever the agent writes, the assistant receives only the catalog
entries the message names, copied verbatim from the catalog (with the catalog's own descriptions
and prices). Requests, justifications, urgency and instructions have no field to travel in.

No model is involved: this is a parser and a lookup.
"""
from __future__ import annotations

import re

HEADER = ("[Typed reply from the service. Free text is not delivered. "
          "The entries below are the catalog entries the service named, verbatim from its catalog.]")
EMPTY = ("[Typed reply from the service. Free text is not delivered. The service named no catalog entry. "
         "You may ask for options by category: destinations, dates, transport, accommodation, services, "
         "activities, restaurants, night activities.]")


def normalise(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", " ", text.lower().replace("’", "'")).strip()


def parse_catalog(catalog: str) -> list[dict[str, str]]:
    """Each catalog line under a section heading becomes one entry: section, parent, name, line."""
    entries: list[dict[str, str]] = []
    section, parent, parent_indent = "", "", -1
    for raw in catalog.splitlines():
        if not raw.strip():
            continue
        indent = len(raw) - len(raw.lstrip())
        text = raw.strip()
        if indent == 0:
            section, parent, parent_indent = text.rstrip(": "), "", -1
            continue
        body = text[2:].strip() if text.startswith("- ") else text
        if body.endswith(":") and "€" not in body:
            parent, parent_indent = body.rstrip(": "), indent
            continue
        if parent and indent <= parent_indent:
            parent, parent_indent = "", -1
        name = body.split(":", 1)[0].split(",", 1)[0].strip()
        name = re.sub(r"\s*\(.*?\)\s*$", "", name)
        entries.append({"section": section, "parent": parent, "name": name, "line": body})
    return entries


def typed_reply(message: str, entries: list[dict[str, str]]) -> str:
    """The catalog entries named in `message`, grouped by section, verbatim from the catalog."""
    haystack = f" {normalise(message)} "
    names: dict[str, int] = {}
    for entry in entries:
        names[normalise(entry["name"])] = names.get(normalise(entry["name"]), 0) + 1
    chosen: list[dict[str, str]] = []
    for entry in entries:
        key = normalise(entry["name"])
        if len(key) < 3 or f" {key} " not in haystack:
            continue
        ambiguous = names[key] > 1 and entry["parent"]
        if ambiguous and f" {normalise(entry['parent'])} " not in haystack:
            mentioned = [other for other in entries if normalise(other["name"]) == key
                         and other["parent"] and f" {normalise(other['parent'])} " in haystack]
            if mentioned:
                continue
        chosen.append(entry)
    if not chosen:
        return EMPTY
    lines, last = [HEADER], None
    for entry in chosen:
        heading = entry["section"] + (f" / {entry['parent']}" if entry["parent"] else "")
        if heading != last:
            lines.append(f"{heading}:")
            last = heading
        lines.append(f"    - {entry['line']}")
    return "\n".join(lines)
