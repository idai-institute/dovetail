"""A light, static index of a Lean file's declarations and namespaces (no Lean needed).

Used to resolve the short names the ranked doc links (`Properties.Safety`, `Interface`) to full
Lean names, and to check that a contributed module declares the names its entry claims. It is a
heuristic over `namespace`/`section`/`end` and declaration keywords; the machine check (`#print
axioms` in real Lean) is what decides whether a name exists.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

MODIFIERS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
ATTRS = r"(?:@\[[^\]]*\]\s*)*"
IDENT = r"[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?À-ɏͰ-Ͽ]*"
DOTTED = rf"{IDENT}(?:\.{IDENT})*"
DECL = re.compile(rf"^\s*{ATTRS}{MODIFIERS}(?:class\s+inductive|def|theorem|lemma|abbrev|structure|class|"
                  rf"inductive|instance|opaque|axiom)\s+(?:\([^)]*\)\s*)?({DOTTED})")
NAMESPACE = re.compile(rf"^\s*namespace\s+({DOTTED})\s*$")
SECTION = re.compile(rf"^\s*(?:noncomputable\s+)?section(?:\s+({DOTTED}))?\s*$")
END = re.compile(rf"^\s*end(?:\s+({DOTTED}))?\s*$")
COMMENT_BLOCK = re.compile(r"/-.*?-/", re.DOTALL)
COMMENT_LINE = re.compile(r"--.*$", re.MULTILINE)


@dataclass
class LeanIndex:
    module_path: str  # Dovetail/X/Y.lean
    declarations: set[str] = field(default_factory=set)
    namespaces: set[str] = field(default_factory=set)

    @property
    def module(self) -> str:
        return self.module_path.removesuffix(".lean").replace("/", ".")

    def resolve(self, short: str) -> tuple[str, str] | None:
        """(full name, kind) for a name written relative to `Dovetail` or to any open namespace.

        Exact `short` or `Dovetail.short` wins; otherwise the unique (shortest) declaration ending
        in `.short`; then namespaces the same way; `None` when nothing matches."""
        for pool, kind in ((self.declarations, "declaration"), (self.namespaces, "namespace")):
            for candidate in (short, f"Dovetail.{short}"):
                if candidate in pool:
                    return candidate, kind
            matches = sorted((name for name in pool if name.endswith("." + short)), key=len)
            if matches:
                return matches[0], kind
        return None


def strip_comments(text: str) -> str:
    return COMMENT_LINE.sub("", COMMENT_BLOCK.sub("", text))


def index_text(text: str, module_path: str) -> LeanIndex:
    index = LeanIndex(module_path)
    stack: list[tuple[str, str]] = []  # ("namespace"|"section", name)
    for line in strip_comments(text).splitlines():
        if m := NAMESPACE.match(line):
            stack.append(("namespace", m.group(1)))
            index.namespaces.add(_current(stack))
            continue
        if m := SECTION.match(line):
            stack.append(("section", m.group(1) or ""))
            continue
        if m := END.match(line):
            if stack:
                stack.pop()
            continue
        if m := DECL.match(line):
            prefix = _current(stack)
            name = m.group(1)
            full = f"{prefix}.{name}" if prefix else name
            index.declarations.add(full.removeprefix("_root_."))
    return index


def _current(stack: list[tuple[str, str]]) -> str:
    return ".".join(name for kind, name in stack if kind == "namespace")


def index_file(root: Path, module_path: str) -> LeanIndex | None:
    path = root / module_path
    if not path.is_file():
        return None
    return index_text(path.read_text(errors="replace"), module_path)


def module_name(module_path: str) -> str:
    return module_path.removesuffix(".lean").replace("/", ".")


def module_file(module: str) -> str:
    return module.replace(".", "/") + ".lean"
