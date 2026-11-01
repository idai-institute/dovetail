"""Highlight ``lean`` code fences with the Lean 4 lexer.

Pygments maps the ``lean`` alias to its Lean 3 lexer. The documentation keeps the
GitHub-friendly ``lean`` tag; the site renders those fences as ``lean4``.
"""
from __future__ import annotations

import re

LEAN_FENCE = re.compile(r'^(?P<open>[ \t]*(?:`{3,}|~{3,})[ \t]*)lean(?=[ \t]*$|[ \t]+[{.])', re.M)


def rewrite(markdown: str) -> str:
    return LEAN_FENCE.sub(r'\g<open>lean4', markdown)


def on_page_markdown(markdown, page, config, files):
    return rewrite(markdown)
