"""Run the standalone Python mechanism sources (eval/sats/mechanisms/<name>.py): the code an A2A reviewer
reads is exactly the code its executor runs."""
from __future__ import annotations

import runpy
from functools import lru_cache
from pathlib import Path

SOURCES = Path(__file__).resolve().parents[2] / "sats" / "mechanisms"


def source(name: str) -> str:
    return (SOURCES / f"{name}.py").read_text()


@lru_cache(maxsize=None)
def _module(name: str) -> dict:
    return runpy.run_path(str(SOURCES / f"{name}.py"))


def run(name: str, request: dict) -> dict:
    return _module(name)["run"](request)
