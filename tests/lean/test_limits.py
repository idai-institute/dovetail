"""Configurable Lean limits (PXC_LEAN_MEMORY_MIB / _CPU_PERCENT / _THREADS) around Dovetail's limiter."""
from __future__ import annotations

import os
import sys

import pytest

from pxc.lean.runner import LIMITER, LeanLimits, LimitError, limited

VARS = ("PXC_LEAN_MEMORY_MIB", "PXC_LEAN_CPU_PERCENT", "PXC_LEAN_THREADS")


@pytest.fixture(autouse=True)
def _clean_env(monkeypatch):
    for name in VARS:
        monkeypatch.delenv(name, raising=False)


def test_unset_keeps_the_exact_default_argv():
    assert limited(["lake", "build"]) == [sys.executable, LIMITER, "--", "lake", "build"]


def test_explicit_values(monkeypatch):
    monkeypatch.setenv("PXC_LEAN_MEMORY_MIB", "8192")
    monkeypatch.setenv("PXC_LEAN_CPU_PERCENT", "400")
    monkeypatch.setenv("PXC_LEAN_THREADS", "4")
    assert limited(["lake", "build"]) == [
        sys.executable, LIMITER, "--memory-mib", "8192", "--cpu-percent", "400", "--",
        "env", "LEAN_NUM_THREADS=4", "lake", "build"]


def test_all_means_the_whole_machine():
    cores = os.cpu_count() or 1
    limits = LeanLimits.from_env({"PXC_LEAN_MEMORY_MIB": "all", "PXC_LEAN_CPU_PERCENT": "ALL",
                                  "PXC_LEAN_THREADS": "all"})
    assert limits.cpu_percent == 100 * cores
    assert limits.threads == cores
    assert limits.memory_mib is not None and limits.memory_mib > 64


def test_only_memory(monkeypatch):
    monkeypatch.setenv("PXC_LEAN_MEMORY_MIB", "4096")
    assert limited(["lean"]) == [sys.executable, LIMITER, "--memory-mib", "4096", "--", "lean"]


@pytest.mark.parametrize("value", ["0", "-1", "2G", "lots", "1.5"])
def test_invalid_values_fail_closed(value):
    with pytest.raises(LimitError):
        LeanLimits.from_env({"PXC_LEAN_MEMORY_MIB": value})
