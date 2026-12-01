import asyncio
import os
import socket
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest


def pytest_configure(config):
    config.addinivalue_line("markers", "lean: runs real Lean through the resource limiter (serial, slow)")
    config.addinivalue_line("markers", "live: calls a real model API")
    config.addinivalue_line("markers", "e2e: drives a page in headless Chromium (Playwright)")


def pytest_collection_modifyitems(config, items):
    """Browser tests run only with -m e2e (or PXC_E2E_TESTS=1): they need `uv sync --group e2e` and a Chromium."""
    if "e2e" in (config.getoption("-m") or "") or os.environ.get("PXC_E2E_TESTS") == "1":
        return
    skip = pytest.mark.skip(reason="browser test: run with -m e2e or PXC_E2E_TESTS=1")
    for item in items:
        if item.get_closest_marker("e2e") is not None:
            item.add_marker(skip)


@pytest.fixture(autouse=True)
def no_local_codex_login(monkeypatch):
    """Never seed test CODEX_HOMEs from the developer's own Codex login."""
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", "")


@pytest.fixture
def unused_tcp_port() -> int:
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


def scripted_run(tmp_path_factory: pytest.TempPathFactory, scenario: str) -> tuple[Path, dict[str, Any]]:
    """One scripted demo (fake Lean) under `<root>/demo/<scenario>`: (root, evidence)."""
    from pxc.host.demo import run_scenario
    root = tmp_path_factory.mktemp("runs")
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("PXC_LOG_LEVEL", "WARNING")
        patch.setenv("PXC_GATEWAY_IN_PROCESS", "1")
        with ThreadPoolExecutor(1) as pool:
            evidence = pool.submit(asyncio.run, run_scenario(scenario, root / "demo" / scenario, lean="fake",
                                                             timeout_s=120, verbose=False)).result()
    return root, evidence


@pytest.fixture(scope="session")
def counter_run(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, dict[str, Any]]:
    """The `counter` demo, shared by the demo test and the viewer tests (which only read it)."""
    return scripted_run(tmp_path_factory, "counter")


@pytest.fixture(scope="session")
def combinatorial_run(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, dict[str, Any]]:
    """The `combinatorial` demo (lean2exec's combinatorial auction), for the viewer tests."""
    return scripted_run(tmp_path_factory, "combinatorial")
