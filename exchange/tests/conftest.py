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


@pytest.fixture(scope="session")
def counter_run(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, dict[str, Any]]:
    """One scripted `counter` demo (fake Lean) under `<root>/demo/counter`, shared by the demo test
    and the viewer tests (which only read it): (root, evidence)."""
    from pxc.host.demo import run_scenario
    root = tmp_path_factory.mktemp("runs")
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("PXC_LOG_LEVEL", "WARNING")
        patch.setenv("PXC_GATEWAY_IN_PROCESS", "1")
        with ThreadPoolExecutor(1) as pool:
            evidence = pool.submit(asyncio.run, run_scenario("counter", root / "demo" / "counter", lean="fake",
                                                             timeout_s=120, verbose=False)).result()
    return root, evidence
