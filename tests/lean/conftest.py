"""Lean tests: fast unit tests always run; `@pytest.mark.lean` tests run real Lean serially
through the limiter and only when asked for (`-m lean` or PXC_LEAN_TESTS=1) and the workspace
has been set up with `pxc setup-dovetail`."""
import os

import pytest

from pxc.core.config import dovetail_workspace


def _lean_requested(config) -> bool:
    return "lean" in (config.getoption("-m") or "") or os.environ.get("PXC_LEAN_TESTS") == "1"


def pytest_collection_modifyitems(config, items):
    ready = (dovetail_workspace() / ".lake" / "build" / "bin" / "dovetail-audit").is_file()
    for item in items:
        if item.get_closest_marker("lean") is None:
            continue
        if not _lean_requested(config):
            item.add_marker(pytest.mark.skip(reason="real Lean: run with -m lean or PXC_LEAN_TESTS=1"))
        elif not ready:
            item.add_marker(pytest.mark.skip(reason="workspace missing: run `pxc setup-dovetail`"))
