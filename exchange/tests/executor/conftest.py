"""Fixtures for the executor tests (helpers live in executor_helpers.py)."""
from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from executor_helpers import EXCHANGE_URL, EXECUTOR_ID, T0, FakeExchange, ScriptedLean, make_package, projection
from pxc.core.clock import FakeClock
from pxc.core.db import Database
from pxc.executor import ExecutorServer, build_server


@pytest.fixture
def exchange() -> FakeExchange:
    ex = FakeExchange()
    ex.add(make_package())
    return ex


@pytest.fixture
def lean(tmp_path: Path) -> ScriptedLean:
    return ScriptedLean(tmp_path / "dovetail", projection)


@pytest.fixture
def clock() -> FakeClock:
    return FakeClock(T0)


@pytest.fixture
def make_executor(tmp_path: Path, exchange: FakeExchange, lean: ScriptedLean, clock: FakeClock):
    def make(db_path: Path | None = None, **kwargs: Any) -> ExecutorServer:
        db = Database(db_path or tmp_path / "executor.db")
        return build_server(db, kwargs.pop("readers", {EXCHANGE_URL: exchange}), kwargs.pop("lean", lean),
                            clock, kwargs.pop("executor_id", EXECUTOR_ID), **kwargs)
    return make


@pytest.fixture
def executor(make_executor) -> ExecutorServer:
    return make_executor()
