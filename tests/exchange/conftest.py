from pathlib import Path

import pytest
from exchange_helpers import Flow

from pxc.core.clock import FakeClock
from pxc.exchange.server import ExchangeServer, build_server
from pxc.exchange.settings import ExchangeSettings


@pytest.fixture
def clock() -> FakeClock:
    return FakeClock()


@pytest.fixture
def settings() -> ExchangeSettings:
    return ExchangeSettings()


@pytest.fixture
def db_path(tmp_path: Path) -> Path:
    return tmp_path / "exchange.db"


@pytest.fixture
def ex(db_path: Path, clock: FakeClock, settings: ExchangeSettings) -> ExchangeServer:
    return build_server(db_path, "ex_test", clock, settings)


@pytest.fixture
def flow(ex: ExchangeServer, clock: FakeClock) -> Flow:
    return Flow(ex, clock)
