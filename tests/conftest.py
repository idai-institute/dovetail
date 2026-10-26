import socket

import pytest


def pytest_configure(config):
    config.addinivalue_line("markers", "lean: runs real Lean through the resource limiter (serial, slow)")
    config.addinivalue_line("markers", "live: calls a real model API")


@pytest.fixture
def unused_tcp_port() -> int:
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]
