import json
import sqlite3
from pathlib import Path
from typing import Any

import pytest
from gateway_fakes import Connector
from mcp.server.mcpserver import MCPServer

from pxc.core.clock import FakeClock
from pxc.core.config import PROJECT_ROOT, AgentConfig, BackendConfig, ExchangeEndpoint
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.nolean import NoLeanToolkit
from pxc.core.mcp_client import McpClient
from pxc.core.models import ExecutorRef, Policy
from pxc.exchange.server import build_server
from pxc.gateway.server import Gateway

EXEC = ExecutorRef(executor_id="exec1", url="http://127.0.0.1:9/executor/mcp")
CATALOG = PROJECT_ROOT / "library" / "catalog"
SURVEY = "survey/randomized-response"


def spec_text(module: str, extra: str = "") -> str:
    return (f"import Dovetail.Verification\n\nnamespace {module}\n"
            f"def specification : Nat := 1 {extra}\nend {module}\n")


def candidate_text(module: str, extra: str = "") -> str:
    return (f"namespace {module}\ndef bundle : Nat := 1\n"
            f"theorem certificate : True := trivial {extra}\nend {module}\n")


async def call(gw: Gateway, tool: str, **arguments: Any) -> Any:
    async with McpClient(gw.mcp) as client:
        return await client.call(tool, **arguments)


class World:
    """Shared Dovetail tree (FakeLeanToolkit), real exchanges, library, and party gateways."""

    def __init__(self, tmp_path: Path):
        self.tmp = tmp_path
        self.clock = FakeClock()
        self.lean = FakeLeanToolkit(tmp_path / "dovetail", self.clock)
        self.servers: dict[str, MCPServer] = {}
        self._library: MCPServer | None = None

    def exchange(self, exchange_id: str) -> MCPServer:
        if exchange_id not in self.servers:
            self.servers[exchange_id] = build_server(self.tmp / f"{exchange_id}.db", exchange_id, self.clock).mcp
        return self.servers[exchange_id]

    def tamper(self, exchange_id: str, sql: str, *params: Any) -> None:
        """Play a malicious exchange: rewrite its database behind the protocol's back."""
        with sqlite3.connect(self.tmp / f"{exchange_id}.db") as db:
            db.execute(sql, params)

    def tamper_package(self, exchange_id: str, sha256: str, path: str, text: str) -> None:
        with sqlite3.connect(self.tmp / f"{exchange_id}.db") as db:
            body = json.loads(db.execute("SELECT body FROM packages WHERE sha256 = ?", (sha256,)).fetchone()[0])
            body["files"][path] = text
            db.execute("UPDATE packages SET body = ? WHERE sha256 = ?", (json.dumps(body), sha256))

    @property
    def library(self) -> MCPServer:
        if self._library is None:
            library = pytest.importorskip("pxc.library.server")
            self._library = library.build_server(CATALOG)
        return self._library

    def party(self, agent: str, role: str, exchanges: tuple[str, ...] = ("ex_a",), library: bool = False,
              catalog: bool = False, backends: dict[str, BackendConfig] | None = None, lean: str = "local",
              **policy: Any) -> Gateway:
        for exchange_id in exchanges:
            self.exchange(exchange_id)
        config = AgentConfig(
            agent_id=agent, role=role, state_dir=self.tmp / "state" / agent,
            policy=Policy(agent_id=agent, **({"trusted_executors": ["exec1"]} | policy)),
            exchanges=[ExchangeEndpoint(exchange_id=e, url=f"http://127.0.0.1:9/{e}", token_env="UNUSED")
                       for e in exchanges],
            executors=[EXEC], backends=backends or {}, lean=lean)
        toolkit = NoLeanToolkit(config.state_dir / "lean") if lean == "none" else self.lean
        return Gateway(config, toolkit, Connector(self.servers, agent), self.library if library else None,
                       self.clock, library_catalog=CATALOG if catalog else None)

    def as_agent(self, exchange_id: str, agent: str) -> Any:
        return Connector(self.servers, agent)(ExchangeEndpoint(exchange_id=exchange_id, url="x", token_env="X"))


@pytest.fixture
def world(tmp_path: Path) -> World:
    return World(tmp_path)
