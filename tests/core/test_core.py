import asyncio
from datetime import UTC, datetime
from pathlib import Path

import pytest
import uvicorn
from mcp.server.mcpserver import MCPServer

from pxc.core import lean_api
from pxc.core.auth import BearerAuthMiddleware, TokenStore, current_agent, require_agent
from pxc.core.backend import TurnRequest, TurnResult, make_backend, register_backend
from pxc.core.clock import FakeClock
from pxc.core.config import BackendConfig, load_env
from pxc.core.db import Database
from pxc.core.digest import digest, new_neg_id
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.hosting import Mounted, build_app
from pxc.core.lean_api import LeanError
from pxc.core.mcp_client import McpClient, ToolCallError
from pxc.core.models import AgentCard, Package, SpecSource


def test_digest_is_canonical_and_model_aware():
    a = {"b": 1, "a": [1, {"y": 2, "x": "é"}]}
    b = {"a": [1, {"x": "é", "y": 2}], "b": 1}
    assert digest(a) == digest(b)
    package = Package(files={"Dovetail/X.lean": "def x := 1"}, manifest={"module": "Dovetail.X"})
    assert digest(package) == digest(package.model_dump(mode="json"))


def test_models_validate_agent_ids():
    AgentCard(agent_id="alice_1")
    for bad in ("Alice", "def", "end"):
        with pytest.raises(ValueError):
            AgentCard(agent_id=bad)


def test_module_naming():
    neg = "ng_0123456789ab"
    assert lean_api.spec_module("alice", neg, 2) == "Dovetail.Exchange.Requests.alice.N0123456789abV2"
    assert lean_api.module_path("Dovetail.A.B") == "Dovetail/A/B.lean"
    assert new_neg_id().startswith("ng_") and len(new_neg_id()) == 15


def test_database_migrations_are_incremental(tmp_path: Path):
    path = tmp_path / "x.db"
    db = Database(path, ["CREATE TABLE a (x INTEGER)"])
    db.execute("INSERT INTO a VALUES (1)")
    db.close()
    db = Database(path, ["CREATE TABLE a (x INTEGER)", "CREATE TABLE b (y TEXT); CREATE INDEX bi ON b(y)"])
    assert db.one("SELECT x FROM a")["x"] == 1
    assert db.one("PRAGMA user_version")[0] == 2
    with pytest.raises(RuntimeError):
        with db.transaction() as conn:
            conn.execute("INSERT INTO a VALUES (2)")
            raise RuntimeError
    assert len(db.all("SELECT * FROM a")) == 1


def test_fake_clock():
    clock = FakeClock(datetime(2026, 1, 1, tzinfo=UTC))
    assert clock.advance(days=4).day == 5


def test_fake_lean_toolkit_enforces_area(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    ok = "Dovetail/Exchange/Candidates/bob/N0123456789abR1.lean"
    lean.materialize("bob", "Candidates", {ok: "theorem t : True := trivial"})
    assert lean.compile("Dovetail.Exchange.Candidates.bob.N0123456789abR1").ok
    for bad in ("Dovetail/Exchange/Candidates/alice/X.lean", "Dovetail/Core.lean",
                "Dovetail/Exchange/Candidates/bob/../../Core.lean", "Dovetail/Exchange/Candidates/bob/x.py"):
        with pytest.raises(LeanError):
            lean.materialize("bob", "Candidates", {bad: ""})


def test_load_env_does_not_override(tmp_path: Path, monkeypatch):
    env = tmp_path / ".env"
    env.write_text("PXC_T1=a\nexport PXC_T2='b'\n# c\n")
    monkeypatch.setenv("PXC_T1", "keep")
    monkeypatch.delenv("PXC_T2", raising=False)
    load_env(env)
    import os
    assert os.environ["PXC_T1"] == "keep" and os.environ["PXC_T2"] == "b"


def test_backend_registry():
    @register_backend("echo-test")
    class Echo:
        name = "echo-test"

        def __init__(self, config):
            self.config = config

        async def run_turn(self, request: TurnRequest) -> TurnResult:
            return TurnResult(ok=True, session_id="s1", final_text=request.prompt)

    backend = make_backend(BackendConfig(kind="echo-test"))
    result = asyncio.run(backend.run_turn(TurnRequest(role="r", session_key="k", prompt="hi",
                                                       workspace=Path("."))))
    assert result.final_text == "hi"
    with pytest.raises(KeyError):
        make_backend(BackendConfig(kind="nope"))


def _demo_server() -> MCPServer:
    server = MCPServer("demo")

    @server.tool()
    async def who() -> dict:
        return {"agent": require_agent()}

    @server.tool()
    async def spec_digest(spec_source: SpecSource) -> dict:
        return {"sha": digest(spec_source)}

    return server


async def test_in_process_client_and_errors():
    server = _demo_server()
    async with McpClient(server) as client:
        with pytest.raises(ToolCallError):
            await client.call("who")
        token = current_agent.set("alice")
        try:
            assert await client.call("who") == {"agent": "alice"}
        finally:
            current_agent.reset(token)
        source = SpecSource(module="Dovetail.M", declaration="Dovetail.M.s", files={"a.lean": "x"})
        got = await client.call("spec_digest", spec_source=source.model_dump(mode="json"))
        assert got == {"sha": digest(source)}


async def test_hosted_bearer_auth(tmp_path: Path, unused_tcp_port: int):
    tokens = TokenStore(Database(tmp_path / "t.db"))
    secret = tokens.issue("bob")
    app = build_app([Mounted("/demo", _demo_server(), wrap=lambda a: BearerAuthMiddleware(a, tokens))])
    server = uvicorn.Server(uvicorn.Config(app, host="127.0.0.1", port=unused_tcp_port, log_level="warning"))
    task = asyncio.create_task(server.serve())
    try:
        while not server.started:
            await asyncio.sleep(0.05)
        url = f"http://127.0.0.1:{unused_tcp_port}/demo/mcp"
        async with McpClient(url, token=secret) as client:
            assert await client.call("who") == {"agent": "bob"}
        async with McpClient(url, token="wrong") as client:
            with pytest.raises(ToolCallError):
                await client.call("who")
    finally:
        server.should_exit = True
        await task


def test_load_env_opt_out(tmp_path: Path, monkeypatch):
    env = tmp_path / ".env"
    env.write_text("PXC_T3=secret\n")
    monkeypatch.delenv("PXC_T3", raising=False)
    monkeypatch.setenv("PXC_NO_DOTENV", "1")
    assert load_env(env) == {}
    import os
    assert "PXC_T3" not in os.environ
