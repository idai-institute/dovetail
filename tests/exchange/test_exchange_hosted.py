import argparse
import asyncio
from pathlib import Path

import pytest
import uvicorn
from exchange_helpers import EXECUTOR, package, spec_source

from pxc.core.auth import TokenStore
from pxc.core.db import Database
from pxc.core.mcp_client import McpClient, ToolCallError
from pxc.exchange import cli
from pxc.exchange.server import build_server, standalone_app


async def test_hosted_negotiation_over_http(db_path: Path, clock, unused_tcp_port: int):
    ex = build_server(db_path, "ex_http", clock)
    tokens = {agent: ex.tokens.issue(agent) for agent in ("alice", "bob", "exe")}
    server = uvicorn.Server(uvicorn.Config(standalone_app(ex), host="127.0.0.1", port=unused_tcp_port,
                                           log_level="warning"))
    task = asyncio.create_task(server.serve())
    try:
        while not server.started:
            await asyncio.sleep(0.05)
        url = f"http://127.0.0.1:{unused_tcp_port}/exchange/mcp"
        async with (McpClient(url, token=tokens["alice"]) as alice,
                    McpClient(url, token=tokens["bob"]) as bob,
                    McpClient(url, token=tokens["exe"]) as exe):
            assert await bob.call("whoami") == {"agent_id": "bob", "exchange_id": "ex_http"}
            neg_id = (await alice.call("pose_problem", provider="bob", title="t", english="e",
                                       spec_source=spec_source()))["neg_id"]
            seen = await bob.call("wait_events", after=0, timeout_s=5)
            assert [e["kind"] for e in seen["events"]] == ["posed"]
            waiting = asyncio.create_task(alice.call("wait_events", after=seen["last_event_id"],
                                                     timeout_s=20))
            await asyncio.sleep(0.2)
            proposed = await bob.call("propose", neg_id=neg_id, package=package(), executor=EXECUTOR)
            woke = await asyncio.wait_for(waiting, 5)
            assert woke["events"][0]["data"]["package_sha256"] == proposed["package_sha256"]
            with pytest.raises(ToolCallError, match="provider cannot accept"):
                await bob.call("accept", neg_id=neg_id, round=1, package_sha256=proposed["package_sha256"])
            await alice.call("accept", neg_id=neg_id, round=1, package_sha256=proposed["package_sha256"])
            fetched = await exe.call("fetch_package", neg_id=neg_id)
            assert fetched["package_sha256"] == proposed["package_sha256"]
            opened = await exe.call("open_run", neg_id=neg_id, requested_by="alice")
            await exe.call("report_run", neg_id=neg_id, run=opened["run"], status="executing", summary="go")
            done = await exe.call("report_run", neg_id=neg_id, run=opened["run"], status="completed", summary="ok")
            assert done["status"] == "completed"
        async with McpClient(url, token="pxc_wrong") as nobody:
            with pytest.raises(ToolCallError, match="unauthenticated"):
                await nobody.call("whoami")
        async with McpClient(url) as anonymous:
            with pytest.raises(ToolCallError, match="unauthenticated"):
                await anonymous.call("list_negotiations")
    finally:
        server.should_exit = True
        await task


def test_cli_add_agent(tmp_path: Path, capsys):
    parser = argparse.ArgumentParser(prog="pxc")
    cli.register(parser.add_subparsers(dest="command", required=True))
    db = tmp_path / "ex.db"
    args = parser.parse_args(["exchange", "add-agent", "--db", str(db), "--agent-id", "alice"])
    assert args.func(args) == 0
    token = capsys.readouterr().out.strip()
    args = parser.parse_args(["exchange", "add-agent", "--db", str(db), "--agent-id", "bob",
                              "--token", "pxc_fixed"])
    args.func(args)
    assert capsys.readouterr().out.strip() == "pxc_fixed"
    store = TokenStore(Database(db))
    assert store.lookup(token) == "alice" and store.lookup("pxc_fixed") == "bob"
    args = parser.parse_args(["exchange", "serve", "--db", str(db), "--exchange-id", "ex1",
                              "--port", "8123"])
    assert args.func is cli.serve_exchange and args.port == 8123 and args.host == "127.0.0.1"
    ex = build_server(db, "ex1")
    assert ex.tokens.lookup(token) == "alice"
