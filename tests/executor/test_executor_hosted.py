import asyncio
from pathlib import Path

import pytest
import uvicorn

from executor_helpers import CLIENT, DATASET, EXECUTOR_ID, NEG, PROVIDER, FakeExchange, ScriptedLean, projection
from pxc.cli import build_parser, main
from pxc.core.auth import BearerAuthMiddleware, TokenStore
from pxc.core.config import ExchangeEndpoint
from pxc.core.db import Database
from pxc.core.hosting import Mounted, build_app
from pxc.core.mcp_client import McpClient, ToolCallError
from pxc.core.models import State
from pxc.executor import ExchangeRegistry, McpExchangeReader, build_server, parse_exchange_spec


async def test_hosted_executor_over_http_with_bearer_tokens(tmp_path: Path, unused_tcp_port: int,
                                                            exchange: FakeExchange, lean: ScriptedLean):
    base = f"http://127.0.0.1:{unused_tcp_port}"
    exchange_url = f"{base}/exchange/mcp"
    exchange_tokens = TokenStore(Database(tmp_path / "exchange.db"))
    exec_on_exchange = exchange_tokens.issue(EXECUTOR_ID)  # what `pxc exchange add-agent exec_one` prints
    registry = ExchangeRegistry.from_specs([f"{exchange_url}=PXC_TEST_EXEC_TOKEN"],
                                           environ={"PXC_TEST_EXEC_TOKEN": exec_on_exchange})
    executor = build_server(tmp_path / "executor.db", registry, lean, None, EXECUTOR_ID)
    alice, bob = executor.tokens.issue(CLIENT), executor.tokens.issue(PROVIDER)

    app = build_app([Mounted("/exchange", exchange.as_mcp(),
                             wrap=lambda a: BearerAuthMiddleware(a, exchange_tokens)),
                     executor.mounted("/executor")], background=[executor.resume])
    server = uvicorn.Server(uvicorn.Config(app, host="127.0.0.1", port=unused_tcp_port, log_level="warning"))
    task = asyncio.create_task(server.serve())
    try:
        while not server.started:
            await asyncio.sleep(0.05)
        url = f"{base}/executor/mcp"
        async with McpClient(url, token=alice) as a, McpClient(url, token=bob) as b:
            assert sorted(await a.tool_names()) == ["get_output", "open_run", "run_status", "submit_input"]
            opened = await a.call("open_run", exchange_url=exchange_url, neg_id=NEG)
            assert opened["inputs"] == {"dataset": "provider", "queries": "client"}
            await a.call("submit_input", neg_id=NEG, slot="queries", payload=["name"])
            with pytest.raises(ToolCallError, match="belongs to the client"):
                await b.call("submit_input", neg_id=NEG, slot="queries", payload=["salary"])
            await b.call("submit_input", neg_id=NEG, slot="dataset", payload=DATASET)
            status: dict = {}
            for _ in range(200):
                status = await b.call("run_status", neg_id=NEG)
                if status["status"] in ("completed", "failed"):
                    break
                await asyncio.sleep(0.02)
            assert status["status"] == "completed", status
            expected = projection({"dataset": DATASET, "queries": ["name"]})
            assert await a.call("get_output", neg_id=NEG) == {"answers": expected["answers"], "count": 2}
            assert await b.call("get_output", neg_id=NEG) == {"audit": expected["audit"], "count": 2}
        await executor.drain()
        assert exchange.statuses() == ["executing", "completed"]
        assert exchange.negotiations[NEG].state == State.COMPLETED

        async with McpClient(url, token="pxc_wrong") as nobody:
            with pytest.raises(ToolCallError, match="unauthenticated"):
                await nobody.call("run_status", neg_id=NEG)
        # the executor's exchange token is only good on the exchange, not as a party token here
        async with McpClient(url, token=exec_on_exchange) as confused:
            with pytest.raises(ToolCallError, match="unauthenticated"):
                await confused.call("get_output", neg_id=NEG)
        # the reader really authenticates as the executor: without the token the exchange refuses
        with pytest.raises(ToolCallError, match="unauthenticated"):
            await McpExchangeReader(exchange_url, None).get_negotiation(NEG)
    finally:
        server.should_exit = True
        await task


def test_exchange_specs_and_registry():
    assert parse_exchange_spec("http://h:1/exchange/mcp/=TOK_X") == ("http://h:1/exchange/mcp", "TOK_X")
    assert parse_exchange_spec("http://h/x?a=b=TOK") == ("http://h/x?a=b", "TOK")
    for bad in ("http://h/x", "http://h/x=", "=TOK", "http://h/x=not-an-env"):
        with pytest.raises(ValueError):
            parse_exchange_spec(bad)
    with pytest.raises(ValueError, match="TOK_MISSING"):
        ExchangeRegistry.from_specs(["http://h/x=TOK_MISSING"], environ={})
    registry = ExchangeRegistry.from_endpoints(
        [ExchangeEndpoint(exchange_id="exchange-x", url="http://h/exchange/mcp", token_env="TOK")],
        environ={"TOK": "pxc_secret"})
    reader = registry.get("http://h/exchange/mcp/")
    assert isinstance(reader, McpExchangeReader) and reader.token == "pxc_secret"
    assert registry.get("http://other/exchange/mcp") is None and registry.urls() == ["http://h/exchange/mcp"]


def test_cli_add_agent_and_serve_arguments(tmp_path: Path, capsys, monkeypatch):
    db = tmp_path / "executor.db"
    assert main(["executor", "add-agent", "--db", str(db), "--agent-id", "alice"]) == 0
    token = capsys.readouterr().out.strip()
    assert TokenStore(Database(db)).lookup(token) == "alice"

    args = build_parser().parse_args(["executor", "serve", "--db", str(db), "--executor-id", "exec_one",
                                      "--port", "8811", "--exchange", "http://h/exchange/mcp=TOK_A",
                                      "--exchange", "http://g/exchange/mcp=TOK_B", "--fake-lean"])
    assert args.exchange == ["http://h/exchange/mcp=TOK_A", "http://g/exchange/mcp=TOK_B"]
    assert args.port == 8811 and args.fake_lean and callable(args.func)
    monkeypatch.delenv("TOK_A", raising=False)
    with pytest.raises(SystemExit, match="TOK_A"):
        args.func(args)
    with pytest.raises(SystemExit, match="--exchange"):
        main(["executor", "serve", "--db", str(db), "--executor-id", "exec_one"])
