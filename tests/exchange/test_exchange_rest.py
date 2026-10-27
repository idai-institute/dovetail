import asyncio
import time
from collections.abc import AsyncIterator
from pathlib import Path
from typing import Any

import httpx2
import pytest
from exchange_helpers import EXECUTOR, Flow, package, spec_source
from fastapi.testclient import TestClient

from pxc.exchange.server import ExchangeServer, build_server, standalone_app
from pxc.exchange.settings import ExchangeSettings

AGENTS = ("alice", "bob", "exe", "eve")


class Rest:
    """Calls the REST twin in-process (same event loop as the MCP in-process client)."""

    def __init__(self, ex: ExchangeServer, http: httpx2.AsyncClient):
        self.http = http
        self.tokens = {agent: ex.tokens.issue(agent) for agent in AGENTS}

    async def __call__(self, agent: str | None, method: str, path: str, status: int = 200,
                       **kwargs: Any) -> Any:
        headers = {"Authorization": f"Bearer {self.tokens[agent]}"} if agent else {}
        response = await self.http.request(method, path, headers=headers, **kwargs)
        assert response.status_code == status, response.text
        return response.json()

    async def pose(self) -> dict[str, Any]:
        body = {"provider": "bob", "title": "Projection", "english": "Only a and b.",
                "spec_source": spec_source()}
        return await self("alice", "POST", "/negotiations", 201, json=body)

    async def propose(self, neg_id: str, tag: str = "r1") -> dict[str, Any]:
        return await self("bob", "POST", f"/negotiations/{neg_id}/proposals", 201,
                          json={"package": package(tag), "executor": EXECUTOR})


@pytest.fixture
async def rest(ex: ExchangeServer) -> AsyncIterator[Rest]:
    async with httpx2.AsyncClient(transport=httpx2.ASGITransport(app=ex.api), base_url="http://ex") as http:
        yield Rest(ex, http)


async def test_auth_is_required(rest: Rest):
    assert (await rest(None, "GET", "/whoami", 401))["detail"].startswith("unauthenticated")
    response = await rest.http.get("/negotiations", headers={"Authorization": "Bearer pxc_wrong"})
    assert response.status_code == 401 and response.headers["www-authenticate"] == "Bearer"
    assert await rest("bob", "GET", "/whoami") == {"agent_id": "bob", "exchange_id": "ex_test"}


async def test_full_lifecycle_over_rest(rest: Rest):
    card = {"agent_id": "bob", "display_name": "Bob", "families": ["data-access"]}
    assert await rest("bob", "PUT", "/providers/bob", json=card) == {"ok": True}
    found = await rest("alice", "GET", "/providers", params={"family": "data-access"})
    assert [c["agent_id"] for c in found["providers"]] == ["bob"]
    assert (await rest("alice", "GET", "/providers/bob"))["display_name"] == "Bob"

    neg = await rest.pose()
    neg_id = neg["neg_id"]
    assert neg["state"] == "posed"
    listed = await rest("bob", "GET", "/negotiations", params={"role": "provider"})
    assert [n["neg_id"] for n in listed["negotiations"]] == [neg_id]
    assert (await rest("bob", "GET", f"/negotiations/{neg_id}/specs"))["version"] == 1

    proposed = await rest.propose(neg_id)
    assert proposed["negotiation"]["round"] == 1
    fetched = await rest("alice", "GET", f"/negotiations/{neg_id}/packages")
    assert fetched["package_sha256"] == proposed["package_sha256"]
    message = await rest("alice", "POST", f"/negotiations/{neg_id}/messages", 201, json={"text": "hi"})
    assert message["sender"] == "alice"

    review = await rest("alice", "POST", f"/negotiations/{neg_id}/reviews", 201, json={"summary": "look"})
    assert (await rest("alice", "GET", f"/negotiations/{neg_id}"))["state"] == "reviewing"
    decided = await rest("alice", "POST", f"/negotiations/{neg_id}/reviews/{review['review_id']}/decision",
                         json={"decision": "approved"})
    assert decided["status"] == "approved"

    countered = await rest("alice", "POST", f"/negotiations/{neg_id}/counter",
                           json={"english": "also c", "spec_source": spec_source("v2")})
    assert countered["state"] == "countered" and countered["spec_version"] == 2
    assert (await rest("bob", "GET", f"/negotiations/{neg_id}/specs/1"))["source"]["files"] == spec_source()["files"]
    second = await rest.propose(neg_id, "r2")
    assert (await rest("bob", "GET", f"/negotiations/{neg_id}/packages/1"))["round"] == 1
    accepted = await rest("alice", "POST", f"/negotiations/{neg_id}/accept",
                          json={"round": 2, "package_sha256": second["package_sha256"]})
    assert accepted["agreement"]["package_sha256"] == second["package_sha256"]

    assert (await rest("exe", "GET", f"/negotiations/{neg_id}/packages"))["round"] == 2
    opened = await rest("exe", "POST", f"/negotiations/{neg_id}/runs", 201, json={"requested_by": "alice"})
    for status in ("executing", "completed"):
        done = await rest("exe", "POST", f"/negotiations/{neg_id}/runs/{opened['run']}",
                          json={"status": status, "summary": "ok"})
    assert done["status"] == "completed"
    closed = await rest("alice", "POST", f"/negotiations/{neg_id}/close", json={"reason": "done"})
    assert closed["state"] == "closed" and closed["runs"][0]["status"] == "completed"
    page = await rest("bob", "GET", "/events", params={"timeout_s": 0})
    assert [e["kind"] for e in page["events"]] == [
        "posed", "proposed", "message", "review_requested", "review_decided", "countered", "proposed",
        "accepted", "run_opened", "run_started", "run_completed", "closed"]
    assert page["last_event_id"] == page["events"][-1]["event_id"]


async def test_withdraw_and_decline(rest: Rest):
    first, second = (await rest.pose())["neg_id"], (await rest.pose())["neg_id"]
    withdrawn = await rest("alice", "POST", f"/negotiations/{first}/withdraw", json={"reason": "later"})
    assert withdrawn["state"] == "withdrawn"
    declined = await rest("bob", "POST", f"/negotiations/{second}/decline",
                          json={"code": "cannot_provide", "reason": "no"})
    assert declined["decline"] == {"by": "bob", "code": "cannot_provide", "reason": "no"}


async def test_mcp_and_rest_share_one_exchange(ex: ExchangeServer, flow: Flow, rest: Rest):
    neg_id = (await flow.pose())["neg_id"]
    seen = await rest("bob", "GET", "/events", params={"timeout_s": 0})
    assert [(e["kind"], e["neg_id"]) for e in seen["events"]] == [("posed", neg_id)]
    waiting = asyncio.create_task(flow("alice", "wait_events", after=seen["last_event_id"], timeout_s=20))
    await asyncio.sleep(0.05)
    sent = time.monotonic()
    proposed = await rest.propose(neg_id)
    woke = await asyncio.wait_for(waiting, 5)
    assert time.monotonic() - sent < 1  # the REST mutation woke the MCP poller
    assert woke["events"][0]["data"]["package_sha256"] == proposed["package_sha256"]

    rest_wait = asyncio.create_task(rest("bob", "GET", "/events", params={
        "after": woke["last_event_id"], "timeout_s": 20}))
    await asyncio.sleep(0.05)
    await flow.accept(neg_id, proposed)
    page = await asyncio.wait_for(rest_wait, 5)
    assert [e["kind"] for e in page["events"]] == ["accepted"]
    assert (await rest("alice", "GET", f"/negotiations/{neg_id}"))["state"] == "accepted"
    assert [e["kind"] for e in await flow.events("bob")] == ["posed", "proposed", "accepted"]


async def test_error_codes(db_path: Path, clock):
    ex = build_server(db_path, "ex_err", clock, ExchangeSettings(max_payload_bytes=2000))
    async with httpx2.AsyncClient(transport=httpx2.ASGITransport(app=ex.api), base_url="http://ex") as http:
        rest = Rest(ex, http)
        neg_id = (await rest.pose())["neg_id"]
        await rest("eve", "GET", f"/negotiations/{neg_id}", 404)
        await rest("alice", "GET", "/negotiations/ng_000000000000", 404)
        await rest("alice", "GET", "/providers/nobody", 404)
        await rest("alice", "GET", f"/negotiations/{neg_id}/specs/7", 404)
        await rest("alice", "PUT", "/providers/bob", 403, json={"agent_id": "bob"})
        await rest("alice", "PUT", "/providers/alice", 422, json={"agent_id": "bob"})
        big = package() | {"files": {"Dovetail/Big.lean": "x" * 4000}}
        detail = (await rest("bob", "POST", f"/negotiations/{neg_id}/proposals", 413,
                             json={"package": big}))["detail"]
        assert "cap" in detail
        await rest("alice", "POST", f"/negotiations/{neg_id}/accept", 409,
                   json={"round": 0, "package_sha256": "0" * 64})  # client move in posed
        proposed = await rest.propose(neg_id)
        assert "provider cannot accept" in (await rest("bob", "POST", f"/negotiations/{neg_id}/accept", 403,
                                                      json={"round": 1, "package_sha256": "0" * 64}))["detail"]
        await rest("bob", "POST", f"/negotiations/{neg_id}/proposals", 409, json={"package": package("r2")})
        await rest("alice", "POST", f"/negotiations/{neg_id}/accept", 409,
                   json={"round": 1, "package_sha256": "f" * 64})
        await rest("alice", "POST", f"/negotiations/{neg_id}/accept", 409,
                   json={"round": 0, "package_sha256": proposed["package_sha256"]})
        await rest("alice", "POST", f"/negotiations/{neg_id}/decline", 422, json={"code": "nope", "reason": ""})
        await rest("alice", "POST", f"/negotiations/{neg_id}/counter", 422,
                   json={"english": "x", "respond_days": -1})
        await rest("alice", "GET", "/negotiations", 422, params={"role": "boss"})
        await rest("alice", "POST", f"/negotiations/{neg_id}/runs", 403, json={"requested_by": "alice"})
        await rest("alice", "POST", f"/negotiations/{neg_id}/close", 409, json={"reason": "x"})


async def test_long_poll_times_out_and_is_capped(db_path: Path, clock):
    ex = build_server(db_path, "ex_poll", clock, ExchangeSettings(wait_cap_s=0.3))
    async with httpx2.AsyncClient(transport=httpx2.ASGITransport(app=ex.api), base_url="http://ex") as http:
        rest = Rest(ex, http)
        last = (await rest("alice", "GET", "/events", params={"timeout_s": 0}))["last_event_id"]
        started = time.monotonic()
        page = await rest("alice", "GET", "/events", params={"after": last, "timeout_s": 0.1})
        assert page == {"events": [], "last_event_id": last}
        page = await rest("alice", "GET", "/events", params={"after": 5, "timeout_s": 999, "limit": 3})
        assert page == {"events": [], "last_event_id": 5}
        assert time.monotonic() - started < 2


def test_standalone_app_serves_mcp_and_rest(ex: ExchangeServer):
    token = ex.tokens.issue("alice")
    with TestClient(standalone_app(ex)) as client:
        auth = {"Authorization": f"Bearer {token}"}
        assert client.get("/exchange/api/whoami", headers=auth).json()["agent_id"] == "alice"
        assert client.get("/exchange/api/whoami").status_code == 401
        docs = client.get("/exchange/api/docs")
        assert docs.status_code == 200 and "/exchange/api/openapi.json" in docs.text
        paths = client.get("/exchange/api/openapi.json").json()["paths"]
        assert "/negotiations/{neg_id}/reviews/{review_id}/decision" in paths
        init = {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "protocolVersion": "2025-06-18", "capabilities": {},
            "clientInfo": {"name": "t", "version": "0"}}}
        mcp = client.post("/exchange/mcp", json=init, headers=auth | {
            "Accept": "application/json, text/event-stream"})
        assert mcp.status_code == 200 and mcp.json()["result"]["serverInfo"]["name"] == "pxc-exchange"
