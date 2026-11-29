"""Identity capabilities, HTTP boundaries and real local node lifecycle."""
from __future__ import annotations

import time
import sys

import httpx2
import pytest
from starlette.testclient import TestClient

from pxc.dovetail.service import Service
from pxc.dovetail.transport import create_app


@pytest.fixture
def local(tmp_path):
    service = Service(tmp_path / "alice", "alice")
    assert service.invoke("identity.create", {"identity": "alice"})["ok"]
    yield service
    service.invoke("node.stop")
    service.close()


def call(service, name, **arguments):
    response = service.invoke(name, arguments)
    assert response["ok"], response
    return response["result"]


def test_tokens_are_scoped_expiring_revocable_and_bound_to_the_node(local):
    read = call(local, "auth.issue")
    operate = call(local, "auth.issue", access="operate")
    with TestClient(create_app(local.store.home, "alice"), base_url="http://127.0.0.1", client=("127.0.0.1", 50000)) as client:
        assert client.post("/v1/tools/tools.list", json={}).status_code == 401
        headers = {"Authorization": "Bearer " + read["token"]}
        assert client.post("/v1/tools/tools.list", json={}, headers=headers).json()["ok"]
        assert client.post("/v1/tools/auth.issue", json={}, headers=headers).status_code == 403
        headers = {"Authorization": "Bearer " + operate["token"]}
        result = client.post("/v1/tools/auth.issue", json={}, headers=headers).json()
        assert result["error"]["code"] == "local_control_required"
        result = client.post("/v1/tools/identity.create", json={"identity": "bob"}, headers=headers).json()
        assert result["error"]["code"] == "forbidden"
        call(local, "auth.revoke", token_digest=operate["token_digest"])
        assert client.post("/v1/tools/tools.list", json={}, headers=headers).status_code == 401
        local.store.db.execute("UPDATE tokens SET expires_at=0")
        headers = {"Authorization": "Bearer " + read["token"]}
        assert client.post("/v1/tools/tools.list", json={}, headers=headers).status_code == 401


def test_cross_origin_oversized_and_ambiguous_json_requests_are_rejected(local):
    token = call(local, "auth.issue")
    headers = {"Authorization": "Bearer " + token["token"]}
    with TestClient(create_app(local.store.home, "alice"), base_url="http://127.0.0.1", client=("127.0.0.1", 50000)) as client:
        response = client.post("/v1/tools/tools.list", content='{"a":1,"a":2}', headers=headers)
        assert response.json()["error"]["code"] == "invalid_json"
        response = client.post("/v1/tools/tools.list", json={}, headers={**headers, "Origin": "https://evil.example"})
        assert response.json()["error"]["code"] == "origin_rejected"
        response = client.post("/v1/tools/tools.list", content=b" " * 4_194_305, headers=headers)
        assert response.json()["error"]["code"] == "input_limit"
        response = client.post("/v1/peer/not-a-digest", json={})
        assert response.status_code == 400


def test_real_node_process_starts_idempotently_and_stops_without_touching_other_processes(local):
    node = call(local, "node.start")
    try:
        assert node["state"] == "running"
        assert call(local, "node.start")["instance"] == node["instance"]
        for _ in range(100):
            try:
                response = httpx2.get(node["url"] + "/health", timeout=1)
                if response.status_code == 200:
                    break
            except httpx2.HTTPError:
                pass
            time.sleep(0.05)
        assert response.json()["identity"] == "alice"
        assert response.json()["public_key"] == local.keys.public("alice")["public_key"]
    finally:
        call(local, "node.stop")
    for _ in range(100):
        if call(local, "node.status")["state"] == "stopped":
            break
        time.sleep(0.05)
    assert call(local, "node.status")["state"] == "stopped"


def test_empty_process_identity_cannot_make_an_exited_node_or_evm_look_alive(local, monkeypatch):
    from pxc.dovetail import evm, node
    from pxc.dovetail.encoding import canonical
    from pxc.dovetail.store import atomic_write

    monkeypatch.setattr(node, "process_identity", lambda pid: {})
    monkeypatch.setattr(evm, "process_identity", lambda pid: {})
    for name in ("node.json", "evm.json"):
        atomic_write(local.store.home / name, canonical({"pid": 1, "process": {}}))
    assert call(local, "node.status")["state"] == "stopped"
    assert evm.running(local.store.home)["state"] == "stopped"


@pytest.mark.asyncio
async def test_mcp_discovers_exact_schemas_and_calls_the_bound_identity(local):
    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client

    parameters = StdioServerParameters(command=sys.executable, args=["-m", "pxc.dovetail.cli", "--home",
        str(local.store.home), "--identity", "alice", "mcp"])
    async with stdio_client(parameters) as (read, write), ClientSession(read, write) as session:
        await session.initialize()
        listed = await session.list_tools()
        assert any(tool.name == "voting.cast" for tool in listed.tools)
        result = await session.call_tool("identity.show", {"identity": "alice"})
        assert result.structured_content["result"]["public_key"] == local.keys.public("alice")["public_key"]
        denied = await session.call_tool("identity.create", {"identity": "bob"})
        assert denied.is_error and denied.structured_content["error"]["code"] == "forbidden"
