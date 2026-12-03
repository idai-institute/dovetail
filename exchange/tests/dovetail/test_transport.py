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


def test_node_exchange_requires_local_control_a_running_node_and_bounded_batches(local):
    arguments = {"context": "0" * 64}
    assert local.invoke("node.exchange", arguments)["error"]["code"] == "node_not_running"
    local.local_control = False
    assert local.invoke("node.exchange", arguments)["error"]["code"] == "local_control_required"
    local.local_control = True
    assert local.invoke("node.exchange", {**arguments, "messages": [{}] * 17})["error"]["code"] == "invalid_arguments"
    call(local, "node.start")
    assert local.invoke("node.exchange", {**arguments, "messages": [{"value": "x" * 262145}]})["error"]["code"] == "message_limit"


@pytest.mark.parametrize("host", ["127.0.0.1", "127.0.0.2"])
def test_real_node_process_starts_idempotently_and_stops_without_touching_other_processes(local, host):
    node = call(local, "node.start", host=host)
    try:
        assert node["state"] == "running"
        assert call(local, "node.start", host=host)["instance"] == node["instance"]
        for _ in range(100):
            try:
                response = httpx2.get(node["url"] + "/health", timeout=1, trust_env=False)
                if response.status_code == 200:
                    break
            except httpx2.HTTPError:
                pass
            time.sleep(0.05)
        assert response.json()["identity"] == "alice"
        assert response.json()["public_key"] == local.keys.public("alice")["public_key"]
        token = call(local, "auth.issue")["token"]
        response = httpx2.post(node["url"] + "/v1/tools/identity.show", json={"identity": "alice"},
                              headers={"Authorization": "Bearer " + token}, trust_env=False)
        assert response.json()["result"]["identity"] == "alice"
    finally:
        call(local, "node.stop")
    for _ in range(100):
        if call(local, "node.status")["state"] == "stopped":
            break
        time.sleep(0.05)
    assert call(local, "node.status")["state"] == "stopped"


def test_managed_node_keeps_the_selected_library_checkout(local, tmp_path):
    repository = tmp_path / "selected-library"
    repository.mkdir()
    (repository / "Dovetail.lean").write_text("import Dovetail.Runtime.Ballot\n")
    local.repository = repository
    expected = call(local, "implementation.show")["source_digest"]
    node = call(local, "node.start")
    token = call(local, "auth.issue")["token"]
    response = httpx2.post(node["url"] + "/v1/tools/implementation.show", json={},
                          headers={"Authorization": "Bearer " + token}, trust_env=False)
    assert response.json()["result"]["source_digest"] == expected
    assert node["repository"] == str(repository)
    (repository / "Dovetail.lean").write_text("import Dovetail.Runtime.Projection\n")
    response = httpx2.post(node["url"] + "/v1/tools/implementation.show", json={},
                          headers={"Authorization": "Bearer " + token}, trust_env=False)
    assert response.json()["error"]["code"] == "implementation_changed"
    assert local.invoke("node.start")["error"]["code"] == "node_conflict"
    call(local, "node.stop")
    restarted = call(local, "node.start")
    assert restarted["instance"] != node["instance"]
    response = httpx2.post(restarted["url"] + "/v1/tools/implementation.show", json={},
                          headers={"Authorization": "Bearer " + token}, trust_env=False)
    assert response.json()["result"]["source_digest"] == call(local, "implementation.show")["source_digest"]
    local.repository = repository.parent
    assert local.invoke("node.start")["error"]["code"] == "node_conflict"


@pytest.mark.parametrize("changed", ["dovetail/verification.py", "dovetail/contracts/UnanimousBallot.sol"])
def test_separate_library_keeps_installed_code_in_its_source_binding(local, tmp_path, monkeypatch, changed):
    from pxc.dovetail import verification

    package = tmp_path / "installed/pxc"
    for name in ("dovetail/verification.py", "dovetail/contracts/UnanimousBallot.sol"):
        path = package / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("original installed source")
    monkeypatch.setattr(verification, "__file__", str(package / "dovetail/verification.py"))
    repository = tmp_path / "separate-library"
    repository.mkdir()
    (repository / "Dovetail.lean").write_text("import Dovetail.Runtime.Ballot\n")
    local.repository = repository
    before = call(local, "implementation.show")["source_digest"]
    token = call(local, "auth.issue")["token"]
    headers = {"Authorization": "Bearer " + token}
    with TestClient(create_app(local.store.home, "alice", repository=repository),
                    base_url="http://127.0.0.1", client=("127.0.0.1", 50000)) as transport:
        assert transport.post("/v1/tools/implementation.show", json={}, headers=headers).json()["ok"]
        (package / changed).write_text("changed installed source")
        assert call(local, "implementation.show")["source_digest"] != before
        result = transport.post("/v1/tools/implementation.show", json={}, headers=headers).json()
        assert result["error"]["code"] == "implementation_changed"


def test_foreground_server_normalizes_its_private_home(tmp_path, monkeypatch):
    from pathlib import Path
    import uvicorn
    from pxc.dovetail import cli

    original = Path.expanduser
    home = tmp_path / "private-home"
    monkeypatch.setattr(Path, "expanduser", lambda path: home if str(path) == "~/node" else original(path))
    monkeypatch.chdir(tmp_path)
    service = Service(home, "alice")
    try:
        call(service, "identity.create", identity="alice")
    finally:
        service.close()
    invoked = []
    monkeypatch.setattr(uvicorn, "run", lambda *args, **kwargs: invoked.append(kwargs))
    assert cli.main(["--home", "~/node", "--identity", "alice", "serve"]) == 0
    assert invoked and (home / "node.json").is_file()
    assert not (tmp_path / "~").exists()


@pytest.mark.parametrize("client,authority,accepted", [
    ("127.0.0.2", "127.0.0.2", True), ("::1", "[::1]", True),
    ("192.0.2.1", "127.0.0.2", False), ("127.0.0.2", "untrusted.example", False),
])
def test_plaintext_tools_require_both_a_loopback_peer_and_authority(local, client, authority, accepted):
    token = call(local, "auth.issue")["token"]
    with TestClient(create_app(local.store.home, "alice"), base_url="http://" + authority, client=(client, 50000)) as transport:
        response = transport.post("/v1/tools/identity.show", json={"identity": "alice"},
                                  headers={"Authorization": "Bearer " + token})
        assert response.json()["ok"] is accepted
        if not accepted:
            assert response.json()["error"]["code"] == "transport_insecure"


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
async def test_mcp_discovers_exact_schemas_and_calls_the_bound_identity(local, tmp_path):
    from mcp import ClientSession, StdioServerParameters
    from mcp.client.stdio import stdio_client

    repository = tmp_path / "mcp-library"
    repository.mkdir()
    source = repository / "Dovetail.lean"
    source.write_text("import Dovetail.Runtime.Ballot\n")
    parameters = StdioServerParameters(command=sys.executable, args=["-m", "pxc.dovetail.cli", "--home",
        str(local.store.home), "--identity", "alice", "mcp"], env={"PXC_DOVETAIL_SOURCE": str(repository)})
    async with stdio_client(parameters) as (read, write), ClientSession(read, write) as session:
        await session.initialize()
        listed = await session.list_tools()
        assert any(tool.name == "voting.cast" for tool in listed.tools)
        result = await session.call_tool("identity.show", {"identity": "alice"})
        assert result.structured_content["result"]["public_key"] == local.keys.public("alice")["public_key"]
        denied = await session.call_tool("identity.create", {"identity": "bob"})
        assert denied.is_error and denied.structured_content["error"]["code"] == "forbidden"
        source.write_text("import Dovetail.Runtime.Projection\n")
        stale = await session.call_tool("identity.show", {"identity": "alice"})
        assert stale.is_error and stale.structured_content["error"]["code"] == "implementation_changed"
