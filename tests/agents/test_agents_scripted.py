import json
import sys
from pathlib import Path

import pytest
from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError

from pxc.agents.backends.scripted import ScriptedBackend, ScriptError, substitute
from pxc.core.backend import McpServerSpec, TurnRequest
from pxc.core.config import BackendConfig

TINY_SERVER = '''
from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
server = MCPServer("tiny-gateway")

@server.tool()
async def draft_spec(provider: str, title: str, english: str) -> dict:
    return {"neg_id": "ng_00000000abcd", "module": "Dovetail.Exchange.Requests.alice.N00000000abcdV1"}

@server.tool()
async def pose_problem(neg_id: str) -> dict:
    if not neg_id.startswith("ng_"):
        raise ToolError("bad id")
    return {"neg_id": neg_id, "state": "posed"}

if __name__ == "__main__":
    server.run("stdio")
'''


def _gateway() -> tuple[MCPServer, list]:
    server = MCPServer("fake-gateway")
    calls: list = []

    @server.tool()
    async def get_negotiation(neg_id: str) -> dict:
        calls.append(("get_negotiation", neg_id))
        return {"neg_id": neg_id, "round": 1, "proposals": [{"round": 1, "package_sha256": "ab" * 32}]}

    @server.tool()
    async def accept(neg_id: str, round: int, package_sha256: str) -> dict:
        calls.append(("accept", neg_id, round, package_sha256))
        return {"state": "accepted"}

    @server.tool()
    async def propose(neg_id: str) -> dict:
        raise ToolError("propose gate: no passing self_check")

    return server, calls


def _request(tmp_path: Path, **extra) -> TurnRequest:
    ws = tmp_path / "state" / "alice" / "workspace"
    ws.mkdir(parents=True, exist_ok=True)
    return TurnRequest(role="negotiator", session_key="alice:ng_0123456789ab:negotiator", prompt="p", workspace=ws,
                       extra={"state_dir": str(ws.parent), "agent_id": "alice", "party_role": "client",
                              "neg_id": "ng_0123456789ab", "config_dir": str(tmp_path), **extra})


def test_substitution_keeps_types_and_paths():
    variables = {"neg_id": "ng_1", "neg": {"round": 2, "proposals": [{"sha": "x"}]}, "n": 3}
    assert substitute({"a": "${neg.round}", "b": "id=${neg_id}/${n}", "c": ["${neg.proposals.0.sha}"]},
                      variables) == {"a": 2, "b": "id=ng_1/3", "c": ["x"]}
    assert substitute("${neg.proposals.-1}", variables) == {"sha": "x"}
    with pytest.raises(ScriptError):
        substitute("${missing.key}", variables)


async def test_runs_script_in_process(tmp_path: Path):
    server, calls = _gateway()
    script = tmp_path / "scripts" / "client" / "proposed.json"
    script.parent.mkdir(parents=True)
    script.write_text(json.dumps({"steps": [
        {"tool": "get_negotiation", "args": {"neg_id": "${neg_id}"}, "save": "neg"},
        {"tool": "propose", "args": {"neg_id": "${neg_id}"}, "expect_error": True},
        {"tool": "accept", "args": {"neg_id": "${neg_id}", "round": "${neg.round}",
                                    "package_sha256": "${neg.proposals.-1.package_sha256}"}},
    ], "final": "accepted round ${neg.round}"}))
    backend = ScriptedBackend(BackendConfig(kind="scripted", options={"scripts": "scripts"}), target=server)
    result = await backend.run_turn(_request(tmp_path, event_kind="proposed"))
    assert result.ok, result.error
    assert calls == [("get_negotiation", "ng_0123456789ab"), ("accept", "ng_0123456789ab", 1, "ab" * 32)]
    assert result.final_text.endswith("accepted round 1") and result.usage["tool_calls"] == 3
    assert result.session_id.startswith("scripted-")
    entries = [json.loads(line) for line in Path(result.transcript_path).read_text().splitlines()]
    assert entries[0]["script"] == str(script) and entries[2]["ok"] is False and entries[3]["tool"] == "accept"


async def test_failing_step_fails_the_turn(tmp_path: Path):
    server, _ = _gateway()
    script = tmp_path / "s.json"
    script.write_text(json.dumps({"steps": [{"tool": "propose", "args": {"neg_id": "${neg_id}"}},
                                            {"tool": "get_negotiation", "args": {"neg_id": "x"}}]}))
    backend = ScriptedBackend(BackendConfig(kind="scripted", options={"script": str(script)}), target=server)
    result = await backend.run_turn(_request(tmp_path, event_kind="posed"))
    assert not result.ok and "self_check" in result.error and result.usage["tool_calls"] == 1


async def test_script_selection_order_and_missing_script(tmp_path: Path):
    root = tmp_path / "scripts"
    for rel in ("alice/countered.json", "client/countered.json", "client-countered.json", "countered.json",
                "client-message.json", "message.json"):
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text('{"steps": []}')
    backend = ScriptedBackend(BackendConfig(kind="scripted", options={"scripts": str(root)}))
    assert backend.find_script(_request(tmp_path, event_kind="countered")) == root / "alice" / "countered.json"
    assert backend.find_script(_request(tmp_path, event_kind="message")) == root / "client-message.json"
    assert backend.find_script(_request(tmp_path, event_kind="expired")) is None
    result = await backend.run_turn(_request(tmp_path, event_kind="expired"))
    assert result.ok and "nothing to do" in result.final_text


async def test_runs_against_a_stdio_server(tmp_path: Path):
    server_file = tmp_path / "tiny_gateway.py"
    server_file.write_text(TINY_SERVER)
    script = tmp_path / "kickoff.json"
    script.write_text(json.dumps({"steps": [
        {"tool": "draft_spec", "args": {"provider": "${provider}", "title": "T", "english": "${task}"},
         "save": "draft"},
        {"tool": "pose_problem", "args": {"neg_id": "${draft.neg_id}"}},
    ], "final": "posed ${draft.neg_id}"}))
    request = _request(tmp_path, event_kind="kickoff", provider="bob", task="English task", script=str(script))
    request = request.model_copy(update={"mcp_servers": [McpServerSpec(
        name="gateway", transport="stdio", command=sys.executable, args=[str(server_file)])]})
    result = await ScriptedBackend(BackendConfig(kind="scripted")).run_turn(request)
    assert result.ok, result.error
    assert result.final_text.endswith("posed ng_00000000abcd")


async def test_unreachable_gateway_is_an_error(tmp_path: Path):
    script = tmp_path / "s.json"
    script.write_text('{"steps": [{"tool": "x"}]}')
    request = _request(tmp_path, script=str(script)).model_copy(update={"mcp_servers": [McpServerSpec(
        name="gateway", transport="stdio", command=sys.executable, args=["-c", "import sys; sys.exit(3)"])]})
    result = await ScriptedBackend(BackendConfig(kind="scripted")).run_turn(request)
    assert not result.ok and result.error
