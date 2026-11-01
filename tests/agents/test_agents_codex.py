import json
import os
import sys
import time
import tomllib
from pathlib import Path

import pytest

from pxc.agents.backends.codex import (CodexBackend, build_codex_config, parse_codex_jsonl, render_toml,
                                       write_codex_config)
from pxc.agents.common import gateway_spec
from pxc.core.backend import TurnRequest
from pxc.core.config import BackendConfig

FAKE_CODEX = r'''#!{python}
import json, os, subprocess, sys, time
argv = sys.argv[1:]
log = {{"argv": argv, "cwd": os.getcwd(), "codex_home": os.environ.get("CODEX_HOME"),
        "api_key": os.environ.get("CODEX_API_KEY"), "stdin": sys.stdin.read(),
        "token": os.environ.get("PXC_TEST_TOKEN_BOB"), "other_token": os.environ.get("PXC_TEST_TOKEN_OTHER")}}
with open(os.environ["FAKE_CODEX_LOG"], "a") as f:
    f.write(json.dumps(log) + "\n")
mode = os.environ.get("FAKE_CODEX_MODE", "ok")
resume = "resume" in argv
if mode == "resume-fails" and resume:
    print("Error: no rollout found for thread id", file=sys.stderr)
    sys.exit(1)
if mode == "sleep":
    child = subprocess.Popen(["sleep", "60"])
    open(os.environ["FAKE_CODEX_CHILD"], "w").write(str(child.pid))
    time.sleep(60)
thread = argv[argv.index("-") - 1] if resume else "th-new"
print("not json: banner line")
print(json.dumps({{"type": "thread.started", "thread_id": thread}}))
print(json.dumps({{"type": "turn.started"}}))
print(json.dumps({{"type": "item.completed", "item": {{"id": "i1", "type": "mcp_tool_call", "server": "gateway",
                  "tool": "get_negotiation", "arguments": {{}}, "result": None, "error": None,
                  "status": "completed"}}}}))
if mode == "fail":
    print(json.dumps({{"type": "turn.failed", "error": {{"message": "model overloaded"}}}}))
    sys.exit(1)
print(json.dumps({{"type": "item.completed", "item": {{"id": "i2", "type": "agent_message",
                  "text": "proposed round 1"}}}}))
print(json.dumps({{"type": "turn.completed", "usage": {{"input_tokens": 10, "cached_input_tokens": 2,
                  "output_tokens": 5, "reasoning_output_tokens": 1}}}}))
'''


@pytest.fixture
def fake_codex(tmp_path: Path) -> dict:
    binary = tmp_path / "bin" / "codex"
    binary.parent.mkdir()
    binary.write_text(FAKE_CODEX.format(python=sys.executable))
    binary.chmod(0o755)
    return {"bin": str(binary), "log": tmp_path / "codex-log.jsonl", "child": tmp_path / "child.pid"}


def _request(tmp_path: Path, config_path: Path, *, resume: str | None = None, timeout_s: int = 30) -> TurnRequest:
    state = tmp_path / "state" / "bob"
    ws = state / "workspace"
    ws.mkdir(parents=True, exist_ok=True)
    mine = tmp_path / "work" / "dovetail" / "Dovetail" / "Exchange" / "Candidates" / "bob"
    mine.mkdir(parents=True, exist_ok=True)
    return TurnRequest(role="negotiator", session_key="bob:ng_0123456789ab:negotiator", prompt="You were woken.",
                       workspace=ws, mcp_servers=[gateway_spec(config_path, env={"PXC_TEST_TOKEN_BOB": "tok-bob"})],
                       resume_session_id=resume, timeout_s=timeout_s,
                       extra={"state_dir": str(state), "writable_dirs": [str(mine)], "forward_env": [],
                              "secret_env": ["PXC_TEST_TOKEN_BOB", "PXC_TEST_TOKEN_OTHER"],
                              "system_prompt": "You are bob, PROVIDER."})


def _backend(fake: dict, mode: str = "ok", **options) -> CodexBackend:
    env = {"FAKE_CODEX_LOG": str(fake["log"]), "FAKE_CODEX_MODE": mode, "FAKE_CODEX_CHILD": str(fake["child"])}
    return CodexBackend(BackendConfig(kind="codex", model="gpt-test",
                                      options={"bin": fake["bin"], "env": env, **options}))


def _calls(fake: dict) -> list[dict]:
    return [json.loads(line) for line in fake["log"].read_text().splitlines()]


def test_config_toml_round_trips(tmp_path: Path):
    spec = gateway_spec(tmp_path / "bob.toml", python="/usr/bin/python3", env={"PXC_TOKEN": "tok-secret"})
    config = build_codex_config(gateway=spec, forward_env=["PXC_DOVETAIL_WORKSPACE", "OPENAI_API_KEY"],
                                workspace=tmp_path / "ws", writable_roots=[tmp_path / "mine"], model="gpt-test",
                                options={"reasoning_effort": "high"}, secret_env=["PXC_TOKEN"])
    path = write_codex_config(tmp_path / "codex", config)
    assert "tok-secret" not in path.read_text()
    data = tomllib.loads(path.read_text())
    assert data["approval_policy"] == "never" and data["sandbox_mode"] == "workspace-write"
    assert data["project_root_markers"] == [] and data["cli_auth_credentials_store"] == "file"
    assert data["model"] == "gpt-test" and data["model_reasoning_effort"] == "high"
    assert data["sandbox_workspace_write"] == {"writable_roots": [str(tmp_path / "mine")], "network_access": False}
    assert data["projects"][str(tmp_path / "ws")]["trust_level"] == "trusted"
    gw = data["mcp_servers"]["gateway"]
    assert gw["command"] == "/usr/bin/python3"
    assert gw["args"] == ["-m", "pxc.gateway", "--config", str((tmp_path / "bob.toml").resolve())]
    assert "env" not in gw  # values are never written; codex forwards them by name
    assert gw["env_vars"] == ["OPENAI_API_KEY", "PXC_AGENT_CONFIG", "PXC_DOVETAIL_WORKSPACE", "PXC_TOKEN"]
    shell = data["shell_environment_policy"]
    assert shell["inherit"] == "core" and shell["ignore_default_excludes"] is False
    assert shell["exclude"] == ["PXC_AGENT_CONFIG", "PXC_TOKEN"]
    assert gw["default_tools_approval_mode"] == "approve" and gw["required"] is True
    assert gw["tool_timeout_sec"] >= 3600
    assert os.stat(tmp_path / "codex").st_mode & 0o077 == 0


def test_render_toml_escapes():
    text = render_toml({"a": 'quote " and \\ and \n', "t": {"k": [1, 2.5, True]}, "x y": {"z": "w"}})
    data = tomllib.loads(text)
    assert data["a"] == 'quote " and \\ and \n' and data["t"]["k"] == [1, 2.5, True] and data["x y"]["z"] == "w"


def test_commands_for_new_and_resumed_sessions(tmp_path: Path, fake_codex):
    request = _request(tmp_path, tmp_path / "bob.toml")
    backend = _backend(fake_codex, config_overrides={"model_verbosity": "low"}, extra_args=["--strict-config"])
    mine = request.extra["writable_dirs"][0]
    cmd = backend.build_command(request, None)
    assert cmd[:3] == [fake_codex["bin"], "exec", "--json"]
    assert cmd[cmd.index("-C") + 1] == str(request.workspace.resolve())
    assert cmd[cmd.index("--add-dir") + 1] == mine and cmd[cmd.index("-s") + 1] == "workspace-write"
    assert "--skip-git-repo-check" in cmd and cmd[cmd.index("-m") + 1] == "gpt-test"
    assert 'model_verbosity="low"' in cmd and "--strict-config" in cmd and cmd[-1] == "-"
    resumed = backend.build_command(request, "th-1")
    assert resumed[:4] == [fake_codex["bin"], "exec", "resume", "--json"]
    assert resumed[-2:] == ["th-1", "-"]
    assert "-C" not in resumed and "--add-dir" not in resumed and "-s" not in resumed


def test_parse_events_tolerantly():
    lines = [
        "Reading prompt from stdin...",
        json.dumps({"type": "thread.started", "thread_id": "0199-abc"}),
        json.dumps({"type": "turn.started"}),
        json.dumps({"type": "item.started", "item": {"id": "x", "type": "agent_message", "text": "partial"}}),
        json.dumps({"type": "item.completed", "item": {"id": "r", "type": "reasoning", "text": "thinking"}}),
        json.dumps({"type": "item.completed", "item": {"id": "m1", "type": "agent_message", "text": "first"}}),
        json.dumps({"type": "item.completed", "item": {"id": "t", "type": "mcp_tool_call", "server": "gateway",
                                                       "tool": "propose", "status": "failed",
                                                       "error": {"message": "propose gate: no self_check"}}}),
        json.dumps({"type": "item.completed", "item": {"id": "e", "type": "error", "message": "minor"}}),
        json.dumps({"type": "item.completed", "item": {"id": "m2", "type": "agent_message", "text": "final"}}),
        json.dumps({"type": "turn.completed", "usage": {"input_tokens": 7, "output_tokens": 3}}),
        json.dumps({"type": "turn.completed", "usage": {"input_tokens": 1, "output_tokens": 1}}),
        '{"broken json',
        json.dumps({"type": "some.future.event", "x": 1}),
    ]
    run = parse_codex_jsonl(lines)
    assert run.thread_id == "0199-abc" and run.final_text == "final" and run.messages == ["first", "final"]
    assert run.usage == {"input_tokens": 8, "output_tokens": 4} and run.turns_completed == 2
    assert run.warnings == ["minor"] and not run.fatal
    assert run.tool_calls[0]["tool"] == "propose" and "self_check" in run.tool_calls[0]["error"]


def test_parse_fatal_errors_and_legacy_format():
    run = parse_codex_jsonl("\n".join([
        json.dumps({"type": "thread.started", "thread_id": "t"}),
        json.dumps({"type": "error", "message": "stream disconnected"}),
        json.dumps({"type": "turn.failed", "error": {"message": "usage limit reached"}}),
    ]))
    assert run.fatal == ["stream disconnected", "usage limit reached"]
    legacy = parse_codex_jsonl([
        json.dumps({"id": "0", "msg": {"type": "session_configured", "session_id": "legacy-1"}}),
        json.dumps({"id": "1", "msg": {"type": "agent_message", "message": "hello"}}),
        json.dumps({"id": "1", "msg": {"type": "token_count", "info": {"last_token_usage": {"input_tokens": 4}}}}),
        json.dumps({"id": "1", "msg": {"type": "task_complete", "last_agent_message": "hello"}}),
    ])
    assert legacy.thread_id == "legacy-1" and legacy.final_text == "hello" and legacy.usage == {"input_tokens": 4}


async def test_run_turn_with_fake_codex(tmp_path: Path, fake_codex, monkeypatch):
    monkeypatch.setenv("PXC_TEST_OPENAI", "sk-test")
    monkeypatch.setenv("PXC_TEST_TOKEN_OTHER", "tok-other")  # a token not meant for this gateway
    backend = _backend(fake_codex, api_key_env="PXC_TEST_OPENAI")
    request = _request(tmp_path, tmp_path / "bob.toml")
    result = await backend.run_turn(request)
    assert result.ok, result.error
    assert result.session_id == "th-new" and result.final_text == "proposed round 1"
    assert result.usage["input_tokens"] == 10 and result.usage["mcp_tool_calls"] == 1
    call = _calls(fake_codex)[0]
    home = tmp_path / "state" / "bob" / "codex"
    assert call["codex_home"] == str(home) and (home / "config.toml").is_file()
    assert call["api_key"] == "sk-test"
    # codex itself holds only the gateway's token (to forward it); other tokens are stripped
    assert call["token"] == "tok-bob" and call["other_token"] is None
    assert not any("tok-bob" in arg for arg in call["argv"]) and "tok-bob" not in (home / "config.toml").read_text()
    assert call["stdin"].startswith("You are bob, PROVIDER.") and call["stdin"].endswith("You were woken.")
    assert Path(call["cwd"]).resolve() == request.workspace.resolve()
    transcript = Path(result.transcript_path)
    assert transcript.is_file() and transcript.parent.name == "bob_ng_0123456789ab_negotiator"
    assert '"thread.started"' in transcript.read_text()

    resumed = await backend.run_turn(request.model_copy(update={"resume_session_id": "th-new"}))
    assert resumed.ok and resumed.session_id == "th-new"
    second = _calls(fake_codex)[1]
    assert second["argv"][:3] == ["exec", "resume", "--json"]
    assert second["stdin"] == "You were woken."  # the role prompt lives in the session already


async def test_resume_failure_falls_back_to_fresh_session(tmp_path: Path, fake_codex):
    backend = _backend(fake_codex, mode="resume-fails")
    result = await backend.run_turn(_request(tmp_path, tmp_path / "bob.toml", resume="th-gone"))
    assert result.ok and result.session_id == "th-new"
    calls = _calls(fake_codex)
    assert calls[0]["argv"][1] == "resume" and calls[1]["argv"][1] == "--json"
    assert "could not be resumed" in calls[1]["stdin"] and "You are bob, PROVIDER." in calls[1]["stdin"]


async def test_turn_failure_is_reported(tmp_path: Path, fake_codex):
    result = await _backend(fake_codex, mode="fail").run_turn(_request(tmp_path, tmp_path / "bob.toml"))
    assert not result.ok and "model overloaded" in result.error and result.session_id == "th-new"


async def test_timeout_kills_the_process_group(tmp_path: Path, fake_codex):
    backend = _backend(fake_codex, mode="sleep", kill_grace_s=1)
    started = time.monotonic()
    result = await backend.run_turn(_request(tmp_path, tmp_path / "bob.toml", timeout_s=2))
    assert time.monotonic() - started < 15
    assert not result.ok and result.error.startswith("timeout")
    child = int(fake_codex["child"].read_text())
    for _ in range(50):  # the grandchild was in the same process group and must be gone
        try:
            os.kill(child, 0)
        except ProcessLookupError:
            break
        with open(f"/proc/{child}/stat") as handle:
            if handle.read().split()[2] == "Z":
                break
        time.sleep(0.1)
    else:
        pytest.fail("child process survived the timeout")


async def test_missing_binary_is_an_error_not_a_crash(tmp_path: Path):
    backend = CodexBackend(BackendConfig(kind="codex", options={"bin": str(tmp_path / "no-such-codex")}))
    result = await backend.run_turn(_request(tmp_path, tmp_path / "bob.toml"))
    assert not result.ok and "not found" in result.error


def test_agent_home_is_seeded_from_the_local_codex_login(tmp_path: Path, fake_codex, monkeypatch):
    local = tmp_path / "local-codex" / "auth.json"
    local.parent.mkdir()
    local.write_text('{"tokens": "v1"}')
    os.utime(local, (1_000, 1_000))
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", str(local))
    backend = _backend(fake_codex)
    request = _request(tmp_path, tmp_path / "bob.toml")
    seeded = backend.prepare_home(request) / "auth.json"
    assert seeded.read_text() == '{"tokens": "v1"}' and (seeded.stat().st_mode & 0o777) == 0o600
    seeded.write_text('{"tokens": "refreshed by the agent"}')  # newer than the local login: kept
    backend.prepare_home(request)
    assert seeded.read_text() == '{"tokens": "refreshed by the agent"}'
    local.write_text('{"tokens": "v2"}')  # the user logged in again: copied over
    os.utime(local, (seeded.stat().st_mtime + 10,) * 2)
    backend.prepare_home(request)
    assert seeded.read_text() == '{"tokens": "v2"}' and local.read_text() == '{"tokens": "v2"}'


def test_api_key_or_disabled_option_skips_seeding(tmp_path: Path, fake_codex, monkeypatch):
    local = tmp_path / "auth.json"
    local.write_text("{}")
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", str(local))
    monkeypatch.setenv("PXC_TEST_OPENAI", "sk-test")
    request = _request(tmp_path, tmp_path / "bob.toml")
    assert not (_backend(fake_codex, api_key_env="PXC_TEST_OPENAI").prepare_home(request) / "auth.json").exists()
    assert not (_backend(fake_codex, auth_json=False).prepare_home(request) / "auth.json").exists()


def test_axonhub_backend_routes_codex_through_the_gateway(tmp_path: Path, fake_codex, monkeypatch):
    from pxc.agents.backends import build_backend
    local = tmp_path / "auth.json"
    local.write_text("{}")
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", str(local))
    monkeypatch.setenv("AXONHUB_API_KEY", "ah-secret")
    monkeypatch.delenv("AXONHUB_BASE_URL", raising=False)
    monkeypatch.delenv("AXONHUB_MODEL", raising=False)
    backend = build_backend(BackendConfig(kind="axonhub", options={"bin": fake_codex["bin"]}))
    request = _request(tmp_path, tmp_path / "bob.toml")
    home = backend.prepare_home(request)
    text = (home / "config.toml").read_text()
    data = tomllib.loads(text)
    assert data["model_provider"] == "axonhub" and data["model"] == "gpt-6.1-sol"
    assert data["model_providers"]["axonhub"] == {"name": "AxonHub", "base_url": "http://localhost:8090/v1",
                                                  "env_key": "AXONHUB_API_KEY", "wire_api": "responses"}
    assert "ah-secret" not in text and not (home / "auth.json").exists()
    assert backend.build_command(request, None)[backend.build_command(request, None).index("-m") + 1] == "gpt-6.1-sol"
    assert backend.build_env(request, home)["AXONHUB_API_KEY"] == "ah-secret"

    monkeypatch.setenv("AXONHUB_BASE_URL", "http://hub:9000/v1")
    monkeypatch.setenv("AXONHUB_MODEL", "gpt-6-luna")
    data = tomllib.loads((backend.prepare_home(request) / "config.toml").read_text())
    assert data["model_providers"]["axonhub"]["base_url"] == "http://hub:9000/v1" and data["model"] == "gpt-6-luna"
    explicit = build_backend(BackendConfig(kind="axonhub", model="gpt-6-sol", options={"bin": fake_codex["bin"]}))
    assert explicit.model(request) == "gpt-6-sol"


async def test_axonhub_without_a_key_fails_the_turn_cleanly(tmp_path: Path, fake_codex, monkeypatch):
    monkeypatch.delenv("AXONHUB_API_KEY", raising=False)
    backend = _backend(fake_codex, provider="axonhub")
    result = await backend.run_turn(_request(tmp_path, tmp_path / "bob.toml"))
    assert not result.ok and "AXONHUB_API_KEY" in result.error and not fake_codex["log"].exists()
