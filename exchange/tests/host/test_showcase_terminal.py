"""Stock-terminal isolation and fail-closed gateway authentication."""
from __future__ import annotations

import json
import os
import shutil
import signal
import socket
import subprocess
import sys
import time
import tomllib
from pathlib import Path
from types import SimpleNamespace

import pytest
from starlette.applications import Starlette
from starlette.responses import JSONResponse
from starlette.routing import Route
from starlette.testclient import TestClient

from pxc.core.auth import TokenStore
from pxc.core.db import Database
from pxc.dovetail.errors import DovetailError
from pxc.host import showcase_sandbox as sandbox
from pxc.host.showcase import initialize
from pxc.host.showcase_terminal import GatewayAuth, prepare, prompt, terminal


def test_http_gateway_rejects_missing_duplicate_and_other_party_credentials(tmp_path):
    tokens = TokenStore(Database(tmp_path / "tokens.db"))
    alice, bob = tokens.issue("alice"), tokens.issue("bob")
    reached = []

    async def endpoint(request):
        reached.append(True)
        return JSONResponse({"ok": True})

    app = GatewayAuth(Starlette(routes=[Route("/mcp", endpoint)]), tokens, "alice")
    with TestClient(app) as client:
        for headers in ({}, {"Authorization": "Bearer invalid"}, {"Authorization": "Bearer " + bob},
                        [("Authorization", "Bearer " + alice), ("Authorization", "Bearer " + bob)]):
            assert client.get("/mcp", headers=headers).status_code == 401
        assert not reached
        assert client.get("/mcp", headers={"Authorization": "Bearer " + alice}).json() == {"ok": True}


def world(tmp_path):
    root = tmp_path / "world"
    initialize(SimpleNamespace(dir=root, mode="library", lean="fake", backend="codex", model=None,
                               task=None, provider_instructions=None, max_turns=40, turn_timeout=600,
                               workspace=tmp_path / "checker", port=0, executor_port=0, accept_demo_assumptions=True))
    return root


def test_preparation_does_not_expose_operator_tokens_or_initialize_agreements(tmp_path, monkeypatch):
    root = world(tmp_path)
    auth = tmp_path / "auth.json"
    auth.write_text('{"fixture":true}')
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", str(auth))
    monkeypatch.setattr(shutil, "which", lambda _: "/usr/bin/true")
    result = prepare(root, Path("/usr/bin/true"))
    assert result["agent_mode"] == "stock-interactive-codex"
    for actor in ("alice", "bob"):
        state = root / "terminals" / actor
        config = tomllib.loads((state / "codex/config.toml").read_text())
        assert config["mcp_servers"]["gateway"]["bearer_token_env_var"] == sandbox.TOKEN_ENV
        assert (state / "codex/auth.json").stat().st_mode & 0o077 == 0
        assert (state / "gateway.token").stat().st_mode & 0o077 == 0
        for line in (root / "secrets" / (actor + ".env")).read_text().splitlines():
            token = line.split("=", 1)[1]
            assert token not in (state / "codex/config.toml").read_text()
            assert token != (state / "gateway.token").read_text()
        assert not any(path.is_symlink() for path in (state / "workspace").rglob("*"))
    db = Database(root / "state/server/exchange-x.db")
    assert db.all("SELECT name FROM sqlite_master WHERE name = 'negotiations'") == []
    with pytest.raises(DovetailError, match="already exists"):
        prepare(root, Path("/usr/bin/true"))


def test_sandbox_drops_host_tokens_and_exposes_only_own_files(tmp_path, monkeypatch):
    if not shutil.which("bwrap"):
        pytest.skip("Bubblewrap unavailable")
    workspace, profile = tmp_path / "workspace", tmp_path / "profile"
    workspace.mkdir()
    profile.mkdir()
    sibling = tmp_path / "peer-secret"
    sibling.write_text("peer data")
    (workspace / "mine").write_text("own data")
    monkeypatch.setenv("PXC_TOKEN_ALICE_EXCHANGE_X", "operator-token")
    monkeypatch.setenv("CODEX_HOME", str(tmp_path / "host-home"))
    env = sandbox.environment("scoped-token")
    assert "PXC_TOKEN_ALICE_EXCHANGE_X" not in env and "CODEX_HOME" not in env
    code = ("import os,pathlib; "
            "assert pathlib.Path('/workspace/mine').read_text() == 'own data'; "
            f"assert not pathlib.Path({str(sibling)!r}).exists(); "
            "assert not pathlib.Path('/home/sam/source').exists(); "
            "assert os.environ['DOVETAIL_GATEWAY_TOKEN'] == 'scoped-token'; "
            "assert not pathlib.Path('/proc/1/root' + str(pathlib.Path.home()) + '/source').exists()")
    argv = sandbox.command(Path("/usr/bin/python3"), workspace, profile, ["-c", code])
    result = subprocess.run(argv, env=env, capture_output=True, text=True, timeout=15)
    if result.returncode and "No permissions to create new namespace" in result.stderr:
        pytest.skip("host disables Bubblewrap user namespaces")
    assert result.returncode == 0, result.stderr


def test_stock_terminal_uses_interactive_binary_and_resumes_without_prompt_injection(tmp_path, monkeypatch):
    (tmp_path / "showcase.json").write_text('{"mode":"library"}')
    root = tmp_path
    state = root / "terminals/alice"
    (state / "workspace").mkdir(parents=True)
    (state / "workspace/PROMPT.md").write_text("owner goal")
    (state / "gateway.token").write_text("own-token")
    (root / "terminals.json").write_text(json.dumps({"schema_version": "dovetail-terminals-v1", "port": 12345,
                                                     "codex": "/usr/bin/true"}))
    from pxc.host import showcase_terminal
    from contextlib import nullcontext
    monkeypatch.setattr(showcase_terminal.socket, "create_connection", lambda *a, **k: nullcontext())
    captured = []
    monkeypatch.setattr(sandbox, "command", lambda binary, workspace, profile, args: [str(binary), *args])
    monkeypatch.setattr(os, "execvpe", lambda binary, args, env: captured.append((args, env)))
    terminal(root, "client")
    terminal(root, "client", resume=True)
    assert captured[0][0] == ["/usr/bin/true", "--no-daemon", "--no-alt-screen", "-C", "/workspace", "owner goal"]
    assert captured[1][0][-2:] == ["resume", "--last"]
    assert "exec" not in captured[0][0]
    assert captured[0][1][sandbox.TOKEN_ENV] == "own-token"


def test_prompt_requires_waiting_and_manual_inputs_without_claiming_rehearsed_outputs():
    scenario = {"mode": "library", "task": "Names and ages only"}
    client, provider = prompt("client", scenario), prompt("provider", scenario)
    assert "wait_for_update" in client and "Do not finish merely because you are waiting" in client
    assert "payload omitted" in provider and "no provider runner" in provider
    assert "Ada" not in client and "36" not in client


@pytest.mark.parametrize("sig", [signal.SIGINT, signal.SIGTERM, signal.SIGHUP])
def test_services_shut_down_all_servers_without_replaying_signals(tmp_path, monkeypatch, sig):
    root = world(tmp_path)
    auth = tmp_path / "auth.json"
    auth.write_text('{"fixture":true}')
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", str(auth))
    monkeypatch.setattr(shutil, "which", lambda _: "/usr/bin/true")
    config = prepare(root, Path("/usr/bin/true"))
    with (root / "services-test.log").open("w") as log:
        process = subprocess.Popen([sys.executable, "-m", "pxc.dovetail.cli", "showcase", "services", "--dir", str(root)],
                                   stdout=log, stderr=log)
        try:
            deadline = time.monotonic() + 15
            while True:
                try:
                    with socket.create_connection(("127.0.0.1", config["port"]), timeout=0.2):
                        break
                except OSError:
                    assert process.poll() is None and time.monotonic() < deadline
                    time.sleep(0.05)
            process.send_signal(sig)
            assert process.wait(timeout=10) == 0
        finally:
            if process.poll() is None:
                process.kill()
                process.wait(timeout=5)
    output = (root / "services-test.log").read_text()
    assert "services-stopped" in output and "Traceback" not in output
