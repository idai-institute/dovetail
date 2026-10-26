"""Exchange tokens must reach only the gateway process, never the model's shell or tools.

With its party's token the model could call the exchange as its own human, e.g. `pxc review approve`
its own review. The runner puts the tokens in the gateway McpServerSpec.env only; each backend must
deliver them to the gateway without exposing them to the model."""
import json
import os
import tomllib
from pathlib import Path

from pxc.agents.backends.claude import ClaudeBackend
from pxc.agents.backends.codex import CodexBackend
from pxc.agents.runner import AgentRunner
from pxc.core.config import BackendConfig
from pxc.core.mcp_client import McpClient

TOKEN_ENV, SECRET = "PXC_TEST_TOKEN_BOB", "pxc_tok_DO_NOT_LEAK"


async def _captured_request(make_config, exchange, fake_backend, clock, skills_root, monkeypatch):
    monkeypatch.setenv(TOKEN_ENV, SECRET)
    config, path = make_config("bob", "provider")
    runner = AgentRunner(config, path, backend_factory=lambda _c: fake_backend, clock=clock, skills_root=skills_root,
                         exchange_client=lambda _e: McpClient(exchange.server))
    exchange.negotiation("ng_00000000000a")
    exchange.emit("ng_00000000000a", "posed", "alice")
    await runner.run_once()
    return fake_backend.requests[0]


async def test_token_is_only_in_the_gateway_spec(make_config, exchange, fake_backend, clock, skills_root,
                                                monkeypatch):
    request = await _captured_request(make_config, exchange, fake_backend, clock, skills_root, monkeypatch)
    [gateway] = request.mcp_servers
    assert gateway.env[TOKEN_ENV] == SECRET
    assert TOKEN_ENV not in request.extra["forward_env"] and request.extra["secret_env"] == ["PXC_EXECUTOR_TOKEN_BOB_EXEC_1", "PXC_LIBRARY_TOKEN_BOB", TOKEN_ENV]
    assert SECRET not in request.prompt and SECRET not in json.dumps(request.extra, default=str)
    assert SECRET not in " ".join(gateway.args)


async def test_codex_shell_never_sees_the_token(make_config, exchange, fake_backend, clock, skills_root,
                                               monkeypatch):
    request = await _captured_request(make_config, exchange, fake_backend, clock, skills_root, monkeypatch)
    backend = CodexBackend(BackendConfig(kind="codex", options={"bin": "/bin/true"}))
    home = backend.prepare_home(request)
    text = (home / "config.toml").read_text()
    assert SECRET not in text  # not on disk
    data = tomllib.loads(text)
    shell = data["shell_environment_policy"]
    assert shell["inherit"] == "core" and TOKEN_ENV in shell["exclude"]  # not in the model's shell
    assert TOKEN_ENV in data["mcp_servers"]["gateway"]["env_vars"]  # forwarded to the gateway only
    for cmd in (backend.build_command(request, None), backend.build_command(request, "th-1")):
        assert not any(SECRET in part for part in cmd)  # not on a command line


async def test_claude_tools_never_see_the_token(make_config, exchange, fake_backend, clock, skills_root,
                                               monkeypatch):
    request = await _captured_request(make_config, exchange, fake_backend, clock, skills_root, monkeypatch)
    options = ClaudeBackend(BackendConfig(kind="claude")).build_options(request, None)
    assert options.env[TOKEN_ENV] == ""  # blanked for the CLI and everything it runs
    assert "Bash" not in options.tools
    mcp_file = Path(options.mcp_servers)
    assert json.loads(mcp_file.read_text())["mcpServers"]["gateway"]["env"][TOKEN_ENV] == SECRET
    assert os.stat(mcp_file).st_mode & 0o777 == 0o600
    state = request.extra["state_dir"]
    assert f"Read(/{Path(state).resolve()}/claude/**)" in options.disallowed_tools
    assert f"Read(/{Path(state).resolve()}/*.db)" in options.disallowed_tools
    assert all(SECRET not in str(value) for value in (options.system_prompt, options.allowed_tools, options.add_dirs))


def test_backends_started_without_secret_env_still_hide_tokens(tmp_path: Path, monkeypatch):
    """E.g. the gateway running a `lean_author` backend from its own (token-bearing) environment."""
    from pxc.agents.common import secret_env_names
    from pxc.core.backend import TurnRequest
    monkeypatch.setenv("PXC_EXCHANGE_TOKEN_X", "tok-x")
    ws = tmp_path / "state" / "bob" / "workspace"
    ws.mkdir(parents=True)
    request = TurnRequest(role="lean_author", session_key="bob:ng_00000000000a:lean_author", prompt="p",
                          workspace=ws, extra={"state_dir": str(ws.parent)})
    assert "PXC_EXCHANGE_TOKEN_X" in secret_env_names(request)
    codex = CodexBackend(BackendConfig(kind="codex"))
    assert "PXC_EXCHANGE_TOKEN_X" not in codex.build_env(request, tmp_path / "home")
    data = tomllib.loads((codex.prepare_home(request) / "config.toml").read_text())
    assert "PXC_EXCHANGE_TOKEN_X" in data["shell_environment_policy"]["exclude"]
    options = ClaudeBackend(BackendConfig(kind="claude")).build_options(request, None)
    assert options.env["PXC_EXCHANGE_TOKEN_X"] == ""
