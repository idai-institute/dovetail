import json
import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import pytest

from pxc.agents.backends.claude import ClaudeBackend
from pxc.agents.common import gateway_spec
from pxc.core.backend import TurnRequest
from pxc.core.config import BackendConfig


@pytest.fixture(autouse=True)
def _no_dotenv(monkeypatch):
    """run_turn loads the project's .env; keep real credentials out of the test process."""
    monkeypatch.setattr("pxc.agents.backends.claude.load_env", lambda *a, **k: {})


# Stand-ins named like the SDK's message classes (the backend dispatches on class names).
@dataclass
class SystemMessage:
    subtype: str
    data: dict[str, Any]


@dataclass
class TextBlock:
    text: str


@dataclass
class AssistantMessage:
    content: list[Any]
    model: str = "claude-opus-5-5"
    session_id: str | None = None


@dataclass
class ResultMessage:
    subtype: str
    is_error: bool
    session_id: str
    result: str | None = None
    num_turns: int = 1
    total_cost_usd: float | None = 0.01
    usage: dict[str, Any] = field(default_factory=lambda: {"input_tokens": 12, "output_tokens": 4})
    errors: list[str] | None = None


class FakeQuery:
    def __init__(self, script):
        self.script = script
        self.calls: list[dict[str, Any]] = []

    def __call__(self, *, prompt: str, options: Any):
        self.calls.append({"prompt": prompt, "options": options})
        return self._gen(len(self.calls) - 1, options)

    async def _gen(self, index: int, options: Any):
        for item in self.script(index, options):
            if isinstance(item, Exception):
                raise item
            yield item


def _request(tmp_path: Path, resume: str | None = None) -> TurnRequest:
    state = tmp_path / "state" / "alice"
    ws = state / "workspace"
    ws.mkdir(parents=True, exist_ok=True)
    mine = tmp_path / "mine"
    mine.mkdir(exist_ok=True)
    return TurnRequest(role="negotiator", session_key="alice:ng_0123456789ab:negotiator", prompt="A proposal arrived.",
                       workspace=ws, mcp_servers=[gateway_spec(tmp_path / "alice.toml")], resume_session_id=resume,
                       extra={"state_dir": str(state), "writable_dirs": [str(mine)],
                              "forward_env": ["PXC_TEST_SECRET"], "system_prompt": "You are alice, CLIENT."})


def _ok(index, options):
    yield SystemMessage("init", {"session_id": "sess-A"})
    yield AssistantMessage([TextBlock("verifying")], session_id="sess-A")
    yield ResultMessage("success", False, "sess-A", result="accepted round 1")


def test_options_construction(tmp_path: Path, monkeypatch):
    monkeypatch.setenv("PXC_TEST_SECRET", "s3cret")
    backend = ClaudeBackend(BackendConfig(kind="claude", options={"max_turns": 40}), query=FakeQuery(_ok))
    request = _request(tmp_path, resume="sess-0")
    options = backend.build_options(request, "sess-0")
    assert options.model == "claude-opus-5-5"
    assert options.cwd == str(request.workspace.resolve())
    assert options.permission_mode == "dontAsk" and options.strict_mcp_config is True
    assert options.resume == "sess-0" and options.max_turns == 40
    assert "mcp__gateway__*" in options.allowed_tools and "mcp__gateway" in options.allowed_tools
    assert {"Read", "Edit", "Write", "Grep", "Glob"} <= set(options.allowed_tools)
    assert "Bash" not in options.tools and "Bash" in options.disallowed_tools
    assert options.skills == "all" and options.setting_sources == ["user", "project"]
    assert options.add_dirs == [str(tmp_path / "mine")]
    assert options.system_prompt == {"type": "preset", "preset": "claude_code", "append": "You are alice, CLIENT."}
    config_dir = tmp_path / "state" / "alice" / "claude"
    assert options.env["CLAUDE_CONFIG_DIR"] == str(config_dir)
    assert json.loads((config_dir / "settings.json").read_text())["cleanupPeriodDays"] == 365
    mcp_path = Path(options.mcp_servers)
    assert mcp_path.parent == config_dir and os.stat(mcp_path).st_mode & 0o777 == 0o600
    gateway = json.loads(mcp_path.read_text())["mcpServers"]["gateway"]
    assert gateway["type"] == "stdio" and gateway["args"][:2] == ["-m", "pxc.gateway"]
    assert gateway["env"]["PXC_TEST_SECRET"] == "s3cret"  # forwarded in a 0600 file, not on argv


def test_model_and_prompt_overrides(tmp_path: Path):
    backend = ClaudeBackend(BackendConfig(kind="claude", model="claude-sonnet-x",
                                          options={"system_prompt_mode": "replace", "tools": ["Read"]}))
    options = backend.build_options(_request(tmp_path), None)
    assert options.model == "claude-sonnet-x" and options.system_prompt == "You are alice, CLIENT."
    assert options.tools == ["Read"] and options.skills is None


async def test_run_turn_collects_result(tmp_path: Path):
    query = FakeQuery(_ok)
    result = await ClaudeBackend(BackendConfig(kind="claude"), query=query).run_turn(_request(tmp_path))
    assert result.ok and result.session_id == "sess-A" and result.final_text == "accepted round 1"
    assert result.usage["input_tokens"] == 12 and result.usage["num_turns"] == 1
    lines = Path(result.transcript_path).read_text().splitlines()
    assert json.loads(lines[0])["pxc"] == "turn" and json.loads(lines[-1])["type"] == "ResultMessage"
    assert query.calls[0]["prompt"] == "A proposal arrived." and query.calls[0]["options"].resume is None


async def test_error_result_is_not_ok(tmp_path: Path):
    def script(index, options):
        yield AssistantMessage([TextBlock("trying")], session_id="sess-B")
        yield ResultMessage("error_max_turns", True, "sess-B", errors=["max turns reached"])
    result = await ClaudeBackend(BackendConfig(kind="claude"), query=FakeQuery(script)).run_turn(_request(tmp_path))
    assert not result.ok and "error_max_turns" in result.error and result.session_id == "sess-B"


async def test_resume_failure_retries_fresh(tmp_path: Path):
    def script(index, options):
        if options.resume:
            yield RuntimeError("No conversation found with session ID: sess-old")
            return
        yield from _ok(index, options)
    query = FakeQuery(script)
    result = await ClaudeBackend(BackendConfig(kind="claude"), query=query).run_turn(_request(tmp_path, "sess-old"))
    assert result.ok and result.session_id == "sess-A"
    assert len(query.calls) == 2 and query.calls[1]["options"].resume is None
    assert "could not be resumed" in query.calls[1]["prompt"]


async def test_timeout(tmp_path: Path):
    import asyncio

    class Slow:
        def __call__(self, *, prompt, options):
            return self._gen()

        async def _gen(self):
            yield SystemMessage("init", {"session_id": "sess-C"})
            await asyncio.sleep(30)
            yield ResultMessage("success", False, "sess-C")

    request = _request(tmp_path).model_copy(update={"timeout_s": 1})
    result = await ClaudeBackend(BackendConfig(kind="claude"), query=Slow()).run_turn(request)
    assert not result.ok and result.error.startswith("timeout") and result.session_id == "sess-C"
