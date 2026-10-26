"""Live smoke tests against real model backends. Skipped unless PXC_LIVE=1 (they cost tokens).

    PXC_LIVE=1 .venv/bin/python -m pytest tests/agents/test_agents_live.py -q -s
Codex needs credentials in the test CODEX_HOME: set PXC_LIVE_CODEX_AUTH_JSON to an auth.json, or
OPENAI_API_KEY (passed as CODEX_API_KEY). Claude needs ANTHROPIC_API_KEY (from .env)."""
import os
import shutil
from pathlib import Path

import pytest

from pxc.agents.backends.claude import ClaudeBackend
from pxc.agents.backends.codex import CodexBackend
from pxc.core.backend import TurnRequest
from pxc.core.config import BackendConfig, load_env

pytestmark = [pytest.mark.live,
              pytest.mark.skipif(os.environ.get("PXC_LIVE") != "1", reason="set PXC_LIVE=1 to call real models")]


def _request(tmp_path: Path) -> TurnRequest:
    ws = tmp_path / "state" / "live" / "workspace"
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "AGENTS.md").write_text("You are a test agent. Answer briefly.\n")
    return TurnRequest(role="negotiator", session_key="live:ng_000000000001:negotiator",
                       prompt="Reply with exactly the word PONG.", workspace=ws, timeout_s=300,
                       extra={"state_dir": str(ws.parent)})


async def test_codex_live(tmp_path: Path):
    load_env()
    request = _request(tmp_path)
    if os.environ.get("PXC_LIVE_CODEX_AUTH_JSON"):
        home = tmp_path / "state" / "live" / "codex"
        home.mkdir(parents=True)
        shutil.copyfile(os.environ["PXC_LIVE_CODEX_AUTH_JSON"], home / "auth.json")
    backend = CodexBackend(BackendConfig(kind="codex", options={"api_key_env": "OPENAI_API_KEY"}))
    first = await backend.run_turn(request)
    assert first.ok, first.error
    assert first.session_id and "PONG" in first.final_text.upper()
    again = await backend.run_turn(request.model_copy(update={"resume_session_id": first.session_id,
                                                              "prompt": "Again, the same word."}))
    assert again.ok and again.session_id == first.session_id, again.error


async def test_claude_live(tmp_path: Path):
    load_env()
    if not os.environ.get("ANTHROPIC_API_KEY"):
        pytest.skip("ANTHROPIC_API_KEY not set")
    backend = ClaudeBackend(BackendConfig(kind="claude", options={"max_turns": 2}))
    first = await backend.run_turn(_request(tmp_path))
    assert first.ok and "PONG" in first.final_text.upper(), first.error
    again = await backend.run_turn(_request(tmp_path).model_copy(update={"resume_session_id": first.session_id}))
    assert again.ok, again.error
