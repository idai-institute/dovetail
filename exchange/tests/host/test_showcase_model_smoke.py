"""Opt-in real Codex-to-MCP smoke; fake Lean makes this transport evidence only."""
from __future__ import annotations

import asyncio
import json
import os
import subprocess
import sys
import time

import pytest

from pxc.core.config import load_agent_config
from pxc.core.mcp_client import McpClient

pytestmark = [pytest.mark.live, pytest.mark.skipif(os.environ.get("PXC_LIVE_SHOWCASE") != "1",
                                                  reason="set PXC_LIVE_SHOWCASE=1 to spend model tokens")]


def test_codex_registers_provider_through_dovetail(tmp_path, monkeypatch):
    if source := os.environ.get("PXC_LIVE_CODEX_AUTH_JSON"):
        monkeypatch.setenv("PXC_CODEX_AUTH_JSON", source)
    root = tmp_path / "world"
    command = [sys.executable, "-m", "pxc.dovetail.cli", "showcase"]
    options = ["--model", os.environ["PXC_LIVE_MODEL"]] if os.environ.get("PXC_LIVE_MODEL") else []
    result = subprocess.run([*command, "init", "--dir", str(root), "--mode", "library", "--lean", "fake",
                             "--max-turns", "1", "--turn-timeout", "120", "--accept-demo-assumptions", *options],
                            capture_output=True, timeout=30)
    assert result.returncode == 0, "Could not initialize the private model smoke environment"
    path = root / "provider.log"
    with path.open("w") as output:
        process = subprocess.Popen([*command, "agent", "provider", "--dir", str(root), "--timeout", "150"],
                                   stdout=output, stderr=output)
        try:
            deadline, record = time.monotonic() + 140, None
            while time.monotonic() < deadline:
                for line in path.read_text().splitlines():
                    try:
                        item = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    if item.get("event") == "turn" and item.get("trigger") == "startup":
                        record = item
                if record or process.poll() is not None:
                    break
                time.sleep(0.5)
            assert record and record["ok"], "The bounded live model startup did not complete successfully"
            assert record["usage"].get("mcp_tool_calls", 0) >= 1, "No real MCP call was observed"

            async def registered():
                agent = load_agent_config(root / "agents/alice.toml")
                endpoint = agent.exchanges[0]
                secrets = dict(line.split("=", 1) for line in (root / "secrets/alice.env").read_text().splitlines())
                async with McpClient(endpoint.url, token=secrets[endpoint.token_env]) as client:
                    return await client.call("list_providers")

            cards = asyncio.run(registered())
            assert any(card["agent_id"] == "bob" for card in cards["providers"]), "The exchange did not retain the provider's registration"
        finally:
            process.terminate()
            try:
                process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=10)
