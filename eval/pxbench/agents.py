"""Model "brains" for the A2A arms: pxc's Codex backend routed through AxonHub, with one MCP server.

The A2A agents get no shell, web, browser, image, sub-agent or goal tools: their only tools are the
MCP server of their arm (messaging, data access, program execution). pxc's own agents keep the shell
they have in production; out-of-band file reads are detected in the transcripts instead.

A turn that fails because of AxonHub (dropped streams, 429, 5xx: `upstream_failure`) is retried with a
doubling backoff, resuming the session it left, like pxc's agent runner does for its own turns; the tokens
of every attempt are counted.
"""
from __future__ import annotations

import asyncio
import logging
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pxc.agents.backends.codex import AxonHubBackend
from pxc.core.backend import McpServerSpec, TurnRequest, TurnResult, upstream_failure
from pxc.core.config import BackendConfig

log = logging.getLogger(__name__)
EVAL_DIR = Path(__file__).resolve().parents[1]
REASONING_EFFORT = "medium"
NO_EXTRA_TOOLS = {
    "features.shell_tool": False, "features.unified_exec": False, "features.multi_agent": False,
    "features.goals": False, "features.browser_use": False, "features.computer_use": False,
    "features.image_generation": False, "features.apps": False, "web_search": "disabled",
}


def tool_server(module: str, env: dict[str, str], name: str) -> McpServerSpec:
    """A stdio MCP server running `python -m pxbench.<module>` with `env`."""
    return McpServerSpec(name=name, transport="stdio", command=sys.executable, args=["-m", f"pxbench.{module}"],
                         env={"PYTHONPATH": str(EVAL_DIR), **env})


@dataclass
class Brain:
    agent: str
    model: str
    root: Path  # <episode>/<agent>: workspace/ and state/ below it
    system_prompt: str
    mcp: McpServerSpec
    timeout_s: int = 2400
    max_upstream_attempts: int = 8
    upstream_backoff_s: float = 30
    upstream_backoff_max_s: float = 600
    usage: dict[str, int] = field(default_factory=dict)
    transcripts: list[str] = field(default_factory=list)
    upstream_failures: list[str] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.workspace.mkdir(parents=True, exist_ok=True)
        self.state.mkdir(parents=True, exist_ok=True)
        self.backend = AxonHubBackend(BackendConfig(kind="axonhub", model=self.model, timeout_s=self.timeout_s,
                                                    options={"reasoning_effort": REASONING_EFFORT,
                                                             "config_overrides": NO_EXTRA_TOOLS,
                                                             "mcp_tool_timeout_s": 3600}))

    @property
    def workspace(self) -> Path:
        return self.root / "workspace"

    @property
    def state(self) -> Path:
        return self.root / "state"

    async def turn(self, prompt: str, session_key: str, resume: str | None = None) -> TurnResult:
        """One turn; retried (resuming its session) while it fails because of the model provider."""
        result = await self._attempt(prompt, session_key, resume)
        for attempt in range(1, self.max_upstream_attempts):
            if result.ok or not upstream_failure(result.error):
                break
            self.upstream_failures.append(result.error or "")
            delay = min(self.upstream_backoff_s * 2 ** (attempt - 1), self.upstream_backoff_max_s)
            log.warning("%s: upstream failure, retry %d in %.0fs: %s", self.agent, attempt, delay,
                        (result.error or "")[:200])
            await asyncio.sleep(delay)
            if result.session_id:
                resume = result.session_id
                retry = (f"Your previous turn was cut off by a model-provider error ({(result.error or '')[:200]}). "
                         "Check what was already done before repeating actions, then continue with this "
                         f"message:\n\n{prompt}")
            else:
                retry = prompt
            result = await self._attempt(retry, session_key, resume)
        return result

    async def _attempt(self, prompt: str, session_key: str, resume: str | None) -> TurnResult:
        request = TurnRequest(role="negotiator", session_key=session_key, prompt=prompt, workspace=self.workspace,
                              mcp_servers=[self.mcp], resume_session_id=resume, model=self.model,
                              timeout_s=self.timeout_s,
                              extra={"state_dir": str(self.state), "system_prompt": self.system_prompt,
                                     "forward_env": [], "secret_env": [], "writable_dirs": []})
        result = await self.backend.run_turn(request)
        for key, value in result.usage.items():
            if isinstance(value, int):
                self.usage[key] = self.usage.get(key, 0) + value
        if result.transcript_path:
            self.transcripts.append(result.transcript_path)
        return result


def usage_summary(*brains: Brain) -> dict[str, Any]:
    total: dict[str, int] = {}
    for brain in brains:
        for key, value in brain.usage.items():
            total[key] = total.get(key, 0) + value
    return total
