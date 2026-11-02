"""The agent-backend contract. Codex, Claude Agent SDK, the thesis coding workbench and scripted
drivers all implement `AgentBackend`; nothing outside `pxc.agents`/`pxc.coding` depends on which."""
from __future__ import annotations

import importlib
import re
from collections.abc import Callable
from pathlib import Path
from typing import Any, Literal, Protocol, TypeVar

from pydantic import Field

from .config import BackendConfig
from .models import Model


class McpServerSpec(Model):
    name: str
    transport: Literal["stdio", "http"]
    command: str | None = None
    args: list[str] = Field(default_factory=list)
    env: dict[str, str] = Field(default_factory=dict)
    url: str | None = None
    headers: dict[str, str] = Field(default_factory=dict)
    bearer_token_env_var: str | None = None


class TurnRequest(Model):
    role: str  # "negotiator" | "lean_author" | ...
    session_key: str  # stable per (agent, negotiation, role); used to look up resume ids
    prompt: str
    workspace: Path  # working directory; contains AGENTS.md and skills links
    mcp_servers: list[McpServerSpec] = Field(default_factory=list)
    skills_dir: Path | None = None
    resume_session_id: str | None = None
    model: str | None = None
    timeout_s: int = 3600
    extra: dict[str, Any] = Field(default_factory=dict)


class TurnResult(Model):
    ok: bool
    session_id: str | None
    final_text: str
    transcript_path: str | None = None
    usage: dict[str, Any] = Field(default_factory=dict)
    error: str | None = None


# Failures of the model provider rather than of the turn: a gateway such as AxonHub dropping the stream,
# rate limiting (429) or a 5xx. Retrying later usually succeeds, so callers retry these separately.
_UPSTREAM = re.compile(
    r"stream disconnected|stream closed before|reconnecting\.\.\.|too many requests|rate.?limit|overloaded"
    r"|service unavailable|bad gateway|gateway timeout|internal server error|connection (refused|reset)"
    r"|error sending request|\b(429|500|502|503|504|529)\b", re.IGNORECASE)


def upstream_failure(error: str | None) -> bool:
    """Whether a failed turn's error came from the model provider (transient), not from the turn itself."""
    return bool(error) and _UPSTREAM.search(error) is not None


class AgentBackend(Protocol):
    name: str

    async def run_turn(self, request: TurnRequest) -> TurnResult: ...


BackendFactory = Callable[[BackendConfig], AgentBackend]
_REGISTRY: dict[str, BackendFactory] = {}
# Modules that register the built-in kinds, imported on first use so callers need not import them.
_PROVIDERS = {"codex": "pxc.agents.backends", "axonhub": "pxc.agents.backends", "claude": "pxc.agents.backends",
              "scripted": "pxc.agents.backends", "workbench": "pxc.coding.backend"}


_F = TypeVar("_F", bound=BackendFactory)


def register_backend(kind: str) -> Callable[[_F], _F]:
    def decorate(factory: _F) -> _F:
        _REGISTRY[kind] = factory
        return factory
    return decorate


def make_backend(config: BackendConfig) -> AgentBackend:
    if config.kind not in _REGISTRY and config.kind in _PROVIDERS:
        importlib.import_module(_PROVIDERS[config.kind])
    if config.kind not in _REGISTRY:
        raise KeyError(f"unknown backend {config.kind!r}; registered: {sorted(_REGISTRY)}")
    return _REGISTRY[config.kind](config)


def registered_backends() -> list[str]:
    return sorted(_REGISTRY)
