"""Configuration files (TOML) for servers and agents, plus .env loading."""
from __future__ import annotations

import os
import tomllib
from pathlib import Path
from typing import Any, Literal

from pydantic import Field

from .models import ExecutorRef, Model, Policy

PROJECT_ROOT = Path(__file__).resolve().parents[3]


def load_env(path: str | Path | None = None) -> dict[str, str]:
    """Load KEY=VALUE lines into os.environ without overriding variables already set.

    Backends set PXC_NO_DOTENV=1 in the model's shell so tools it runs (e.g. `pxc review`) cannot
    pick up secrets from the project .env."""
    path = Path(path) if path else PROJECT_ROOT / ".env"
    loaded: dict[str, str] = {}
    if os.environ.get("PXC_NO_DOTENV") == "1" or not path.is_file():
        return loaded
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        key, value = key.strip().removeprefix("export ").strip(), value.strip().strip("'\"")
        if key not in os.environ:
            os.environ[key] = value
            loaded[key] = value
    return loaded


def dovetail_source() -> Path:
    """The pinned submodule (read-only reference)."""
    return Path(os.environ.get("PXC_DOVETAIL_SOURCE", PROJECT_ROOT / "dovetail"))


def dovetail_workspace() -> Path:
    """The built, shared checking tree created by `pxc setup-dovetail`."""
    return Path(os.environ.get("PXC_DOVETAIL_WORKSPACE", PROJECT_ROOT / "work" / "dovetail"))


def executor_token_env(agent_id: str, executor_id: str) -> str:
    """Environment variable holding `agent_id`'s bearer token for executor `executor_id`."""
    return f"PXC_EXECUTOR_TOKEN_{agent_id}_{executor_id}".upper().replace("-", "_")


def library_token_env(agent_id: str) -> str:
    """Environment variable holding `agent_id`'s bearer token for the library (`library_submit`)."""
    return f"PXC_LIBRARY_TOKEN_{agent_id}".upper().replace("-", "_")


class ExchangeEndpoint(Model):
    exchange_id: str
    url: str  # e.g. http://127.0.0.1:8700/exchange/mcp
    token_env: str  # environment variable holding this party's bearer token for that exchange


class BackendConfig(Model):
    kind: str  # registered backend name: "codex", "claude", "workbench", "scripted", ...
    model: str | None = None
    timeout_s: int = 3600
    options: dict[str, Any] = Field(default_factory=dict)


class AgentConfig(Model):
    agent_id: str
    role: Literal["client", "provider"]
    state_dir: Path
    policy: Policy
    exchanges: list[ExchangeEndpoint]
    library_url: str | None = None
    executors: list[ExecutorRef] = Field(default_factory=list)
    # role name -> backend; roles: "negotiator", "lean_author"
    backends: dict[str, BackendConfig]
    poll_timeout_s: int = 50


class ServerConfig(Model):
    host: str = "127.0.0.1"
    port: int = 8700
    exchange_id: str = "exchange-x"
    state_dir: Path = PROJECT_ROOT / "state" / "server"
    library_catalog: Path = PROJECT_ROOT / "library" / "catalog"
    library_id: str = "pxc-library"


def load_toml(path: str | Path) -> dict[str, Any]:
    with open(path, "rb") as handle:
        return tomllib.load(handle)


def load_agent_config(path: str | Path) -> AgentConfig:
    data = load_toml(path)
    base = Path(path).resolve().parent
    state = Path(data.get("state_dir", PROJECT_ROOT / "state" / data["agent_id"]))
    data["state_dir"] = state if state.is_absolute() else (base / state).resolve()
    return AgentConfig.model_validate(data)


def load_server_config(path: str | Path | None) -> ServerConfig:
    return ServerConfig.model_validate(load_toml(path)) if path else ServerConfig()
