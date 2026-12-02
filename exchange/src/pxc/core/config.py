"""Configuration files (TOML) for servers and agents, plus .env loading."""
from __future__ import annotations

import os
import subprocess
import tomllib
from pathlib import Path
from typing import Any, Literal

from pydantic import Field, model_validator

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
    """The Dovetail library: the repository root, one level above `exchange/` (read-only reference)."""
    return Path(os.environ.get("PXC_DOVETAIL_SOURCE", PROJECT_ROOT.parent))


def library_commit(source: Path) -> str:
    """The latest commit changing library-side files, excluding the generated source inventory.

    Commits that only touch the exchange keep the same pin, so `work/dovetail` stays valid."""
    done = subprocess.run(["git", "-C", str(source), "log", "-1", "--format=%H", "--", ".",
                           ":(exclude)exchange", ":(exclude)source-manifest.sha256"],
                          text=True, capture_output=True)
    if done.returncode or not done.stdout.strip():
        raise RuntimeError(f"cannot find the library commit of {source}: {done.stderr.strip()}")
    return done.stdout.strip()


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
    url: str
    token_env: str


class BackendConfig(Model):
    kind: str
    model: str | None = None
    timeout_s: int = 3600
    options: dict[str, Any] = Field(default_factory=dict)


class AgentConfig(Model):
    """A party's agent TOML. `lean = "none"` runs a client without Lean or a Dovetail checkout (no
    `pxc setup-dovetail`): its gateway then accepts only packages its trusted library vouches for, and
    refuses hand-written specs."""

    agent_id: str
    role: Literal["client", "provider"]
    state_dir: Path
    policy: Policy
    exchanges: list[ExchangeEndpoint]
    library_url: str | None = None
    executors: list[ExecutorRef] = Field(default_factory=list)
    backends: dict[str, BackendConfig]
    poll_timeout_s: int = 50
    lean: Literal["local", "none"] = "local"

    @model_validator(mode="after")
    def _lean_none_is_for_clients(self) -> AgentConfig:
        if self.lean == "none":
            if self.role != "client":
                raise ValueError('lean = "none" is for clients only: a provider must check its own packages')
            if self.policy.acceptance is not None:
                raise ValueError('lean = "none" cannot check policy.acceptance (it runs Lean); remove one of them')
            if not self.policy.trusted_libraries:
                raise ValueError('lean = "none" needs policy.trusted_libraries: without Lean, a package can '
                                 "only be accepted when a trusted library vouches for it")
        return self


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
