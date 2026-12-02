"""A self-contained demo world on disk: host and executor configs, tokens, two parties.

    <root>/host.toml  executor.toml  agents/{alice,bob}.toml  secrets/<party>.env (0600)
    <root>/state/{server,executor,alice,bob}/...   <root>/fake-dovetail/ (fake Lean only)

Tokens live only in `secrets/*.env`, never in the project `.env`: a party's runner loads its own
file and hands the tokens to its gateway process alone.
"""
from __future__ import annotations

import json
import os
import tomllib
from pathlib import Path
from typing import Any, Literal

from pydantic import Field

from ..core.auth import TokenStore
from ..core.config import PROJECT_ROOT, executor_token_env
from ..core.db import Database
from ..core.models import Model

CLIENT, PROVIDER, EXECUTOR = "alice", "bob", "exec1"
DATASET = [
    {"name": "Ada", "age": "36", "country": "CH", "salary": "120000", "diagnosis": "none"},
    {"name": "Bo", "age": "15", "country": "SE", "salary": "0", "diagnosis": "asthma"},
    {"name": "Cy", "age": "52", "country": "CH", "salary": "98000", "diagnosis": "diabetes"},
]
QUERIES = [["name", "age"], ["name", "salary"]]


class HostExchange(Model):
    exchange_id: str
    prefix: str
    db: str


class ExecutorHost(Model):
    executor_id: str = EXECUTOR
    host: str = "127.0.0.1"
    port: int = 8710
    db: str
    exchanges: list[str] = Field(default_factory=list)
    lean: Literal["real", "fake"] = "real"
    secrets: str


class HostConfig(Model):
    host: str = "127.0.0.1"
    port: int = 8700
    exchanges: list[HostExchange]
    library_catalog: str = str(PROJECT_ROOT / "library" / "catalog")
    library_id: str = "pxc-library"
    library_root: str | None = None
    providers: list[str] = Field(default_factory=list)
    secrets: list[str] = Field(default_factory=list)
    lean: Literal["real", "fake"] = "real"
    dovetail_workspace: str | None = None
    open_registration: int = 0
    shared_agents: list[str] = Field(default_factory=list)
    trial_agent: str | None = None

    def shared_ids(self) -> frozenset[str]:
        """Ids anyone may use with a self-made token: `shared_agents` plus the hosted `/try` client."""
        return frozenset(self.shared_agents) | ({self.trial_agent} if self.trial_agent else set())


def token_env(agent: str, exchange_id: str) -> str:
    return f"PXC_TOKEN_{agent}_{exchange_id}".upper().replace("-", "_")


def load_secrets(path: str | Path) -> dict[str, str]:
    """Load a secrets env file into os.environ (overriding: each file belongs to one party)."""
    loaded = {}
    for line in Path(path).read_text().splitlines():
        if "=" in line and not line.lstrip().startswith("#"):
            key, value = line.split("=", 1)
            os.environ[key.strip()] = loaded[key.strip()] = value.strip()
    return loaded


def _toml_value(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        return repr(value)
    if isinstance(value, str):
        return json.dumps(value)
    if isinstance(value, list):
        return "[" + ", ".join(_toml_value(v) for v in value) + "]"
    if isinstance(value, dict):
        return "{ " + ", ".join(f"{json.dumps(k)} = {_toml_value(v)}" for k, v in value.items()) + " }"
    raise TypeError(value)


def to_toml(data: dict[str, Any]) -> str:
    """Minimal TOML writer for our configs: scalars first, then tables and arrays of tables."""
    lines: list[str] = []

    def emit(table: dict[str, Any], prefix: str) -> None:
        table = {k: v for k, v in table.items() if v is not None}
        scalars = {k: v for k, v in table.items()
                   if not isinstance(v, dict) and not (isinstance(v, list) and v and isinstance(v[0], dict))}
        for key, value in scalars.items():
            lines.append(f"{key} = {_toml_value(value)}")
        for key, value in table.items():
            name = f"{prefix}{key}"
            if isinstance(value, dict):
                lines.extend(["", f"[{name}]"])
                emit(value, name + ".")
            elif isinstance(value, list) and value and isinstance(value[0], dict):
                for item in value:
                    lines.extend(["", f"[[{name}]]"])
                    emit(item, name + ".")

    emit(data, "")
    return "\n".join(lines) + "\n"


def write_secrets(path: Path, values: dict[str, str]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"{k}={v}\n" for k, v in sorted(values.items())))
    os.chmod(path, 0o600)


def negotiator_backend(backend: str, lean: str, scripts: Path | None, model: str | None,
                       extra_options: dict[str, Any] | None = None) -> dict[str, Any]:
    options: dict[str, Any] = {"retry_backoff_s": 5, **(extra_options or {})}
    if lean == "fake":
        options["gateway_args"] = ["--fake-lean"]
    if backend == "scripted":
        assert scripts is not None, "scripted backend needs a scenario scripts dir"
        options["scripts"] = str(scripts)
    out: dict[str, Any] = {"kind": backend, "timeout_s": 7200, "options": options}
    if model:
        out["model"] = model
    return out


def init_world(root: Path, *, backend: str = "scripted", lean: Literal["real", "fake"] = "real",
               scripts: Path | None = None, port: int = 8700, executor_port: int = 8710,
               provider_exchanges: tuple[str, ...] = ("exchange-x",),
               client_policy: dict[str, Any] | None = None, provider_policy: dict[str, Any] | None = None,
               model: str | None = None, lean_author: dict[str, Any] | None = None,
               dataset: list[dict[str, str]] | None = None, queries: list[list[str]] | None = None,
               extra_inputs: dict[str, dict[str, Any]] | None = None,
               backend_options: dict[str, Any] | None = None,
               party_backends: dict[str, dict[str, Any]] | None = None, public_url: str | None = None) -> Path:
    """Create the world under `root` (must be new or empty) and return the host.toml path.

    `party_backends` maps an agent id to its own negotiator backend, `{"backend", "model", "options",
    "scripts"}`, overriding `backend`, `model`, `backend_options` and `scripts` for that party. `extra_inputs` adds
    private input files: agent id -> {input name: value}, written as `state/<agent>/inputs/<name>.json` next to
    the data-access defaults (`dataset.json`, `queries.json`).

    `public_url` (e.g. `https://host.example`) is where a reverse proxy publishes the world: `/exchange*` and
    `/library/*` reach the host, `/executor/*` the executor. Every URL a party or the executor uses is then
    the public one, because an agreement names its executor and a run names its exchange by URL, and a
    party's gateway and the executor refuse a URL other than the one they were configured with. The
    processes still listen on 127.0.0.1 (`port`, `executor_port`)."""
    root = root.resolve()
    root.mkdir(parents=True, exist_ok=True)
    exchanges = ["exchange-x", "exchange-y"]
    base = public_url.rstrip("/") if public_url else f"http://127.0.0.1:{port}"
    urls = {"exchange-x": f"{base}/exchange/mcp", "exchange-y": f"{base}/exchange-y/mcp"}
    executor_url = f"{base}/executor/mcp" if public_url else f"http://127.0.0.1:{executor_port}/executor/mcp"
    secrets: dict[str, dict[str, str]] = {CLIENT: {}, PROVIDER: {}, EXECUTOR: {}}

    host_exchanges = []
    for exchange_id in exchanges:
        db_path = root / "state" / "server" / f"{exchange_id}.db"
        tokens = TokenStore(Database(db_path))
        for agent in (CLIENT, PROVIDER, EXECUTOR):
            secrets[agent][token_env(agent, exchange_id)] = tokens.issue(agent)
        host_exchanges.append(HostExchange(exchange_id=exchange_id, db=str(db_path),
                                           prefix="/exchange" if exchange_id == "exchange-x" else "/exchange-y"))
    executor_db = root / "state" / "executor" / "executor.db"
    executor_tokens = TokenStore(Database(executor_db))
    for agent in (CLIENT, PROVIDER):
        secrets[agent][executor_token_env(agent, EXECUTOR)] = executor_tokens.issue(agent)
    for agent, values in secrets.items():
        write_secrets(root / "secrets" / f"{agent}.env", values)

    fake_dovetail = root / "fake-dovetail"
    host = HostConfig(port=port, exchanges=host_exchanges, providers=[str(root / "agents" / f"{PROVIDER}.toml")],
                      secrets=[str(root / "secrets" / f"{PROVIDER}.env")], lean=lean,
                      dovetail_workspace=str(fake_dovetail) if lean == "fake" else None)
    executor = ExecutorHost(port=executor_port, db=str(executor_db), lean=lean,
                            secrets=str(root / "secrets" / f"{EXECUTOR}.env"),
                            exchanges=[f"{urls[x]}={token_env(EXECUTOR, x)}" for x in exchanges])
    (root / "host.toml").write_text(to_toml(host.model_dump(mode="json")))
    (root / "executor.toml").write_text(to_toml(executor.model_dump(mode="json")))

    parties = {
        CLIENT: ("client", exchanges, {"require_human_review": "non_library",
                                       "preferred_exchanges": ["exchange-x", "exchange-y"],
                                       **(client_policy or {})}),
        PROVIDER: ("provider", list(provider_exchanges), {"allowed_families": None, **(provider_policy or {})}),
    }
    for agent, (role, listed, policy) in parties.items():
        own = (party_backends or {}).get(agent)
        negotiator = negotiator_backend(own["backend"], lean, own.get("scripts"), own.get("model"), own.get("options")) \
            if own else negotiator_backend(backend, lean, scripts, model, backend_options)
        backends: dict[str, Any] = {"negotiator": negotiator}
        if lean_author:
            backends["lean_author"] = lean_author
        config = {
            "agent_id": agent, "role": role, "state_dir": str(root / "state" / agent),
            "library_url": f"{base}/library/mcp",
            "exchanges": [{"exchange_id": x, "url": urls[x], "token_env": token_env(agent, x)} for x in listed],
            "executors": [{"executor_id": EXECUTOR, "url": executor_url}],
            "policy": {"agent_id": agent, "trusted_libraries": ["pxc-library"], "trusted_executors": [EXECUTOR],
                       **policy},
            "backends": backends,
            "poll_timeout_s": 5,
        }
        config["policy"] = {k: v for k, v in config["policy"].items() if v is not None}
        path = root / "agents" / f"{agent}.toml"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(to_toml(config))
    inputs = root / "state"
    (inputs / PROVIDER / "inputs").mkdir(parents=True, exist_ok=True)
    (inputs / PROVIDER / "inputs" / "dataset.json").write_text(json.dumps(DATASET if dataset is None else dataset, indent=1))
    (inputs / CLIENT / "inputs").mkdir(parents=True, exist_ok=True)
    (inputs / CLIENT / "inputs" / "queries.json").write_text(json.dumps(QUERIES if queries is None else queries))
    for agent, files in (extra_inputs or {}).items():
        (inputs / agent / "inputs").mkdir(parents=True, exist_ok=True)
        for name, value in files.items():
            (inputs / agent / "inputs" / f"{name}.json").write_text(json.dumps(value))
    return root / "host.toml"


def load_host(path: str | Path) -> HostConfig:
    with open(path, "rb") as handle:
        return HostConfig.model_validate(tomllib.load(handle))


def load_executor(path: str | Path) -> ExecutorHost:
    with open(path, "rb") as handle:
        return ExecutorHost.model_validate(tomllib.load(handle))
