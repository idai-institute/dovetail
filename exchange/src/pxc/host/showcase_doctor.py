"""Read-only deployment preflight; readiness never grants verification or model-account validity."""
from __future__ import annotations

import asyncio
import importlib.util
import os
import shutil
import sqlite3
import time
from pathlib import Path

from pxc.core.config import executor_token_env, load_agent_config
from pxc.core.mcp_client import McpClient
from pxc.dovetail.errors import require

from .world import CLIENT, PROVIDER, load_host


def backend_checks(agent):
    backend = agent.backends["negotiator"]
    if backend.kind == "scripted":
        return []
    if backend.kind == "claude":
        return [("model_runtime", importlib.util.find_spec("claude_agent_sdk") is not None,
                 "Install exchange with its claude extra."),
                ("model_credentials", bool(os.environ.get("ANTHROPIC_API_KEY")), "Set ANTHROPIC_API_KEY.")]
    from pxc.agents.backends.codex import local_auth_json, resolve_codex_bin, resolve_provider
    options = dict(backend.options)
    if backend.kind == "axonhub":
        options.setdefault("provider", "axonhub")
    binary = resolve_codex_bin(options)
    provider = resolve_provider(options)
    if provider:
        credentials = bool(os.environ.get(provider.env_key))
        hint = f"Set {provider.env_key} for the configured model endpoint."
    else:
        source = local_auth_json(options)
        stored = agent.state_dir / "codex" / "auth.json"
        credentials = bool(os.environ.get(options.get("api_key_env", "CODEX_API_KEY"))) or any(
            path is not None and path.is_file() and path.stat().st_size > 0 for path in (source, stored))
        hint = "Authenticate Codex locally or set the backend's configured API key environment variable."
    return [("model_runtime", shutil.which(binary) is not None, "Install Codex or set PXC_CODEX_BIN to its executable."),
            ("model_credentials", credentials, hint)]


async def diagnose(root: Path, *, online=False):
    from .showcase import read
    config = read(root / "showcase.json")
    checks = []

    def add(name, ok, hint="", role=None):
        checks.append({"check": name, "ok": bool(ok), "role": role, "hint": "" if ok else hint})

    add("private_directory", root.stat().st_mode & 0o077 == 0, "Restrict the showcase directory to its owner.")
    if config["lean"] == "real":
        workspace = Path(load_host(root / "host.toml").dovetail_workspace or "")
        add("checking_workspace", (workspace / ".lake/build/bin/dovetail-audit").is_file()
            and (workspace / "lean-toolchain").is_file(), "Run dovetail showcase setup with the configured workspace.")
    for actor, role in ((CLIENT, "client"), (PROVIDER, "provider")):
        agent = load_agent_config(root / "agents" / (actor + ".toml"))
        for name, ok, hint in backend_checks(agent):
            add(name, ok, hint, role)
        used = 0
        database = agent.state_dir / "runner.db"
        if database.is_file():
            connection = sqlite3.connect(database.as_uri() + "?mode=ro", uri=True)
            try:
                used = connection.execute("SELECT COUNT(*) FROM turns").fetchone()[0]
            finally:
                connection.close()
        if config["backend"] != "scripted":
            add("model_turn_budget", used < config["max_turns"], "The durable model turn budget is exhausted.", role)
        secret_path = root / "secrets" / (actor + ".env")
        add("private_credentials", secret_path.is_file() and not secret_path.is_symlink()
            and secret_path.stat().st_mode & 0o077 == 0, "Restore owner-only participant credentials.", role)
        if online and checks[-1]["ok"]:
            secrets = dict(line.split("=", 1) for line in secret_path.read_text().splitlines() if "=" in line)
            endpoints = [("exchange", agent.exchanges[0].url, agent.exchanges[0].token_env, "exchange_id", agent.exchanges[0].exchange_id),
                         ("executor", agent.executors[0].url,
                          executor_token_env(actor, agent.executors[0].executor_id), "executor_id", agent.executors[0].executor_id)]
            for name, url, token_env, identity_key, identity in endpoints:
                try:
                    require(bool(secrets.get(token_env)), "showcase_credentials_missing", "Missing participant token.")
                    async with asyncio.timeout(5):
                        async with McpClient(url, token=secrets[token_env], timeout_s=3) as client:
                            value = await client.call("whoami")
                            require(value.get("agent_id") == actor and value.get(identity_key) == identity,
                                    "showcase_identity_invalid", "Unexpected service or participant identity.")
                except Exception as error:
                    add(name, False, f"Start the provider and check its service configuration ({type(error).__name__}).", role)
                else:
                    add(name, True, role=role)
    result = {"ready": all(check["ok"] for check in checks), "checked_at": time.time(), "online": online,
              "agent_mode": config.get("agent_mode", "scripted-rehearsal"), "lean": config["lean"], "checks": checks,
              "boundary": "Checks credential presence and service availability, not model account validity or proof correctness."}
    require(result["ready"], "showcase_not_ready", "Resolve the failed preflight checks before presenting.", **result)
    return result
