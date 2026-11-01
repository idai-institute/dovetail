"""Importing this package registers the agent backends: `codex`, `axonhub`, `claude`, `scripted`.

Agent TOML (one backend per role; `negotiator` is required, `lean_author` is used by the gateway):

    [backends.negotiator]            # Codex CLI (default); per-agent CODEX_HOME = state/<agent>/codex
    kind = "codex"
    model = "gpt-5-codex"            # optional; else Codex's own default
    timeout_s = 3600
    options = { reasoning_effort = "high", api_key_env = "OPENAI_API_KEY" }

    [backends.negotiator]            # Codex through an AxonHub gateway (AXONHUB_API_KEY, AXONHUB_BASE_URL)
    kind = "axonhub"                 # = kind "codex" with options.provider = "axonhub"
    model = "gpt-6-sol"

    [backends.negotiator]            # Claude Agent SDK; CLAUDE_CONFIG_DIR = state/<agent>/claude
    kind = "claude"
    model = "claude-opus-5-5"
    options = { max_turns = 60 }

    [backends.negotiator]            # deterministic, no model
    kind = "scripted"
    options = { scripts = "../scripts/scripted" }   # relative to the agent TOML

Runner options on the negotiator: `wake_on`, `max_attempts`, `retry_backoff_s`, `forward_env`,
`gateway_args` (e.g. `["--fake-lean"]` for demos without Lean).

Other areas register more (the `workbench` backend lives in `pxc.coding.backend`); `load_backend_plugins`
imports those too, plus any module named in `PXC_BACKEND_MODULES` (comma separated) or in a
backend's `options["module"]`.
"""
from __future__ import annotations

import importlib
import logging
import os

from pxc.core.backend import AgentBackend, make_backend, registered_backends
from pxc.core.config import BackendConfig

from . import claude, codex, scripted  # noqa: F401  (registration side effects)

log = logging.getLogger(__name__)

PLUGIN_MODULES = ("pxc.coding.backend",)


def load_backend_plugins(extra: tuple[str, ...] = ()) -> list[str]:
    names = [*PLUGIN_MODULES, *(m.strip() for m in os.environ.get("PXC_BACKEND_MODULES", "").split(",")
                                if m.strip()), *extra]
    for name in names:
        try:
            importlib.import_module(name)
        except ImportError as error:
            log.debug("backend plugin %s not loaded: %s", name, error)
    return registered_backends()


def build_backend(config: BackendConfig) -> AgentBackend:
    """`make_backend`, after importing the module that registers `config.kind` if needed."""
    if config.kind not in registered_backends():
        module = config.options.get("module")
        load_backend_plugins((module,) if module else ())
    return make_backend(config)


__all__ = ["build_backend", "load_backend_plugins", "registered_backends"]
