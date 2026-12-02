"""The provider host: exchanges and the library on one server, plus the provider's own runner.

The exchange and library stay logically separate MCP servers with their own databases; they only
share the process and port with the provider (the user's convention for the demo). The executor is
a separate app (`build_executor_app`) because it runs Lean and the exchange must stay light.
"""
from __future__ import annotations

import asyncio
import json
import os
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from starlette.applications import Starlette
from starlette.routing import Route

from ..core.clock import Clock
from ..core.config import load_agent_config
from ..core.fakes import FakeLeanToolkit
from ..core.hosting import Mounted, build_app
from ..core.lean_api import LeanToolkit
from ..core.models import ExecutableBuild, Package, RunResult
from ..exchange.server import ExchangeServer
from ..exchange.server import build_server as build_exchange
from ..executor.exchange_reader import ExchangeRegistry
from ..executor.server import ExecutorServer
from ..executor.server import build_server as build_executor
from ..library.service import Library, mount_rest
from .trial import Trial, origin, trial_config
from .trial import build_routes as build_trial_routes
from .trial import wrap as trial_wrap
from .world import ExecutorHost, HostConfig, load_secrets


@dataclass
class Host:
    app: Starlette
    exchanges: dict[str, ExchangeServer]
    runners: list[Any] = field(default_factory=list)


FAKE_OUTPUT = "fake Lean: use --lean real to execute"


class DemoFakeLean(FakeLeanToolkit):
    """Fake Lean for fast demos: nothing is compiled or executed, and outputs say so. A built package's runs
    print that note in every output slot the package declares, so any package's runs complete (a data-access
    package's single slot is `answers`)."""

    def build_executable(self, package: Package, package_sha256: str, timeout_s: int = 3600) -> ExecutableBuild:
        slots = list(package.io.outputs) if package.io and package.io.outputs else ["answers"]
        self.run_outputs.setdefault(package.entrypoint or "", json.dumps({slot: FAKE_OUTPUT for slot in slots}))
        return super().build_executable(package, package_sha256, timeout_s)

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        self.run_outputs.setdefault(entrypoint, json.dumps({"answers": FAKE_OUTPUT}))
        return super().run_entrypoint(entrypoint, stdin, timeout_s, env)


def make_lean(kind: str, workspace: str | None = None) -> LeanToolkit:
    if kind == "fake":
        return DemoFakeLean(Path(workspace or "fake-dovetail"))
    from ..lean.toolkit import LeanToolkit as RealToolkit
    return RealToolkit(Path(workspace) if workspace else None)


def build_host(config: HostConfig, *, clock: Clock | None = None, run_providers: bool = True,
               stop: asyncio.Event | None = None) -> Host:
    if config.dovetail_workspace:
        os.environ["PXC_DOVETAIL_WORKSPACE"] = config.dovetail_workspace
    providers = {load_agent_config(path).agent_id for path in config.providers}
    if providers & config.shared_ids():
        raise ValueError(f"shared_agents / trial_agent must not be a provider: {sorted(providers & config.shared_ids())}")
    exchanges = {x.exchange_id: build_exchange(x.db, x.exchange_id, clock) for x in config.exchanges}
    for exchange in exchanges.values():
        exchange.tokens.open_registration = config.open_registration
        exchange.tokens.shared = config.shared_ids()
    mounts = [Mounted(x.prefix, exchanges[x.exchange_id].mcp, wrap=exchanges[x.exchange_id].wrap_with_api)
              for x in config.exchanges]
    library = Library(Path(config.library_root) if config.library_root else None,
                      catalog_dir=Path(config.library_catalog), library_id=config.library_id)
    mounts.append(library.mounted("/library"))
    background: list[Callable[[], Any]] = [ex.sweeper for ex in exchanges.values()]
    background.append(library.background)
    runners: list[Any] = []
    if run_providers:
        from ..agents.runner import AgentRunner
        for secrets in config.secrets:
            load_secrets(secrets)
        for path in config.providers:
            runner = AgentRunner(load_agent_config(path), path)
            runners.append(runner)
            background.append(lambda runner=runner: runner.serve(stop))
    trial = None
    if config.trial_agent:
        trial = _trial(config)
        mounts.append(Mounted("/try", trial.gateway.mcp, wrap=trial_wrap(trial)))
    app = build_app(mounts, background=background)
    if trial is not None:
        overview = next(r for r in build_trial_routes(trial) if getattr(r, "path", "") == "/")
        app.router.routes.insert(0, Route("/try", overview.endpoint, methods=["GET"]))
    mount_rest(app, library)
    return Host(app, exchanges, runners)


def _trial(config: HostConfig) -> Trial:
    """The hosted no-Lean client behind `/try`, on the endpoints of the host's first provider."""
    if not config.providers:
        raise ValueError("trial_agent needs a provider in host.toml (the agent it negotiates with)")
    provider = load_agent_config(config.providers[0])
    state = Path(provider.state_dir).parent / str(config.trial_agent)
    return Trial(trial_config(str(config.trial_agent), provider, state), provider.agent_id,
                 base_url=origin(provider.exchanges[0].url), library_catalog=Path(config.library_catalog))


def build_executor_app(config: ExecutorHost, *, clock: Clock | None = None, workspace: str | None = None,
                       open_registration: int = 0,
                       shared_agents: list[str] | None = None) -> tuple[Starlette, ExecutorServer]:
    load_secrets(config.secrets)
    executor = build_executor(config.db, ExchangeRegistry.from_specs(config.exchanges),
                              make_lean(config.lean, workspace), clock, config.executor_id)
    executor.tokens.open_registration = open_registration
    executor.tokens.shared = frozenset(shared_agents or ())
    return build_app([executor.mounted("/executor")], background=[executor.resume]), executor
