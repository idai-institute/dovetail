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
    exchanges = {x.exchange_id: build_exchange(x.db, x.exchange_id, clock) for x in config.exchanges}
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
    app = build_app(mounts, background=background)
    mount_rest(app, library)
    return Host(app, exchanges, runners)


def build_executor_app(config: ExecutorHost, *, clock: Clock | None = None,
                       workspace: str | None = None) -> tuple[Starlette, ExecutorServer]:
    load_secrets(config.secrets)
    executor = build_executor(config.db, ExchangeRegistry.from_specs(config.exchanges),
                              make_lean(config.lean, workspace), clock, config.executor_id)
    return build_app([executor.mounted("/executor")], background=[executor.resume]), executor
