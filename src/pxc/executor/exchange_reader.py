"""How the executor reads agreements from exchanges and reports execution back.

The executor talks to each exchange as itself: it holds one bearer token per exchange, issued by
that exchange for the executor's agent id (`ExecutorRef.executor_id`). CONTRACTS lets the
agreement's executor call `get_negotiation` and `fetch_package` after acceptance, `open_run` for the
client while the agreement is accepted, unexpired and under quota, and `report_run` for each run.

Only exchanges registered here can be named in `open_run`; an unknown URL is refused, so a caller
cannot point the executor at an exchange of its own making.
"""
from __future__ import annotations

import os
from collections.abc import Callable, Iterable, Mapping
from typing import Any, Literal, Protocol

from mcp.server.mcpserver import MCPServer
from pydantic import BaseModel, ConfigDict

from pxc.core.config import ExchangeEndpoint
from pxc.core.mcp_client import McpClient
from pxc.core.models import ExecutorRef, Negotiation, Package, RunRecord

ReportStatus = Literal["executing", "completed", "failed"]


class FetchedPackage(BaseModel):
    """The `fetch_package` reply: `{round, package_sha256, package, executor}`."""
    model_config = ConfigDict(extra="ignore")

    round: int
    package_sha256: str
    package: Package
    executor: ExecutorRef | None = None


class ExchangeReader(Protocol):
    """The four exchange tools the executor uses (see CONTRACTS, Exchange MCP tools)."""

    async def get_negotiation(self, neg_id: str) -> Negotiation: ...

    async def fetch_package(self, neg_id: str, round: int | None = None) -> FetchedPackage: ...

    async def open_run(self, neg_id: str, requested_by: str) -> RunRecord: ...

    async def report_run(self, neg_id: str, run: int, status: ReportStatus, summary: str,
                         output_sha256: str | None = None) -> Any: ...


def normalize_url(url: str) -> str:
    return url.strip().rstrip("/")


class McpExchangeReader:
    """`ExchangeReader` over MCP. Opens one short session per call, so a long-lived executor never
    holds a stale connection to an exchange that restarted."""

    def __init__(self, url: str | MCPServer, token: str | None, *, timeout_s: float = 60):
        self.url, self.token, self.timeout_s = url, token, timeout_s

    async def _call(self, tool: str, **arguments: Any) -> Any:
        async with McpClient(self.url, token=self.token, timeout_s=self.timeout_s) as client:
            return await client.call(tool, **arguments)

    async def get_negotiation(self, neg_id: str) -> Negotiation:
        return Negotiation.model_validate(await self._call("get_negotiation", neg_id=neg_id))

    async def fetch_package(self, neg_id: str, round: int | None = None) -> FetchedPackage:
        return FetchedPackage.model_validate(await self._call("fetch_package", neg_id=neg_id, round=round))

    async def open_run(self, neg_id: str, requested_by: str) -> RunRecord:
        return RunRecord.model_validate(await self._call("open_run", neg_id=neg_id, requested_by=requested_by))

    async def report_run(self, neg_id: str, run: int, status: ReportStatus, summary: str,
                         output_sha256: str | None = None) -> Any:
        return await self._call("report_run", neg_id=neg_id, run=run, status=status, summary=summary,
                                output_sha256=output_sha256)


ReaderSource = Mapping[str, ExchangeReader] | Callable[[str], ExchangeReader | None]


class ExchangeRegistry:
    """Known exchanges by URL, each with the reader that carries the executor's own token."""

    def __init__(self, readers: Mapping[str, ExchangeReader] | None = None):
        self._readers: dict[str, ExchangeReader] = {}
        for url, reader in (readers or {}).items():
            self.add(url, reader)

    def add(self, url: str, reader: ExchangeReader) -> None:
        self._readers[normalize_url(url)] = reader

    def get(self, url: str) -> ExchangeReader | None:
        return self._readers.get(normalize_url(url))

    __call__ = get

    def urls(self) -> list[str]:
        return sorted(self._readers)

    @classmethod
    def from_endpoints(cls, endpoints: Iterable[ExchangeEndpoint],
                       environ: Mapping[str, str] | None = None) -> ExchangeRegistry:
        """Build readers from config endpoints; each token is read from `endpoint.token_env`."""
        return cls.from_pairs(((e.url, e.token_env) for e in endpoints), environ)

    @classmethod
    def from_specs(cls, specs: Iterable[str], environ: Mapping[str, str] | None = None) -> ExchangeRegistry:
        """Build readers from CLI specs `URL=TOKEN_ENV`."""
        return cls.from_pairs((parse_exchange_spec(spec) for spec in specs), environ)

    @classmethod
    def from_pairs(cls, pairs: Iterable[tuple[str, str]],
                   environ: Mapping[str, str] | None = None) -> ExchangeRegistry:
        environ = os.environ if environ is None else environ
        registry = cls()
        for url, token_env in pairs:
            token = environ.get(token_env)
            if not token:
                raise ValueError(f"environment variable {token_env} (executor token for {url}) is not set")
            registry.add(url, McpExchangeReader(normalize_url(url), token))
        return registry


def parse_exchange_spec(spec: str) -> tuple[str, str]:
    """`http://host:8700/exchange/mcp=PXC_EXECUTOR_TOKEN_X` -> (url, env var name)."""
    url, sep, token_env = spec.rpartition("=")
    if not sep or not url or not token_env.isidentifier():
        raise ValueError(f"expected URL=TOKEN_ENV, got {spec!r}")
    return normalize_url(url), token_env


def as_resolver(readers: ReaderSource | ExchangeRegistry) -> Callable[[str], ExchangeReader | None]:
    if isinstance(readers, ExchangeRegistry):
        return readers.get
    if isinstance(readers, Mapping):
        return ExchangeRegistry(readers).get
    return lambda url: readers(normalize_url(url))
