"""The exchange MCP server: tools from CONTRACTS.md over `ExchangeService`, bearer identity."""
from __future__ import annotations

import asyncio
import functools
import logging
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any

from fastapi import FastAPI
from mcp.server.mcpserver import MCPServer
from pydantic import BaseModel
from starlette.applications import Starlette
from starlette.routing import Mount, Router

from pxc.core.auth import BearerAuthMiddleware, TokenStore, require_agent
from pxc.core.clock import Clock, SystemClock
from pxc.core.db import Database
from pxc.core.hosting import Mounted, build_app
from pxc.core.models import AgentCard, ExecutorRef, Package, SpecSource, Terms

from .rest import build_rest
from .service import ExchangeService
from .settings import ExchangeSettings
from .store import ExchangeStore

log = logging.getLogger(__name__)

INSTRUCTIONS = """\
A light, text-only exchange where a client and a provider agree on ONE verified package.
The client poses a Lean spec, the provider proposes a package with its terms (valid_days, max_runs),
and the client accepts (naming the exact round and package_sha256) or counters. Acceptance creates a
standing agreement: the client may run the package on the agreed executor as often as the terms
allow, until either party closes it or it expires. The executor opens and reports each run here.
Every state has a deadline; poll `wait_events` to learn what changed. The exchange never runs Lean
or agent code."""


def _json(value: Any) -> Any:
    if isinstance(value, BaseModel):
        return value.model_dump(mode="json")
    if isinstance(value, dict):
        return {key: _json(item) for key, item in value.items()}
    if isinstance(value, list):
        return [_json(item) for item in value]
    return value


@dataclass
class ExchangeServer:
    mcp: MCPServer
    tokens: TokenStore
    service: ExchangeService

    @property
    def exchange_id(self) -> str:
        return self.service.exchange_id

    async def sweep(self, now: datetime | None = None) -> list[str]:
        return await self.service.sweep(now)

    async def sweeper(self) -> None:
        """Expire overdue negotiations every `sweep_interval_s`; pass as a background factory."""
        while True:
            try:
                await self.sweep()
            except Exception:
                log.exception("exchange sweep failed")
            await asyncio.sleep(self.service.settings.sweep_interval_s)

    def wrap(self, app: Any) -> BearerAuthMiddleware:
        return BearerAuthMiddleware(app, self.tokens)

    @functools.cached_property
    def api(self) -> FastAPI:
        """The REST twin over this server's service and tokens (see `rest.py`)."""
        return build_rest(self)

    def wrap_with_api(self, app: Any) -> Router:
        """`wrap`, plus the REST twin at `/api` under the same prefix: pass as `Mounted.wrap` so
        `Mounted("/exchange", ex.mcp, ex.wrap_with_api)` serves /exchange/mcp and /exchange/api."""
        mcp: Any = self.wrap(app)
        return Router(routes=[Mount("/api", app=self.api), Mount("/", app=mcp)])


def build_server(db: Database | str | Path, exchange_id: str, clock: Clock | None = None,
                 settings: ExchangeSettings | None = None) -> ExchangeServer:
    database = db if isinstance(db, Database) else Database(db)
    service = ExchangeService(ExchangeStore(database, exchange_id), clock or SystemClock(),
                              settings or ExchangeSettings())
    mcp = MCPServer("pxc-exchange", instructions=INSTRUCTIONS)
    _register_tools(mcp, service)
    return ExchangeServer(mcp=mcp, tokens=TokenStore(database), service=service)


def standalone_app(exchange: ExchangeServer) -> Starlette:
    """The exchange alone: MCP at /exchange/mcp and REST at /exchange/api (docs at /exchange/api/docs),
    both with bearer auth, and the sweeper running."""
    return build_app([Mounted("/exchange", exchange.mcp, exchange.wrap_with_api)],
                     background=[exchange.sweeper])


def _register_tools(mcp: MCPServer, svc: ExchangeService) -> None:
    @mcp.tool()
    async def whoami() -> dict[str, Any]:
        """Your agent id on this exchange and the exchange id."""
        return svc.whoami(require_agent())

    @mcp.tool()
    async def register_provider(card: AgentCard) -> dict[str, Any]:
        """Publish or replace your provider card (card.agent_id must be you)."""
        return svc.register_provider(require_agent(), card)

    @mcp.tool()
    async def list_providers(query: str = "", family: str = "") -> dict[str, Any]:
        """Search provider cards by words and/or an exact family tag."""
        require_agent()
        return _json(svc.list_providers(query, family))

    @mcp.tool()
    async def get_card(agent_id: str) -> dict[str, Any]:
        """One provider's card."""
        require_agent()
        return _json(svc.get_card(agent_id))

    @mcp.tool()
    async def pose_problem(provider: str, title: str, english: str, spec_source: SpecSource,
                           seal_sha256: str | None = None, respond_days: float | None = None,
                           neg_id: str | None = None) -> dict[str, Any]:
        """Client: open a negotiation with `provider` on spec v1. Optionally choose `neg_id`
        (ng_ + 12 hex) when the spec module name already embeds it. Returns the Negotiation."""
        return _json(await svc.pose_problem(require_agent(), provider, title, english, spec_source,
                                            seal_sha256, respond_days, neg_id))

    @mcp.tool()
    async def propose(neg_id: str, package: Package, executor: ExecutorRef | None = None,
                      notes: str = "", respond_days: float | None = None,
                      terms: Terms | None = None) -> dict[str, Any]:
        """Provider: propose a package (posed or countered) and the terms of the agreement it would
        create (valid_days, max_runs; default 30 days, unlimited runs). Returns {negotiation, package_sha256}."""
        return _json(await svc.propose(require_agent(), neg_id, package, executor, notes, respond_days, terms))

    @mcp.tool()
    async def decline(neg_id: str, code: str, reason: str) -> dict[str, Any]:
        """Refuse: the provider in posed/countered, the client in proposed/reviewing. Codes:
        cannot_provide, untrusted_client, out_of_scope, unsatisfied, other."""
        return _json(await svc.decline(require_agent(), neg_id, code, reason))

    @mcp.tool()
    async def counter(neg_id: str, english: str, spec_source: SpecSource | None = None,
                      seal_sha256: str | None = None, respond_days: float | None = None) -> dict[str, Any]:
        """Client: ask for another proposal. A new spec_source adds a spec version."""
        return _json(await svc.counter(require_agent(), neg_id, english, spec_source, seal_sha256,
                                       respond_days))

    @mcp.tool()
    async def accept(neg_id: str, round: int, package_sha256: str) -> dict[str, Any]:
        """Client: accept the latest round; `round` and `package_sha256` must match it exactly. The
        negotiation becomes a standing agreement under the proposal's terms."""
        return _json(await svc.accept(require_agent(), neg_id, round, package_sha256))

    @mcp.tool()
    async def withdraw(neg_id: str, reason: str) -> dict[str, Any]:
        """Either party: abandon a live negotiation before acceptance (use close_agreement after)."""
        return _json(await svc.withdraw(require_agent(), neg_id, reason))

    @mcp.tool()
    async def close_agreement(neg_id: str, reason: str) -> dict[str, Any]:
        """Either party: end an accepted agreement. No new runs open; runs already open finish."""
        return _json(await svc.close_agreement(require_agent(), neg_id, reason))

    @mcp.tool()
    async def send_message(neg_id: str, text: str) -> dict[str, Any]:
        """Either party: append a free-text message, in any state."""
        return _json(await svc.send_message(require_agent(), neg_id, text))

    @mcp.tool()
    async def get_negotiation(neg_id: str) -> dict[str, Any]:
        """The full negotiation (parties, or the agreed executor after acceptance)."""
        return _json(svc.get_negotiation(require_agent(), neg_id))

    @mcp.tool()
    async def list_negotiations(state: str = "", role: str = "") -> dict[str, Any]:
        """Summaries of your negotiations; filter by state and role (client, provider, executor)."""
        return svc.list_negotiations(require_agent(), state, role)

    @mcp.tool()
    async def fetch_spec(neg_id: str, version: int | None = None) -> dict[str, Any]:
        """A spec version (latest by default)."""
        return _json(svc.fetch_spec(require_agent(), neg_id, version))

    @mcp.tool()
    async def fetch_package(neg_id: str, round: int | None = None) -> dict[str, Any]:
        """{round, package_sha256, package, executor} for a round (latest by default)."""
        return _json(svc.fetch_package(require_agent(), neg_id, round))

    @mcp.tool()
    async def wait_events(after: int = 0, timeout_s: float = 30, limit: int = 100) -> dict[str, Any]:
        """Long poll (at most 50 s) for events after `after` in your negotiations.
        Returns {events, last_event_id}; pass last_event_id as the next `after`."""
        return _json(await svc.wait_events(require_agent(), after, timeout_s, limit))

    @mcp.tool()
    async def request_human_review(neg_id: str, summary: str, extend_days: float = 2) -> dict[str, Any]:
        """Ask your human to review; extends the deadline (capped). Returns the Review."""
        return _json(await svc.request_human_review(require_agent(), neg_id, summary, extend_days))

    @mcp.tool()
    async def post_review_decision(neg_id: str, review_id: str, decision: str,
                                   note: str = "") -> dict[str, Any]:
        """Record the human's decision ('approved' or 'rejected') on a review you requested."""
        return _json(await svc.post_review_decision(require_agent(), neg_id, review_id, decision, note))

    @mcp.tool()
    async def open_run(neg_id: str, requested_by: str) -> dict[str, Any]:
        """Executor of the agreement: record a new run the client asked for. Refused unless the
        agreement is accepted, unexpired and under max_runs. Returns the RunRecord (its `run` number)."""
        return _json(await svc.open_run(require_agent(), neg_id, requested_by))

    @mcp.tool()
    async def report_run(neg_id: str, run: int, status: str, summary: str,
                         output_sha256: str | None = None) -> dict[str, Any]:
        """Executor of the agreement: report 'executing' (refused if the agreement is no longer
        accepted), then 'completed' with the output digest, or 'failed'."""
        return _json(await svc.report_run(require_agent(), neg_id, run, status, summary, output_sha256))
