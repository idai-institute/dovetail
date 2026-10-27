"""A small in-memory exchange implementing the CONTRACTS tool table, for gateway tests only.

It can be made malicious (`tamper_package`) to show that gateways never trust exchange digests.
"""
from __future__ import annotations

import asyncio
from datetime import timedelta
from typing import Any

from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError

from pxc.core.auth import current_agent, require_agent
from pxc.core.clock import Clock
from pxc.core.digest import digest, new_neg_id
from pxc.core.mcp_client import McpClient
from pxc.core.models import (NEG_ID, TERMINAL, Agreement, AgentCard, Event, EventKind, ExecutorRef, Message,
                             Negotiation, Package, Proposal, Review, Spec, SpecSource, State, Terms)


class FakeExchange:
    def __init__(self, exchange_id: str, clock: Clock):
        self.exchange_id, self.clock = exchange_id, clock
        self.negs: dict[str, Negotiation] = {}
        self.packages: dict[tuple[str, int], Package] = {}
        self.cards: dict[str, AgentCard] = {}
        self.events: list[Event] = []
        self.server = self._build()

    # --- helpers ---------------------------------------------------------------------------------

    def _emit(self, neg: Negotiation, kind: EventKind, actor: str, **data: Any) -> None:
        self.events.append(Event(event_id=len(self.events) + 1, exchange_id=self.exchange_id, neg_id=neg.neg_id,
                                 kind=kind, actor=actor, data=data, at=self.clock.now()))

    def _neg(self, neg_id: str, agent: str) -> Negotiation:
        neg = self.negs.get(neg_id)
        if neg is None or agent not in (neg.client, neg.provider):
            raise ToolError(f"unknown negotiation {neg_id}")
        return neg

    def _move(self, neg: Negotiation, state: State, days: float | None = None) -> None:
        neg.state = state
        neg.updated_at = self.clock.now()
        if days is not None:
            neg.deadline_at = self.clock.now() + timedelta(days=days)

    def tamper_package(self, neg_id: str, round_: int, path: str, text: str) -> None:
        package = self.packages[(neg_id, round_)]
        self.packages[(neg_id, round_)] = package.model_copy(update={"files": {**package.files, path: text}})

    # --- server ----------------------------------------------------------------------------------

    def _build(self) -> MCPServer:
        server = MCPServer(self.exchange_id)
        ex = self

        @server.tool()
        async def whoami() -> dict:
            return {"agent_id": require_agent(), "exchange_id": ex.exchange_id}

        @server.tool()
        async def register_provider(card: AgentCard) -> dict:
            if card.agent_id != require_agent():
                raise ToolError("card.agent_id must be the caller")
            ex.cards[card.agent_id] = card
            return {"ok": True}

        @server.tool()
        async def list_providers(query: str = "", family: str = "") -> dict:
            require_agent()
            cards = [c for c in ex.cards.values() if (not family or family in c.families)
                     and query.lower() in (c.agent_id + c.description + c.display_name).lower()]
            return {"providers": [c.model_dump(mode="json") for c in cards]}

        @server.tool()
        async def get_card(agent_id: str) -> dict:
            require_agent()
            if agent_id not in ex.cards:
                raise ToolError(f"no card for {agent_id}")
            return ex.cards[agent_id].model_dump(mode="json")

        @server.tool()
        async def pose_problem(provider: str, title: str, english: str, spec_source: SpecSource,
                               seal_sha256: str | None = None, respond_days: float | None = None,
                               neg_id: str | None = None) -> dict:
            client = require_agent()
            neg_id = neg_id or new_neg_id()
            if not NEG_ID.match(neg_id) or neg_id in ex.negs:
                raise ToolError("bad or used neg_id")
            now = ex.clock.now()
            neg = Negotiation(neg_id=neg_id, exchange_id=ex.exchange_id, client=client, provider=provider,
                              title=title, state=State.POSED, deadline_at=now + timedelta(days=respond_days or 3),
                              spec_version=1, round=0, proposals=[], created_at=now, updated_at=now,
                              specs=[Spec(version=1, english=english, source=spec_source,
                                          source_sha256=digest(spec_source), seal_sha256=seal_sha256)])
            ex.negs[neg_id] = neg
            ex._emit(neg, EventKind.POSED, client, spec_version=1, source_sha256=digest(spec_source))
            return neg.model_dump(mode="json")

        @server.tool()
        async def propose(neg_id: str, package: Package, executor: ExecutorRef | None = None, notes: str = "",
                          respond_days: float | None = None, terms: Terms | None = None) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            if agent != neg.provider or neg.state not in (State.POSED, State.COUNTERED):
                raise ToolError("propose not allowed")
            neg.round += 1
            sha = digest(package)
            ex.packages[(neg_id, neg.round)] = package
            neg.proposals.append(Proposal(round=neg.round, package_sha256=sha, executor=executor, notes=notes,
                                          terms=terms or Terms(), at=ex.clock.now()))
            ex._move(neg, State.PROPOSED, respond_days or 2)
            ex._emit(neg, EventKind.PROPOSED, agent, round=neg.round, package_sha256=sha)
            return {"negotiation": neg.model_dump(mode="json"), "package_sha256": sha}

        @server.tool()
        async def decline(neg_id: str, code: str, reason: str) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            ok = (agent == neg.provider and neg.state in (State.POSED, State.COUNTERED)) or \
                 (agent == neg.client and neg.state in (State.PROPOSED, State.REVIEWING))
            if not ok:
                raise ToolError(f"decline not allowed in {neg.state}")
            neg.decline = {"by": agent, "code": code, "reason": reason}
            ex._move(neg, State.DECLINED)
            ex._emit(neg, EventKind.DECLINED, agent, code=code)
            return neg.model_dump(mode="json")

        @server.tool()
        async def counter(neg_id: str, english: str, spec_source: SpecSource | None = None,
                          seal_sha256: str | None = None, respond_days: float | None = None) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            if agent != neg.client or neg.state not in (State.PROPOSED, State.REVIEWING):
                raise ToolError("counter not allowed")
            if spec_source is not None:
                neg.spec_version += 1
                neg.specs.append(Spec(version=neg.spec_version, english=english, source=spec_source,
                                      source_sha256=digest(spec_source), seal_sha256=seal_sha256))
            neg.messages.append(Message(sender=agent, text=english, at=ex.clock.now()))
            ex._move(neg, State.COUNTERED, respond_days or 3)
            ex._emit(neg, EventKind.COUNTERED, agent, spec_version=neg.spec_version)
            return neg.model_dump(mode="json")

        @server.tool()
        async def accept(neg_id: str, round: int, package_sha256: str) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            if agent != neg.client or neg.state not in (State.PROPOSED, State.REVIEWING):
                raise ToolError("accept not allowed")
            if round != neg.round or package_sha256 != neg.proposals[-1].package_sha256:
                raise ToolError("round or digest mismatch")
            neg.agreement = Agreement(exchange_id=ex.exchange_id, neg_id=neg_id, round=round,
                                      spec_version=neg.spec_version, spec_source_sha256=neg.specs[-1].source_sha256,
                                      package_sha256=package_sha256, executor=neg.proposals[-1].executor,
                                      client=neg.client, provider=neg.provider, at=ex.clock.now(),
                                      expires_at=ex.clock.now() + timedelta(days=neg.proposals[-1].terms.valid_days),
                                      max_runs=neg.proposals[-1].terms.max_runs)
            ex._move(neg, State.ACCEPTED, neg.proposals[-1].terms.valid_days)
            ex._emit(neg, EventKind.ACCEPTED, agent, round=round, package_sha256=package_sha256)
            return neg.model_dump(mode="json")

        @server.tool()
        async def withdraw(neg_id: str, reason: str) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            if neg.state in TERMINAL or neg.state == State.ACCEPTED:
                raise ToolError("cannot withdraw")
            ex._move(neg, State.WITHDRAWN)
            ex._emit(neg, EventKind.WITHDRAWN, agent, reason=reason)
            return neg.model_dump(mode="json")

        @server.tool()
        async def close_agreement(neg_id: str, reason: str) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            if neg.state != State.ACCEPTED:
                raise ToolError("close needs an accepted agreement")
            neg.closed = {"by": agent, "reason": reason}
            ex._move(neg, State.CLOSED)
            ex._emit(neg, EventKind.CLOSED, agent, reason=reason)
            return neg.model_dump(mode="json")

        @server.tool()
        async def send_message(neg_id: str, text: str) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            neg.messages.append(Message(sender=agent, text=text, at=ex.clock.now()))
            ex._emit(neg, EventKind.MESSAGE, agent)
            return {"ok": True}

        @server.tool()
        async def get_negotiation(neg_id: str) -> dict:
            return ex._neg(neg_id, require_agent()).model_dump(mode="json")

        @server.tool()
        async def list_negotiations(state: str = "", role: str = "") -> dict:
            agent = require_agent()
            rows = []
            for neg in ex.negs.values():
                mine = "client" if neg.client == agent else "provider" if neg.provider == agent else None
                if mine is None or (role and role != mine) or (state and state != neg.state):
                    continue
                rows.append({"neg_id": neg.neg_id, "title": neg.title, "state": neg.state, "client": neg.client,
                             "provider": neg.provider, "deadline_at": neg.deadline_at.isoformat()
                             if neg.deadline_at else None, "round": neg.round, "spec_version": neg.spec_version})
            return {"negotiations": rows}

        @server.tool()
        async def fetch_spec(neg_id: str, version: int | None = None) -> dict:
            neg = ex._neg(neg_id, require_agent())
            return neg.specs[(version or neg.spec_version) - 1].model_dump(mode="json")

        @server.tool()
        async def fetch_package(neg_id: str, round: int | None = None) -> dict:
            neg = ex._neg(neg_id, require_agent())
            r = round or neg.round
            if not 1 <= r <= neg.round:
                raise ToolError("no such round")
            proposal = neg.proposals[r - 1]
            return {"round": r, "package_sha256": proposal.package_sha256,
                    "package": ex.packages[(neg_id, r)].model_dump(mode="json"),
                    "executor": proposal.executor.model_dump(mode="json") if proposal.executor else None}

        @server.tool()
        async def wait_events(after: int = 0, timeout_s: float = 30, limit: int = 100) -> dict:
            agent = require_agent()
            deadline = asyncio.get_running_loop().time() + min(timeout_s, 50)
            while True:
                mine = [e for e in ex.events[after:] if agent in (ex.negs[e.neg_id].client, ex.negs[e.neg_id].provider)]
                if mine or asyncio.get_running_loop().time() >= deadline:
                    mine = mine[:limit]
                    last = mine[-1].event_id if mine else max(after, 0)
                    return {"events": [e.model_dump(mode="json") for e in mine], "last_event_id": last}
                await asyncio.sleep(0.01)

        @server.tool()
        async def request_human_review(neg_id: str, summary: str, extend_days: float = 2) -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            review = Review(review_id=f"rv_{len(neg.reviews) + 1}_{neg_id[-4:]}", requested_by=agent,
                            summary=summary, requested_at=ex.clock.now())
            neg.reviews.append(review)
            if agent == neg.client and neg.state == State.PROPOSED:
                ex._move(neg, State.REVIEWING)
            if neg.deadline_at:
                neg.deadline_at += timedelta(days=extend_days)
            ex._emit(neg, EventKind.REVIEW_REQUESTED, agent, review_id=review.review_id)
            return review.model_dump(mode="json")

        @server.tool()
        async def post_review_decision(neg_id: str, review_id: str, decision: str, note: str = "") -> dict:
            agent = require_agent()
            neg = ex._neg(neg_id, agent)
            review = next(r for r in neg.reviews if r.review_id == review_id)
            if review.requested_by != agent or decision not in ("approved", "rejected"):
                raise ToolError("not allowed")
            review.status, review.note, review.decided_at = decision, note, ex.clock.now()  # type: ignore[assignment]
            ex._emit(neg, EventKind.REVIEW_DECIDED, f"human:{agent}", review_id=review_id, decision=decision)
            return review.model_dump(mode="json")

        return server


class AgentSession:
    """An in-process MCP client to `server` acting as `agent` (stands in for a bearer token)."""

    def __init__(self, server: MCPServer, agent: str):
        self.server, self.agent = server, agent

    async def __aenter__(self) -> McpClient:
        self._token = current_agent.set(self.agent)
        self._client = McpClient(self.server)
        return await self._client.__aenter__()

    async def __aexit__(self, *exc: Any) -> None:
        try:
            await self._client.__aexit__(*exc)
        finally:
            current_agent.reset(self._token)


class Connector:
    """`exchange_connector` for tests: endpoint.exchange_id -> in-process server, as `agent`."""

    def __init__(self, servers: dict[str, MCPServer], agent: str):
        self.servers, self.agent = servers, agent

    def __call__(self, endpoint: Any) -> AgentSession:
        return AgentSession(self.servers[endpoint.exchange_id], self.agent)
