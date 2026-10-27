"""The exchange's REST twin: the MCP tools as resource routes over the same `ExchangeService`.

Both front ends share one service (db, events, wake-ups) and one `TokenStore`, so an MCP client
and a REST client see the same exchange. `ExchangeError.status` picks the HTTP status.
"""
from __future__ import annotations

from datetime import datetime
from typing import TYPE_CHECKING, Annotated, Any, Literal

from fastapi import Depends, FastAPI, HTTPException, Request
from fastapi.responses import JSONResponse
from fastapi.security import HTTPAuthorizationCredentials, HTTPBearer

from pxc.core.models import (AgentCard, DeclineCode, Event, ExecutorRef, Message, Model, Negotiation,
                             Package, Review, RunRecord, Spec, SpecSource, State, Terms)

from .service import ExchangeError, ExchangeService

if TYPE_CHECKING:
    from .server import ExchangeServer

_bearer = HTTPBearer(auto_error=False, description="a token from `pxc exchange add-agent`")


async def _agent(request: Request,
                 credentials: Annotated[HTTPAuthorizationCredentials | None, Depends(_bearer)]) -> str:
    agent = credentials and request.app.state.exchange.tokens.lookup(credentials.credentials)
    if not agent:
        raise HTTPException(401, "unauthenticated: send Authorization: Bearer <token> issued for this server",
                            headers={"WWW-Authenticate": "Bearer"})
    return agent


Agent = Annotated[str, Depends(_agent)]


# --- bodies ---------------------------------------------------------------------------------

class WhoAmI(Model):
    agent_id: str
    exchange_id: str


class Ok(Model):
    ok: bool


class Providers(Model):
    providers: list[AgentCard]


class NegotiationSummary(Model):
    neg_id: str
    title: str
    state: State
    client: str
    provider: str
    deadline_at: datetime | None
    round: int
    spec_version: int


class Negotiations(Model):
    negotiations: list[NegotiationSummary]


class Proposed(Model):
    negotiation: Negotiation
    package_sha256: str


class PackageView(Model):
    round: int
    package_sha256: str
    package: Package
    executor: ExecutorRef | None


class EventPage(Model):
    events: list[Event]
    last_event_id: int


class Pose(Model):
    provider: str
    title: str
    english: str
    spec_source: SpecSource
    seal_sha256: str | None = None
    respond_days: float | None = None
    neg_id: str | None = None


class Propose(Model):
    package: Package
    executor: ExecutorRef | None = None
    notes: str = ""
    respond_days: float | None = None
    terms: Terms | None = None


class Counter(Model):
    english: str
    spec_source: SpecSource | None = None
    seal_sha256: str | None = None
    respond_days: float | None = None


class Accept(Model):
    round: int
    package_sha256: str


class Decline(Model):
    code: DeclineCode
    reason: str


class Withdraw(Model):
    reason: str


class SendMessage(Model):
    text: str


class RequestReview(Model):
    summary: str
    extend_days: float = 2


class ReviewDecision(Model):
    decision: Literal["approved", "rejected"]
    note: str = ""


class OpenRun(Model):
    requested_by: str


class RunReport(Model):
    status: Literal["executing", "completed", "failed"]
    summary: str
    output_sha256: str | None = None


class Close(Model):
    reason: str


# --- app ------------------------------------------------------------------------------------

def build_rest(exchange: ExchangeServer) -> FastAPI:
    """A FastAPI app serving `exchange.service`; mount it at `<prefix>/api` (docs at `/docs`)."""
    svc: ExchangeService = exchange.service
    app = FastAPI(title="pxc exchange", version="1",
                  description="REST twin of the exchange MCP tools (see CONTRACTS.md).")
    app.state.exchange = exchange

    @app.exception_handler(ExchangeError)
    async def refused(_request: Request, error: Exception) -> JSONResponse:
        status = error.status if isinstance(error, ExchangeError) else 422
        return JSONResponse({"detail": str(error)}, status_code=status)

    _directory(app, svc)
    _reading(app, svc)
    _moves(app, svc)
    return app


def _directory(app: FastAPI, svc: ExchangeService) -> None:
    @app.get("/whoami", tags=["directory"])
    async def whoami(agent: Agent) -> WhoAmI:
        return WhoAmI.model_validate(svc.whoami(agent))

    @app.put("/providers/{agent_id}", tags=["directory"])
    async def register_provider(agent_id: str, card: AgentCard, agent: Agent) -> Ok:
        if card.agent_id != agent_id:
            raise ExchangeError(f"card.agent_id {card.agent_id!r} must match the path {agent_id!r}")
        return Ok.model_validate(svc.register_provider(agent, card))

    @app.get("/providers", tags=["directory"])
    async def list_providers(agent: Agent, query: str = "", family: str = "") -> Providers:
        return Providers.model_validate(svc.list_providers(query, family))

    @app.get("/providers/{agent_id}", tags=["directory"])
    async def get_card(agent_id: str, agent: Agent) -> AgentCard:
        return svc.get_card(agent_id)


def _reading(app: FastAPI, svc: ExchangeService) -> None:
    @app.get("/negotiations", tags=["negotiations"])
    async def list_negotiations(agent: Agent, state: str = "", role: str = "") -> Negotiations:
        return Negotiations.model_validate(svc.list_negotiations(agent, state, role))

    @app.get("/negotiations/{neg_id}", tags=["negotiations"])
    async def get_negotiation(neg_id: str, agent: Agent) -> Negotiation:
        return svc.get_negotiation(agent, neg_id)

    @app.get("/negotiations/{neg_id}/specs", tags=["negotiations"])
    async def fetch_latest_spec(neg_id: str, agent: Agent) -> Spec:
        return svc.fetch_spec(agent, neg_id)

    @app.get("/negotiations/{neg_id}/specs/{version}", tags=["negotiations"])
    async def fetch_spec(neg_id: str, version: int, agent: Agent) -> Spec:
        return svc.fetch_spec(agent, neg_id, version)

    @app.get("/negotiations/{neg_id}/packages", tags=["negotiations"])
    async def fetch_latest_package(neg_id: str, agent: Agent) -> PackageView:
        return PackageView.model_validate(svc.fetch_package(agent, neg_id))

    @app.get("/negotiations/{neg_id}/packages/{round}", tags=["negotiations"])
    async def fetch_package(neg_id: str, round: int, agent: Agent) -> PackageView:
        return PackageView.model_validate(svc.fetch_package(agent, neg_id, round))

    @app.get("/events", tags=["events"])
    async def wait_events(agent: Agent, after: int = 0, timeout_s: float = 30, limit: int = 100) -> EventPage:
        """Long poll (capped like `wait_events`) for events after `after` in your negotiations."""
        return EventPage.model_validate(await svc.wait_events(agent, after, timeout_s, limit))


def _moves(app: FastAPI, svc: ExchangeService) -> None:
    @app.post("/negotiations", status_code=201, tags=["negotiations"])
    async def pose_problem(body: Pose, agent: Agent) -> Negotiation:
        return await svc.pose_problem(agent, body.provider, body.title, body.english, body.spec_source,
                                      body.seal_sha256, body.respond_days, body.neg_id)

    @app.post("/negotiations/{neg_id}/proposals", status_code=201, tags=["negotiations"])
    async def propose(neg_id: str, body: Propose, agent: Agent) -> Proposed:
        result: dict[str, Any] = await svc.propose(agent, neg_id, body.package, body.executor, body.notes,
                                                   body.respond_days, body.terms)
        return Proposed.model_validate(result)

    @app.post("/negotiations/{neg_id}/counter", tags=["negotiations"])
    async def counter(neg_id: str, body: Counter, agent: Agent) -> Negotiation:
        return await svc.counter(agent, neg_id, body.english, body.spec_source, body.seal_sha256,
                                 body.respond_days)

    @app.post("/negotiations/{neg_id}/accept", tags=["negotiations"])
    async def accept(neg_id: str, body: Accept, agent: Agent) -> Negotiation:
        return await svc.accept(agent, neg_id, body.round, body.package_sha256)

    @app.post("/negotiations/{neg_id}/decline", tags=["negotiations"])
    async def decline(neg_id: str, body: Decline, agent: Agent) -> Negotiation:
        return await svc.decline(agent, neg_id, body.code, body.reason)

    @app.post("/negotiations/{neg_id}/withdraw", tags=["negotiations"])
    async def withdraw(neg_id: str, body: Withdraw, agent: Agent) -> Negotiation:
        return await svc.withdraw(agent, neg_id, body.reason)

    @app.post("/negotiations/{neg_id}/messages", status_code=201, tags=["negotiations"])
    async def send_message(neg_id: str, body: SendMessage, agent: Agent) -> Message:
        return await svc.send_message(agent, neg_id, body.text)

    @app.post("/negotiations/{neg_id}/reviews", status_code=201, tags=["reviews"])
    async def request_human_review(neg_id: str, body: RequestReview, agent: Agent) -> Review:
        return await svc.request_human_review(agent, neg_id, body.summary, body.extend_days)

    @app.post("/negotiations/{neg_id}/reviews/{review_id}/decision", tags=["reviews"])
    async def post_review_decision(neg_id: str, review_id: str, body: ReviewDecision, agent: Agent) -> Review:
        return await svc.post_review_decision(agent, neg_id, review_id, body.decision, body.note)

    @app.post("/negotiations/{neg_id}/close", tags=["negotiations"])
    async def close_agreement(neg_id: str, body: Close, agent: Agent) -> Negotiation:
        return await svc.close_agreement(agent, neg_id, body.reason)

    @app.post("/negotiations/{neg_id}/runs", status_code=201, tags=["runs"])
    async def open_run(neg_id: str, body: OpenRun, agent: Agent) -> RunRecord:
        return await svc.open_run(agent, neg_id, body.requested_by)

    @app.post("/negotiations/{neg_id}/runs/{run}", tags=["runs"])
    async def report_run(neg_id: str, run: int, body: RunReport, agent: Agent) -> RunRecord:
        return await svc.report_run(agent, neg_id, run, body.status, body.summary, body.output_sha256)
