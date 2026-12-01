"""REST API of the author (FastAPI), served at `/author/api`, and its inspector page at `/author/` (`/` redirects
there): every session, its conversation, checks and library verdict, and each model run step by step.

    GET  /info                          the coder, the library it submits to, the Lean it checks with
    POST /sessions                      {entry_id, title, english | lean_text, statement?, boundary?, requester?}
    GET  /sessions                      recent sessions
    GET  /sessions/{id}                 one session (polls the library while it is `submitted`)
    GET  /sessions/{id}/runs            every model run: stage, prompt, each turn's text and tool calls, cost, check
    POST /sessions/{id}/messages        {text}: answer the author while an English session is drafting
    POST /sessions/{id}/agree           freeze the current statement (it must pass the check)
    POST /sessions/{id}/implement       write the proof, run the library's check here, submit
    POST /sessions/{id}/submit          submit an implemented session again (the library was unreachable)
"""
from __future__ import annotations

import asyncio
import contextlib
from pathlib import Path
from typing import TYPE_CHECKING, Any

from fastapi import FastAPI, HTTPException
from fastapi.responses import HTMLResponse, RedirectResponse, Response
from pydantic import BaseModel, Field

from pxc.core.models import AGENT_ID

from .session import AuthorError

if TYPE_CHECKING:
    from .service import Author

HERE = Path(__file__).parent
ASSETS = {"inspector.js": "text/javascript", "inspector.css": "text/css"}


class StartBody(BaseModel):
    entry_id: str
    title: str
    english: str = ""
    lean_text: str | None = None
    statement: str | None = None
    boundary: str = ""
    requester: str = "anonymous"


class MessageBody(BaseModel):
    text: str = Field(min_length=1, max_length=20_000)


def build_app(author: Author, info: dict[str, Any], prefix: str = "/author/api") -> FastAPI:
    """The served app: the REST API under `prefix`, and the author's worker for the app's lifetime (a mounted
    app's own lifespan never runs, so the worker is started here)."""
    @contextlib.asynccontextmanager
    async def lifespan(_: FastAPI):
        author.start()
        try:
            yield
        finally:
            await asyncio.to_thread(author.stop)

    app = FastAPI(lifespan=lifespan, docs_url=None, redoc_url=None, openapi_url=None)
    page = prefix.removesuffix("/api") + "/"

    @app.get("/", include_in_schema=False)
    def root() -> RedirectResponse:
        return RedirectResponse(page)

    @app.get(page, include_in_schema=False)
    def inspector() -> HTMLResponse:
        return HTMLResponse((HERE / "inspector.html").read_text(encoding="utf-8").replace("__API__", prefix),
                            headers={"Cache-Control": "no-store"})

    @app.get(page + "{name}", include_in_schema=False)
    def asset(name: str) -> Response:
        if name not in ASSETS:
            raise HTTPException(404, "not found")
        return Response((HERE / name).read_text(encoding="utf-8"), media_type=ASSETS[name],
                        headers={"Cache-Control": "no-store"})

    app.mount(prefix, build_rest(author, info))
    return app


def build_rest(author: Author, info: dict[str, Any]) -> FastAPI:
    app = FastAPI(title="pxc author", version="1",
                  description="Request a machine-checked library entry in English or Lean.")

    def found(session_id: str):
        try:
            return author.get(session_id)
        except KeyError:
            raise HTTPException(404, f"unknown session {session_id!r}") from None

    def guarded(fn, *args, **kwargs):
        try:
            return fn(*args, **kwargs).view()
        except KeyError as error:
            raise HTTPException(404, f"unknown session {error}") from None
        except AuthorError as error:
            raise HTTPException(422, str(error)) from None

    @app.get("/info")
    def get_info() -> dict[str, Any]:
        return {**info, "lean": author.checks.where()}

    @app.post("/sessions", status_code=202)
    async def start(body: StartBody) -> dict[str, Any]:
        if not AGENT_ID.fullmatch(body.requester):
            raise HTTPException(422, f"requester must be an agent id (a-z, 0-9, _): {body.requester!r}")
        common = {"statement": body.statement, "requester": body.requester, "boundary": body.boundary}
        if body.lean_text is not None:
            return await asyncio.to_thread(guarded, author.start_lean, body.lean_text, body.entry_id, body.title,
                                           english=body.english, **common)
        return await asyncio.to_thread(guarded, author.start_english, body.english, body.entry_id, body.title,
                                       **common)

    @app.get("/sessions")
    def sessions(limit: int = 50) -> dict[str, Any]:
        return {"sessions": [{k: s.view()[k] for k in ("session_id", "entry_id", "title", "mode", "state",
                                                        "updated_at")} for s in author.store.list(limit)]}

    @app.get("/sessions/{session_id}")
    async def show(session_id: str, full: bool = False) -> dict[str, Any]:
        found(session_id)
        try:
            return (await asyncio.to_thread(author.refresh, session_id)).view(full)
        except AuthorError as error:
            raise HTTPException(502, str(error)) from None

    @app.get("/sessions/{session_id}/runs")
    def runs(session_id: str) -> dict[str, Any]:
        session = found(session_id)
        return {"session_id": session.session_id, "prompt": session.prompt, "runs": session.runs}

    @app.post("/sessions/{session_id}/messages", status_code=202)
    def say(session_id: str, body: MessageBody) -> dict[str, Any]:
        return guarded(author.say, session_id, body.text)

    @app.post("/sessions/{session_id}/agree")
    def agree(session_id: str) -> dict[str, Any]:
        return guarded(author.agree, session_id)

    @app.post("/sessions/{session_id}/submit", status_code=202)
    def submit(session_id: str) -> dict[str, Any]:
        return guarded(author.submit, session_id)

    @app.post("/sessions/{session_id}/implement", status_code=202)
    def implement(session_id: str) -> dict[str, Any]:
        return guarded(author.implement, session_id)

    return app
