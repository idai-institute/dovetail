"""REST twin of the library MCP server (FastAPI), over the same `Library` object.

    GET  /info                         library id and counts
    GET  /entries?q=&kind=&tags=&reviewed=&checked=&family=&limit=
    GET  /entries/{id}                 one entry (status_label says whether a human reviewed it)
    POST /templates/{id}/instantiate   {params, client, neg_id, spec_version, provider, round}
    POST /submissions                  {entry, lean_text}         agent bearer token (optional with open_agent)
    GET  /submissions?status=&agent=   recent submissions
    GET  /submissions/{id}
    POST /entries/{id}/review          {note, unreview}           ADMIN bearer token (reviewer = its name)
    GET  /doc                          the generated docs/LIBRARY.md (text/markdown)

The host mounts it at `/library/api` (`pxc.library.service.mount_rest`).
"""
from __future__ import annotations

import asyncio
from typing import TYPE_CHECKING, Any, Literal

from fastapi import FastAPI, Header, HTTPException, Query
from fastapi.responses import PlainTextResponse
from pydantic import BaseModel, Field

from .render import instantiate

if TYPE_CHECKING:
    from .service import Library


class InstantiateBody(BaseModel):
    params: dict[str, Any] = Field(default_factory=dict)
    client: str
    neg_id: str
    spec_version: int = 1
    provider: str | None = None
    round: int | None = None


class SubmitBody(BaseModel):
    entry: dict[str, Any]
    lean_text: str | None = None


class ReviewBody(BaseModel):
    note: str = ""
    unreview: bool = False
    verdict: Literal["good", "risks", "problems"] | None = None


def _bearer(authorization: str | None) -> str | None:
    if authorization and authorization[:7].lower() == "bearer ":
        return authorization[7:].strip()
    return None


def build_rest(library: Library) -> FastAPI:
    from .service import LibraryError
    from .submissions import SubmissionError

    lib = library
    app = FastAPI(title=f"{lib.library_id} library", version="1",
                  description="Dovetail library entries. Anything not human reviewed is labelled so.")

    def agent_of(authorization: str | None) -> str:
        token = _bearer(authorization)
        agent = lib.tokens.lookup(token) if token and lib.writable else None
        if agent is None and lib.writable:
            agent = lib.open_agent
        if agent is None:
            raise HTTPException(401, "send Authorization: Bearer <agent token issued by `pxc library add-agent`>")
        return agent

    def admin_of(authorization: str | None) -> str:
        name = lib.subs.admin_for(_bearer(authorization)) if lib.writable else None
        if name is None:
            raise HTTPException(403, "human review needs an admin token (`pxc library add-admin`)")
        return name

    @app.get("/info")
    def info() -> dict[str, Any]:
        return lib.info()

    @app.get("/entries")
    def entries(q: str = "", kind: str = "", family: str = "", tags: list[str] | None = Query(None),
                reviewed: bool | None = None, checked: str = "", limit: int = 100) -> dict[str, Any]:
        found = lib.search(q, kind=kind, family=family, tags=tags, reviewed=reviewed, checked=checked,
                           limit=max(1, min(limit, 500)))
        return {"entries": found, "count": len(found)}

    @app.get("/entries/{entry_id}")
    def entry(entry_id: str) -> dict[str, Any]:
        found = lib.get(entry_id)
        if found is None:
            raise HTTPException(404, f"unknown entry {entry_id!r}")
        return found.view()

    @app.post("/templates/{entry_id}/instantiate")
    def instantiate_template(entry_id: str, body: InstantiateBody) -> dict[str, Any]:
        found = lib.get(entry_id)
        if found is None or found.catalog_entry is None:
            raise HTTPException(404, f"unknown template {entry_id!r}")
        try:
            result = instantiate(found.catalog_entry, body.params, body.client, body.neg_id,
                                 body.spec_version, body.provider, body.round, lib.library_id)
        except ValueError as error:
            raise HTTPException(422, str(error)) from None
        return result.model_dump(mode="json")

    @app.post("/submissions", status_code=202)
    async def submit(body: SubmitBody, authorization: str | None = Header(None)) -> dict[str, Any]:
        agent = agent_of(authorization)
        try:
            submission = await asyncio.to_thread(lib.submit, agent, body.entry, body.lean_text)
        except (SubmissionError, LibraryError) as error:
            raise HTTPException(422, str(error)) from None
        return submission.view()

    @app.get("/submissions")
    def submissions(status: str = "", agent: str = "", limit: int = 50) -> dict[str, Any]:
        if not lib.writable:
            return {"submissions": []}
        return {"submissions": [s.view() for s in lib.subs.list(status, agent, max(1, min(limit, 500)))]}

    @app.get("/submissions/{submission_id}")
    def submission(submission_id: str) -> dict[str, Any]:
        found = lib.submission(submission_id) if lib.writable else None
        if found is None:
            raise HTTPException(404, f"unknown submission {submission_id!r}")
        return found.view(with_text=True)

    @app.post("/entries/{entry_id}/review")
    async def review(entry_id: str, body: ReviewBody, authorization: str | None = Header(None)) -> dict[str, Any]:
        admin = admin_of(authorization)
        try:
            return await asyncio.to_thread(lib.review, entry_id, admin, body.note, body.unreview, body.verdict)
        except LibraryError as error:
            code = 404 if "unknown entry" in str(error) else 409
            raise HTTPException(code, str(error)) from None

    @app.get("/doc", response_class=PlainTextResponse)
    def doc() -> PlainTextResponse:
        return PlainTextResponse(lib.doc(), media_type="text/markdown; charset=utf-8")

    return app
