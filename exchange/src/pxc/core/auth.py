"""Bearer-token identity for MCP servers (exchange, executor). Tokens are stored hashed."""
from __future__ import annotations

import hashlib
from contextvars import ContextVar
from typing import Any

from mcp.server.mcpserver.exceptions import ToolError

from .db import Database
from .digest import new_token
from .models import check_agent_id

current_agent: ContextVar[str | None] = ContextVar("pxc_current_agent", default=None)


def _hash(token: str) -> str:
    return hashlib.sha256(token.encode()).hexdigest()


class TokenStore:
    def __init__(self, db: Database):
        self.db = db
        self.db.execute("""CREATE TABLE IF NOT EXISTS tokens (
            token_sha256 TEXT PRIMARY KEY, agent_id TEXT NOT NULL,
            created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP)""")

    def issue(self, agent_id: str, token: str | None = None) -> str:
        check_agent_id(agent_id)
        token = token or new_token()
        self.db.execute("INSERT OR REPLACE INTO tokens (token_sha256, agent_id) VALUES (?, ?)",
                        (_hash(token), agent_id))
        return token

    def lookup(self, token: str) -> str | None:
        row = self.db.one("SELECT agent_id FROM tokens WHERE token_sha256 = ?", (_hash(token),))
        return row["agent_id"] if row else None


class BearerAuthMiddleware:
    """ASGI middleware: resolve `Authorization: Bearer <token>` to an agent id for the request.

    Unauthenticated requests still reach the app (so tools can explain the error); tools call
    `require_agent()` to enforce identity.
    """

    def __init__(self, app: Any, tokens: TokenStore):
        self.app, self.tokens = app, tokens

    async def __call__(self, scope: dict, receive: Any, send: Any) -> None:
        if scope["type"] != "http":
            return await self.app(scope, receive, send)
        agent = None
        for key, value in scope.get("headers", []):
            if key == b"authorization" and value[:7].lower() == b"bearer ":
                agent = self.tokens.lookup(value[7:].decode().strip())
        reset = current_agent.set(agent)
        try:
            await self.app(scope, receive, send)
        finally:
            current_agent.reset(reset)


def require_agent() -> str:
    agent = current_agent.get()
    if agent is None:
        raise ToolError("unauthenticated: send Authorization: Bearer <token> issued for this server")
    return agent
