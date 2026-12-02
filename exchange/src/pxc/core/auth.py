"""Bearer-token identity for MCP servers (exchange, executor). Tokens are stored hashed.

Open registration (`TokenStore.open_registration = N`, from `open_registration` in host.toml): a token
`<agent_id>.<secret>` this server has never seen registers `agent_id` on first use, if no token is held
for that id yet and fewer than N agents registered this way. The client makes the token itself
(`pxc agent token`) and sends the same one to the exchange and the executor, so nobody issues it.
0 closes registration again; agents already registered keep working.

Shared ids (`TokenStore.shared`, host.toml `shared_agents`, e.g. the demo's `client`): any number of
self-made `<id>.<secret>` tokens register for a listed id, outside the cap, so many people can act as
that one agent (and see and act on its negotiations). Removing the id stops new tokens.
"""
from __future__ import annotations

import hashlib
import re
import secrets
from contextvars import ContextVar
from typing import Any

from mcp.server.mcpserver.exceptions import ToolError

from .db import Database
from .digest import new_token
from .models import check_agent_id

current_agent: ContextVar[str | None] = ContextVar("pxc_current_agent", default=None)


def _hash(token: str) -> str:
    return hashlib.sha256(token.encode()).hexdigest()


OPEN_SECRET = re.compile(r"^[A-Za-z0-9_-]{32,128}$")


class TokenStore:
    def __init__(self, db: Database, open_registration: int = 0, shared: frozenset[str] = frozenset()):
        self.db = db
        self.open_registration = open_registration
        self.shared = shared
        self.db.execute("""CREATE TABLE IF NOT EXISTS tokens (
            token_sha256 TEXT PRIMARY KEY, agent_id TEXT NOT NULL,
            created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP)""")
        self.db.execute("""CREATE TABLE IF NOT EXISTS open_agents (
            agent_id TEXT PRIMARY KEY, created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP)""")

    def issue(self, agent_id: str, token: str | None = None) -> str:
        check_agent_id(agent_id)
        token = token or new_token()
        self.db.execute("INSERT OR REPLACE INTO tokens (token_sha256, agent_id) VALUES (?, ?)",
                        (_hash(token), agent_id))
        return token

    def lookup(self, token: str) -> str | None:
        row = self.db.one("SELECT agent_id FROM tokens WHERE token_sha256 = ?", (_hash(token),))
        if row:
            return row["agent_id"]
        return self._register(token) if self.open_registration > 0 or self.shared else None

    def _register(self, token: str) -> str | None:
        agent_id, _, secret = token.partition(".")
        if not OPEN_SECRET.match(secret):
            return None
        try:
            check_agent_id(agent_id)
        except ValueError:
            return None
        if agent_id in self.shared:
            self.db.execute("INSERT OR IGNORE INTO tokens (token_sha256, agent_id) VALUES (?, ?)",
                            (_hash(token), agent_id))
            return agent_id
        if self.open_registration <= 0:
            return None
        with self.db.transaction() as conn:
            if conn.execute("SELECT 1 FROM tokens WHERE agent_id = ?", (agent_id,)).fetchone():
                return None
            if conn.execute("SELECT COUNT(*) FROM open_agents").fetchone()[0] >= self.open_registration:
                return None
            conn.execute("INSERT INTO tokens (token_sha256, agent_id) VALUES (?, ?)", (_hash(token), agent_id))
            conn.execute("INSERT INTO open_agents (agent_id) VALUES (?)", (agent_id,))
        return agent_id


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
        raise ToolError("unauthenticated: send Authorization: Bearer <token> issued for this server (where "
                        "registration is open, a token from `pxc agent token` registers you on first use)")
    return agent


def new_open_token(agent_id: str) -> str:
    """A token that registers `agent_id` on first use where registration is open."""
    return f"{check_agent_id(agent_id)}.{secrets.token_urlsafe(32)}"
