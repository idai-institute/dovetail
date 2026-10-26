"""Shared state, constants and the refusal type for the `ExchangeService` mixins."""
from __future__ import annotations

import asyncio
import re

from mcp.server.mcpserver.exceptions import ToolError

from pxc.core.clock import Clock

from ..settings import ExchangeSettings
from ..store import ExchangeStore

SHA256 = re.compile(r"^[0-9a-f]{64}$")
RECHECK_S = 2.0  # wait_events re-reads the db this often even without a notification
ROLES = ("", "client", "provider", "executor")


class ExchangeError(ToolError):
    """An anticipated refusal; MCP callers receive the message as a tool error.

    `status` is the HTTP status the REST twin answers with; subclasses only refine it.
    """
    status = 422


class Forbidden(ExchangeError):
    status = 403


class NotFound(ExchangeError):
    status = 404


class Conflict(ExchangeError):
    """An illegal state transition, a stale round or digest, or an id already used."""
    status = 409


class TooLarge(ExchangeError):
    status = 413


class ServiceBase:
    def __init__(self, store: ExchangeStore, clock: Clock, settings: ExchangeSettings):
        self.store, self.clock, self.settings = store, clock, settings
        self.exchange_id = store.exchange_id
        self._cond: asyncio.Condition | None = None
        self._cond_loop: asyncio.AbstractEventLoop | None = None
