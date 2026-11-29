"""The exchange's Python API. MCP tools and REST routes are thin wrappers; tests may call it directly.

Every method takes the acting agent id first. Methods that emit events are coroutines: they first
expire overdue negotiations, then run in one transaction, then wake `wait_events` pollers.
"""
from __future__ import annotations

from .base import RECHECK_S, ROLES, SHA256, Conflict, ExchangeError, Forbidden, NotFound, TooLarge
from .directory import DirectoryMixin
from .execution import ExecutionMixin
from .negotiation import NegotiationMixin
from .reading import ReadingMixin
from .review import ReviewMixin

__all__ = ["RECHECK_S", "ROLES", "SHA256", "Conflict", "ExchangeError", "ExchangeService", "Forbidden",
           "NotFound", "TooLarge"]


class ExchangeService(DirectoryMixin, ReadingMixin, NegotiationMixin, ReviewMixin, ExecutionMixin):
    """Composes the section mixins; state lives in `base.ServiceBase`."""
