"""Events and deadlines: wake-ups for `wait_events`, expiry, and the `_mutation` decorator."""
from __future__ import annotations

import asyncio
import functools
from collections.abc import Callable, Coroutine
from datetime import datetime
from typing import Any, Concatenate

from pxc.core.models import EventKind, State

from ..store import iso
from .base import RECHECK_S
from .validation import ValidationMixin


def _mutation[S: EventsMixin, **P, T](method: Callable[Concatenate[S, datetime, str, P], T]
                                      ) -> Callable[Concatenate[S, str, P], Coroutine[Any, Any, T]]:
    """Expire overdue negotiations, run `method` in one transaction, then wake pollers."""
    @functools.wraps(method)
    async def wrapper(self: S, agent: str, *args: P.args, **kwargs: P.kwargs) -> T:
        now = self.clock.now()
        try:
            self._expire(now)
            with self.store.transaction():
                return method(self, now, agent, *args, **kwargs)
        finally:
            await self._notify()
    return wrapper


class EventsMixin(ValidationMixin):

    def _condition(self) -> asyncio.Condition:
        loop = asyncio.get_running_loop()
        if self._cond is None or self._cond_loop is not loop:
            self._cond, self._cond_loop = asyncio.Condition(), loop
        return self._cond

    async def _notify(self) -> None:
        cond = self._condition()
        async with cond:
            cond.notify_all()

    def _expire(self, now: datetime) -> list[str]:
        expired = []
        with self.store.transaction():
            for row in self.store.overdue(now):
                self.store.update_negotiation(row["neg_id"], now, state=State.EXPIRED, deadline_at=None)
                self._emit(row["neg_id"], EventKind.EXPIRED, "system", now, state=State.EXPIRED,
                           from_state=row["state"], deadline_at=iso(row["deadline_at"]))
                expired.append(row["neg_id"])
        return expired

    async def sweep(self, now: datetime | None = None) -> list[str]:
        """Move every live negotiation past its deadline to `expired`; returns their ids."""
        try:
            return self._expire(now or self.clock.now())
        finally:
            await self._notify()

    async def wait_events(self, agent: str, after: int = 0, timeout_s: float = 30,
                          limit: int = 100) -> dict[str, Any]:
        timeout = max(0.0, min(float(timeout_s), self.settings.wait_cap_s))
        limit = max(1, min(int(limit), 1000))
        loop = asyncio.get_running_loop()
        end = loop.time() + timeout
        cond = self._condition()
        async with cond:
            while True:
                events = self.store.events_for(agent, after, limit)
                remaining = end - loop.time()
                if events or remaining <= 0:
                    break
                try:
                    await asyncio.wait_for(cond.wait(), min(remaining, RECHECK_S))
                except TimeoutError:
                    pass
        return {"events": events, "last_event_id": events[-1].event_id if events else after}
