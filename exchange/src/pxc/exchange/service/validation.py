"""Validation helpers: text and payload caps, digests, days, party lookup and transitions."""
from __future__ import annotations

from datetime import datetime
from pathlib import PurePosixPath
from typing import Any

from pxc.core.digest import canonical
from pxc.core.models import Event, EventKind, Negotiation, Package, Spec, SpecSource, State

from ..states import RULES, Action, Role, TransitionError, check_days, next_state
from .base import SHA256, Conflict, ExchangeError, Forbidden, NotFound, ServiceBase, TooLarge


class ValidationMixin(ServiceBase):
    def _text(self, value: str, name: str) -> str:
        if len(value.encode()) > self.settings.max_text_bytes:
            raise TooLarge(f"{name} exceeds {self.settings.max_text_bytes} bytes")
        return value

    def _payload(self, value: SpecSource | Package, name: str) -> None:
        size = len(canonical(value))
        if size > self.settings.max_payload_bytes:
            raise TooLarge(f"{name} is {size} bytes, over the {self.settings.max_payload_bytes} cap")
        for path in value.files:
            parts = PurePosixPath(path).parts
            if not path or path.startswith("/") or "\\" in path or ".." in parts:
                raise ExchangeError(f"{name} has an invalid file path {path!r}")

    def _sha(self, value: str | None, name: str) -> str | None:
        if value is not None and not SHA256.match(value):
            raise ExchangeError(f"{name} must be 64 lowercase hex characters")
        return value

    def _days(self, days: float | None, name: str = "respond_days") -> float | None:
        if days is None:
            return None
        try:
            return check_days(float(days), self.settings, name)
        except TransitionError as error:
            raise ExchangeError(str(error)) from None

    def _party(self, agent: str, neg_id: str, executor_ok: bool = False) -> tuple[dict[str, Any], Role]:
        row = self.store.row(neg_id)
        if row is not None:
            if agent == row["client"]:
                return row, Role.CLIENT
            if agent == row["provider"]:
                return row, Role.PROVIDER
            if executor_ok and agent == row["executor_id"]:
                return row, Role.EXECUTOR
        raise NotFound(f"no negotiation {neg_id!r} visible to {agent}")

    @staticmethod
    def _step(row: dict[str, Any], role: Role, action: Action) -> State:
        try:
            return next_state(row["state"], role, action)
        except TransitionError as error:
            refusal = Conflict if (action, role) in RULES else Forbidden
            raise refusal(f"{row['neg_id']}: {error}") from None

    def _spec(self, neg_id: str, version: int) -> Spec:
        spec = self.store.spec(neg_id, version)
        if spec is None:
            raise NotFound(f"{neg_id} has no spec version {version}")
        return spec

    def _negotiation(self, neg_id: str) -> Negotiation:
        negotiation = self.store.negotiation(neg_id)
        assert negotiation is not None
        return negotiation

    def _emit(self, neg_id: str, kind: EventKind, actor: str, now: datetime, **data: Any) -> Event:
        return self.store.insert_event(neg_id, kind, actor, data, now)
