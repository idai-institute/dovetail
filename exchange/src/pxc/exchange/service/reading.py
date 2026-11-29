"""Reading negotiations, specs and packages."""
from __future__ import annotations

from typing import Any

from pxc.core.models import Negotiation, Spec, State

from .base import ROLES, ExchangeError, NotFound
from .validation import ValidationMixin


class ReadingMixin(ValidationMixin):

    def get_negotiation(self, agent: str, neg_id: str) -> Negotiation:
        self._party(agent, neg_id, executor_ok=True)
        return self._negotiation(neg_id)

    def list_negotiations(self, agent: str, state: str = "", role: str = "") -> dict[str, Any]:
        if state and state not in set(State):
            raise ExchangeError(f"unknown state {state!r}; one of {', '.join(State)}")
        if role not in ROLES:
            raise ExchangeError(f"role must be one of {ROLES}")
        return {"negotiations": self.store.summaries(agent, state, role)}

    def fetch_spec(self, agent: str, neg_id: str, version: int | None = None) -> Spec:
        row, _ = self._party(agent, neg_id)
        return self._spec(neg_id, row["spec_version"] if version is None else version)

    def fetch_package(self, agent: str, neg_id: str, round: int | None = None) -> dict[str, Any]:
        row, _ = self._party(agent, neg_id, executor_ok=True)
        number: int = row["round"] if round is None else round
        found = self.store.proposal(neg_id, number)
        if found is None:
            raise NotFound(f"{neg_id} has no proposal for round {number}")
        proposal, package = found
        return {"round": proposal.round, "package_sha256": proposal.package_sha256,
                "package": package, "executor": proposal.executor}
