"""The provider directory: identity and provider cards."""
from __future__ import annotations

from typing import Any

from pxc.core.digest import canonical
from pxc.core.models import AgentCard

from .base import Forbidden, NotFound, ServiceBase, TooLarge


class DirectoryMixin(ServiceBase):

    def whoami(self, agent: str) -> dict[str, Any]:
        return {"agent_id": agent, "exchange_id": self.exchange_id}

    def register_provider(self, agent: str, card: AgentCard) -> dict[str, Any]:
        if card.agent_id != agent:
            raise Forbidden(f"card.agent_id {card.agent_id!r} must be the caller {agent!r}")
        if len(canonical(card)) > self.settings.max_text_bytes:
            raise TooLarge(f"card exceeds {self.settings.max_text_bytes} bytes")
        self.store.put_card(card, self.clock.now())
        return {"ok": True}

    def list_providers(self, query: str = "", family: str = "") -> dict[str, Any]:
        words = query.lower().split()
        found = []
        for card in self.store.cards():
            haystack = " ".join([card.agent_id, card.display_name, card.description, *card.families]).lower()
            if (not family or family in card.families) and all(w in haystack for w in words):
                found.append(card)
        return {"providers": found}

    def get_card(self, agent_id: str) -> AgentCard:
        card = self.store.card(agent_id)
        if card is None:
            raise NotFound(f"no provider card for {agent_id!r}")
        return card
