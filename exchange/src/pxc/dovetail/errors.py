"""Stable, actionable errors shared by the CLI, HTTP and MCP interfaces."""
from __future__ import annotations

from typing import Any


class DovetailError(Exception):
    def __init__(self, code: str, message: str, *, details: dict[str, Any] | None = None,
                 next_actions: list[dict[str, Any]] | None = None, retryable: bool = False):
        super().__init__(message)
        self.code, self.message = code, message
        self.details, self.next_actions = details or {}, next_actions or []
        self.retryable = retryable

    def payload(self) -> dict[str, Any]:
        return {"code": self.code, "message": self.message, "details": self.details,
                "retryable": self.retryable, "next_actions": self.next_actions}


def require(condition: bool, code: str, message: str, **details: Any) -> None:
    if not condition:
        raise DovetailError(code, message, details=details)
