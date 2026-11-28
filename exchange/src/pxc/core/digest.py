"""Canonical JSON and SHA-256. Every party must compute identical digests for identical content."""
from __future__ import annotations

import hashlib
import json
import secrets
from typing import Any

from pydantic import BaseModel


def canonical(value: Any) -> bytes:
    if isinstance(value, BaseModel):
        value = value.model_dump(mode="json")
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def digest(value: Any) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def new_neg_id() -> str:
    return "ng_" + secrets.token_hex(6)


def new_token() -> str:
    return "pxc_" + secrets.token_urlsafe(24)
