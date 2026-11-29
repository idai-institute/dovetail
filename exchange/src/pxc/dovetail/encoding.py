"""Canonical, finite JSON and content identities for the protocol lifecycle."""
from __future__ import annotations

import hashlib
import json
from typing import Any

from pydantic import BaseModel

from .errors import DovetailError


def canonical(value: Any) -> bytes:
    if isinstance(value, BaseModel):
        value = value.model_dump(mode="json")
    try:
        return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                          allow_nan=False).encode("utf-8")
    except (ValueError, TypeError, UnicodeError, RecursionError) as error:
        raise DovetailError("invalid_json", "Values must be finite, valid UTF-8 JSON.") from error


def digest(value: Any) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


def blob_digest(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def _unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise DovetailError("invalid_json", f"Duplicate JSON field: {key}")
        result[key] = value
    return result


def _invalid_constant(value: str) -> Any:
    raise DovetailError("invalid_json", f"Non-finite JSON value: {value}")


def decode(value: bytes | str) -> Any:
    try:
        result = json.loads(value, object_pairs_hook=_unique_pairs, parse_constant=_invalid_constant)
        canonical(result)
        return result
    except (ValueError, UnicodeError, RecursionError) as error:
        raise DovetailError("invalid_json", "Input is not valid, finite JSON.") from error
