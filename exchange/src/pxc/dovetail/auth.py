"""Expiring, revocable bearer capabilities bound to a single local identity."""
from __future__ import annotations

import hashlib
import secrets
import time
from typing import Literal

from pydantic import Field

from .encoding import canonical, decode
from .errors import require
from .models import Contract, Digest


class IssueArgs(Contract):
    access: Literal["read", "operate"] = "read"
    expires_in_seconds: int = Field(default=3600, ge=60, le=2_592_000)


class RevokeArgs(Contract):
    token_digest: Digest


def authenticate(store, authorization: str | None) -> dict:
    require(authorization is not None and authorization.startswith("Bearer ") and len(authorization) <= 512,
            "unauthorized", "A scoped bearer token is required.")
    identity = hashlib.sha256(authorization[7:].encode()).hexdigest()
    row = store.db.execute("SELECT * FROM tokens WHERE hash=?", (identity,)).fetchone()
    require(row is not None and not row["revoked"] and row["expires_at"] > time.time(),
            "unauthorized", "The bearer token is invalid, expired or revoked.")
    return {"actor": row["actor"], "scopes": decode(row["scopes"]), "token_digest": identity}


def install(service) -> None:
    def issue(args: IssueArgs):
        require(service.local_control, "local_control_required", "Issue capabilities through the local Dovetail CLI.")
        actor = service._actor()
        token = "dvt_" + secrets.token_urlsafe(32)
        identity = hashlib.sha256(token.encode()).hexdigest()
        expiration = time.time() + args.expires_in_seconds
        service.store.db.execute("INSERT INTO tokens VALUES(?,?,?,?,0)",
                                  (identity, actor, canonical({"access": args.access}).decode(), expiration))
        return {"token": token, "token_digest": identity, "actor": actor, "access": args.access,
                "expires_at": expiration, "boundary": "This capability acts only as this identity. Operate capabilities can approve and sign protocol actions."}

    def revoke(args: RevokeArgs):
        require(service.local_control, "local_control_required", "Revoke capabilities through the local Dovetail CLI.")
        changed = service.store.db.execute("UPDATE tokens SET revoked=1 WHERE hash=? AND actor=?", (args.token_digest, service._actor()))
        require(changed.rowcount == 1, "token_missing", "No capability with this digest belongs to the current identity.")
        return {"token_digest": args.token_digest, "revoked": True}

    service.register("auth.issue", IssueArgs, issue, "Create an expiring local identity capability; read access cannot sign or change state.")
    service.register("auth.revoke", RevokeArgs, revoke, "Revoke a capability by its public digest.")
