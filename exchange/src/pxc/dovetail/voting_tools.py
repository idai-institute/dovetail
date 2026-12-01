"""Agent operations for independent local protocol participants."""
from __future__ import annotations

from typing import Any

from pydantic import Field

from .deployment import active_runtime
from .encoding import canonical
from .profiles import ETHEREUM_PROFILES
from .errors import DovetailError, require
from .models import Contract, Digest, Name, ProjectSpec
from .voting import Session, Voting


class OpenArgs(Contract):
    project: Name
    session: Name
    anchor: dict[str, Any] = Field(default_factory=dict)


class SessionArgs(Contract):
    context: Digest


class CastArgs(SessionArgs):
    choice: int = Field(ge=0, le=15)


class ReceiveArgs(SessionArgs):
    message: dict[str, Any]


def session_node(service, context: str) -> Voting:
    row = service.store.db.execute("SELECT * FROM sessions WHERE context=?", (context,)).fetchone()
    require(row is not None and row["actor"] == service._actor(), "session_missing", "This participant has not opened this session.")
    session = Session.model_validate(service.store.get(row["configuration_digest"]))
    release, spec, core = active_runtime(service, row["project"])
    require(session.spec_digest == release.spec_digest and session.candidate_digest == release.candidate_digest,
            "session_stale", "This session belongs to an earlier deployment. Open a new session for the new candidate.")
    return Voting(service.store, service.keys, service._actor(), spec, session, core)


def install(service) -> None:
    def status(args: SessionArgs):
        row = service.store.db.execute("SELECT * FROM sessions WHERE context=? AND actor=?", (args.context, service._actor())).fetchone()
        require(row is not None, "session_missing", "This participant has no record of the session.")
        session = Session.model_validate(service.store.get(row["configuration_digest"]))
        spec = ProjectSpec.model_validate(service.store.get(session.spec_digest))
        require(service._roster(spec).get(service._actor()) == service.keys.public(service._actor())["public_key"],
                "identity_key_mismatch", "Historical session belongs to a different signing identity.")
        def inactive(*_args, **_kwargs):
            raise DovetailError("historical_read_only", "Historical inspection cannot execute or sign protocol operations.")
        result = Voting(service.store, service.keys, service._actor(), spec, session, inactive).status()
        try:
            session_node(service, args.context)
            result["execution_enabled"] = True
        except DovetailError as error:
            result.update(execution_enabled=False, execution_blocked_by=error.code)
        return result

    def open_session(args: OpenArgs):
        release, spec, core = active_runtime(service, args.project)
        require(not args.anchor or spec.profile in ETHEREUM_PROFILES, "anchor_unsupported", "Only the Ethereum profile accepts a chain anchor.")
        if spec.profile in ETHEREUM_PROFILES:
            from .ethereum_deploy import binding
            _row, _spec, _release, _artifact, _rpc, anchor = binding(service, args.project)
            require(not args.anchor or args.anchor == anchor, "session_anchor_mismatch", "Session anchor differs from the independently checked contract.")
        else:
            anchor = {}
        session = Session(spec_digest=release.spec_digest, candidate_digest=release.candidate_digest,
                          session=args.session, anchor=anchor)
        if anchor:
            from .encoding import digest
            scope = digest({"chain_id": anchor["chain_id"], "genesis_hash": anchor["genesis_hash"],
                            "contract_address": anchor["contract_address"]})
            with service.store.transaction():
                old = service.store.db.execute("SELECT subject FROM signing_locks WHERE purpose='ethereum-instance' AND context=? AND signer=?",
                                               (scope, service._actor())).fetchone()
                require(old is None or old[0] == digest(session), "contract_session_locked", "This contract is already bound to another protocol instance.")
                service.store.db.execute("INSERT OR IGNORE INTO signing_locks VALUES('ethereum-instance',?,?,?,?)",
                                          (scope, service._actor(), digest(session), service.store.put(session)))
        return Voting(service.store, service.keys, service._actor(), spec, session, core).open()

    def receive(args: ReceiveArgs):
        require(len(canonical(args.message)) <= 262144, "message_limit", "Peer messages cannot exceed 256 KiB.")
        return session_node(service, args.context).receive(args.message)

    for name, arguments, handler, summary, read_only in [
        ("voting.open", OpenArgs, open_session, "Open an exact-specification public ballot instance on this deployed node.", False),
        ("voting.cast", CastArgs, lambda a: session_node(service, a.context).cast(a.choice), "Durably lock and sign this node's public ballot; retries preserve the same vote.", False),
        ("voting.receive", ReceiveArgs, receive, "Independently verify and retain a peer's public signed protocol message.", False),
        ("voting.attest", SessionArgs, lambda a: session_node(service, a.context).attest(), "Check every ballot and the native tally, then durably lock one result root.", False),
        ("voting.certify", SessionArgs, lambda a: session_node(service, a.context).certify(), "Assemble and independently check all three signatures on one tally.", False),
        ("voting.status", SessionArgs, status, "Inspect current or historical ballots and certificates, including paused and superseded deployments.", True),
    ]:
        service.register(name, arguments, handler, summary, read_only)
