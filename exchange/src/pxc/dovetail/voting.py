"""Unanimous public ballots with persistent, domain-separated signing locks."""
from __future__ import annotations

import time
from typing import Any, Callable, Literal

from pydantic import Field

from .encoding import digest
from .profiles import ETHEREUM_PROFILES
from .errors import require
from .identity import KeyStore, verify
from .models import Contract, Digest, Name, ProjectSpec, SignedRecord
from .store import Store


class Session(Contract):
    schema_version: Literal["dovetail-ballot-session-v1"] = "dovetail-ballot-session-v1"
    spec_digest: Digest
    candidate_digest: Digest
    session: Name
    anchor: dict[str, Any] = Field(default_factory=dict)


class Ballot(Contract):
    schema_version: Literal["dovetail-ballot-v1"] = "dovetail-ballot-v1"
    context: Digest
    voter: Name
    choice: int = Field(ge=0, le=15)


class SignedBallot(Contract):
    kind: Literal["ballot"] = "ballot"
    ballot: Ballot
    signature: SignedRecord


class Proposal(Contract):
    schema_version: Literal["dovetail-tally-v1"] = "dovetail-tally-v1"
    context: Digest
    ballots: list[SignedBallot] = Field(min_length=3, max_length=3)
    counts: list[int] = Field(min_length=2, max_length=16)
    winner: int = Field(ge=0, le=15)


class Attestation(Contract):
    kind: Literal["attestation"] = "attestation"
    proposal: Proposal
    signature: SignedRecord


class Certificate(Contract):
    kind: Literal["certificate"] = "certificate"
    proposal: Proposal
    signatures: list[SignedRecord] = Field(min_length=3, max_length=3)


class Voting:
    def __init__(self, store: Store, keys: KeyStore, actor: str, spec: ProjectSpec,
                 session: Session, core: Callable[..., Any]):
        self.store, self.keys, self.actor = store, keys, actor
        self.spec, self.session, self.core = spec, session, core
        self.context = digest(session)
        self.roster = {p.identity: p.public_key for p in spec.participants}
        self.names = sorted(self.roster)
        self.choices = spec.parameters["choices"]
        require(spec.profile in {"voting-unanimous-v1", *ETHEREUM_PROFILES}, "profile_mismatch",
                "This project does not use the unanimous voting runtime.")
        require(session.spec_digest == digest(spec), "session_mismatch", "Session belongs to another specification.")

    def open(self) -> dict[str, Any]:
        configuration = self.store.put(self.session)
        self.store.db.execute("INSERT OR IGNORE INTO sessions VALUES(?,?,?,?,NULL,?)",
                              (self.context, self.spec.project, self.actor, configuration, time.time()))
        return self.status()

    def _locked_signature(self, purpose: str, subject: str) -> SignedRecord:
        with self.store.transaction():
            old = self.store.db.execute("SELECT * FROM signing_locks WHERE purpose=? AND context=? AND signer=?",
                                        (purpose, self.context, self.actor)).fetchone()
            require(self.core("lock", previous=old["subject"] if old else None, proposed=subject) is True,
                    "signing_locked", "This identity already signed a different value for this protocol instance.",
                    purpose=purpose, context=self.context)
            if old:
                return SignedRecord.model_validate(self.store.get(old["record_digest"]))
            signed = self.keys.sign(self.actor, purpose, subject, self.context)
            artifact = self.store.put(signed)
            self.store.db.execute("INSERT INTO signing_locks VALUES(?,?,?,?,?)",
                                  (purpose, self.context, self.actor, subject, artifact))
        return signed

    def _check_ballot(self, signed: SignedBallot) -> None:
        ballot = signed.ballot
        require(ballot.context == self.context, "session_mismatch", "Ballot belongs to another protocol instance.")
        require(ballot.voter == signed.signature.signer, "signer_mismatch", "A ballot must be signed by its voter.")
        require(ballot.choice < len(self.choices), "choice_invalid", "Ballot names an unavailable choice.")
        verify(signed.signature, purpose="ballot", subject=digest(ballot), context=self.context, trusted_keys=self.roster)

    def _check_proposal(self, proposal: Proposal) -> None:
        require(proposal.context == self.context, "session_mismatch", "Tally belongs to another protocol instance.")
        require([b.ballot.voter for b in proposal.ballots] == self.names, "roster_mismatch",
                "A tally must contain exactly one ballot per roster member in canonical identity order.")
        for ballot in proposal.ballots:
            self._check_ballot(ballot)
        votes = [b.ballot.choice for b in proposal.ballots]
        expected = self.core("tally", choices=len(self.choices), ballots=votes)
        require(expected is not None and proposal.winner == expected
                and proposal.counts == [votes.count(i) for i in range(len(self.choices))],
                "tally_mismatch", "The certified native core disagrees with the proposed tally.")

    def _remember(self, kind: str, signer: str, subject: str, value: Any) -> None:
        artifact = self.store.put(value)
        count = self.store.db.execute("SELECT count(*) FROM messages WHERE context=? AND kind=? AND signer=?",
                                      (self.context, kind, signer)).fetchone()[0]
        previous = self.store.db.execute("SELECT digest FROM messages WHERE context=? AND kind=? AND signer=? AND subject=?",
                                         (self.context, kind, signer, subject)).fetchone()
        require(previous is not None or count < 2, "equivocation_limit",
                "Two conflicting signed messages already demonstrate this participant's equivocation.")
        self.store.db.execute("INSERT OR IGNORE INTO messages VALUES(?,?,?,?,?)",
                              (self.context, kind, signer, subject, artifact))

    def cast(self, choice: int) -> dict[str, Any]:
        require(0 <= choice < len(self.choices), "choice_invalid", "Choose an index from the approved choices.")
        ballot = Ballot(context=self.context, voter=self.actor, choice=choice)
        signed = SignedBallot(ballot=ballot, signature=self._locked_signature("ballot", digest(ballot)))
        self.receive(signed.model_dump(mode="json"))
        return signed.model_dump(mode="json")

    def proposal(self) -> Proposal:
        received = self._messages("ballot")
        by_signer = {name: [b for b in received if b["ballot"]["voter"] == name] for name in self.names}
        missing = [name for name, ballots in by_signer.items() if not ballots]
        conflicting = [name for name, ballots in by_signer.items() if len(ballots) > 1]
        require(not missing, "ballots_missing", "Wait for every participant's signed ballot.", missing=missing)
        require(not conflicting, "equivocation", "A participant supplied conflicting ballots; do not attest a tally.",
                participants=conflicting)
        ballots = [SignedBallot.model_validate(by_signer[name][0]) for name in self.names]
        votes = [b.ballot.choice for b in ballots]
        return Proposal(context=self.context, ballots=ballots,
                        counts=[votes.count(i) for i in range(len(self.choices))],
                        winner=self.core("tally", choices=len(self.choices), ballots=votes))

    def attest(self) -> dict[str, Any]:
        proposal = self.proposal()
        self._check_proposal(proposal)
        own = next(b for b in proposal.ballots if b.ballot.voter == self.actor)
        lock = self.store.db.execute("SELECT subject FROM signing_locks WHERE purpose='ballot' AND context=? AND signer=?",
                                     (self.context, self.actor)).fetchone()
        require(lock is not None and lock["subject"] == digest(own.ballot), "own_ballot_missing",
                "This node must have durably recorded its own ballot before attesting a tally.")
        attestation = Attestation(proposal=proposal, signature=self._locked_signature("attestation", digest(proposal)))
        self.receive(attestation.model_dump(mode="json"))
        return attestation.model_dump(mode="json")

    def verify_certificate(self, certificate: Certificate) -> dict[str, Any]:
        self._check_proposal(certificate.proposal)
        require([s.signer for s in certificate.signatures] == self.names, "roster_mismatch",
                "Certificate signatures must contain the entire roster exactly once in canonical order.")
        for signature in certificate.signatures:
            verify(signature, purpose="attestation", subject=digest(certificate.proposal),
                   context=self.context, trusted_keys=self.roster)
        require(self.core("complete", signers=[self.names.index(s.signer) for s in certificate.signatures]) is True,
                "certificate_incomplete", "The native core rejected the certificate's signer roster.")
        return {"valid": True, "certificate_digest": digest(certificate), "context": self.context,
                "winner": certificate.proposal.winner, "choice": self.choices[certificate.proposal.winner],
                "counts": certificate.proposal.counts}

    def receive(self, message: dict[str, Any]) -> dict[str, Any]:
        kind = message.get("kind")
        if kind == "ballot":
            ballot = SignedBallot.model_validate(message)
            self._check_ballot(ballot)
            self._remember(kind, ballot.ballot.voter, digest(ballot.ballot), ballot)
        elif kind == "attestation":
            attestation = Attestation.model_validate(message)
            self._check_proposal(attestation.proposal)
            verify(attestation.signature, purpose="attestation", subject=digest(attestation.proposal),
                   context=self.context, trusted_keys=self.roster)
            self._remember(kind, attestation.signature.signer, digest(attestation.proposal), attestation)
            for ballot in attestation.proposal.ballots:
                self._remember("ballot", ballot.ballot.voter, digest(ballot.ballot), ballot)
        elif kind == "certificate":
            certificate = Certificate.model_validate(message)
            self.verify_certificate(certificate)
            old = self.store.db.execute("SELECT certificate_digest FROM sessions WHERE context=?", (self.context,)).fetchone()
            require(old is not None, "session_missing", "Open this session before importing messages.")
            require(old[0] is None or digest(self.store.get(old[0])["proposal"]) == digest(certificate.proposal), "conflicting_certificate",
                    "A different complete certificate is already recorded. Preserve both and investigate key or storage compromise.")
            self.store.db.execute("UPDATE sessions SET certificate_digest=? WHERE context=?",
                                  (self.store.put(certificate), self.context))
        else:
            require(False, "message_invalid", "Expected a signed ballot, attestation or complete certificate.")
        return {"accepted": True, "kind": kind, "context": self.context}

    def _messages(self, kind: str) -> list[dict[str, Any]]:
        return [self.store.get(row[0]) for row in self.store.db.execute(
            "SELECT digest FROM messages WHERE context=? AND kind=? ORDER BY signer,subject", (self.context, kind))]

    def certify(self) -> dict[str, Any]:
        proposal = self.proposal()
        attestations = [Attestation.model_validate(a) for a in self._messages("attestation")]
        matching = {a.signature.signer: a.signature for a in attestations if digest(a.proposal) == digest(proposal)}
        missing = sorted(set(self.names) - set(matching))
        require(not missing, "attestations_missing", "Every participant must attest this exact tally.", missing=missing)
        certificate = Certificate(proposal=proposal, signatures=[matching[name] for name in self.names])
        self.receive(certificate.model_dump(mode="json"))
        return {"certificate": certificate.model_dump(mode="json"), **self.verify_certificate(certificate)}

    def status(self) -> dict[str, Any]:
        row = self.store.db.execute("SELECT * FROM sessions WHERE context=?", (self.context,)).fetchone()
        require(row is not None, "session_missing", "Open this session before reading its state.")
        ballots = self._messages("ballot")
        attestations = self._messages("attestation")
        certificate = self.store.get(row["certificate_digest"]) if row["certificate_digest"] else None
        return {"context": self.context, "configuration": self.session.model_dump(mode="json"),
                "state": "certified" if certificate else "collecting",
                "choices": self.choices, "ballots": ballots, "attestations": attestations, "certificate": certificate,
                "missing_ballots": sorted(set(self.names) - {b["ballot"]["voter"] for b in ballots}),
                "boundary": "Unanimity guarantees agreement under the accepted assumptions; withholding can block progress."}
