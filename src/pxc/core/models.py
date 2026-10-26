"""Wire and storage types shared by every area. Changing a field here changes the protocol."""
from __future__ import annotations

import re
from datetime import datetime
from enum import StrEnum
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, Field, field_validator

AGENT_ID = re.compile(r"^[a-z][a-z0-9_]{0,31}$")
NEG_ID = re.compile(r"^ng_[0-9a-f]{12}$")


class Model(BaseModel):
    model_config = ConfigDict(extra="forbid")


class State(StrEnum):
    POSED = "posed"
    PROPOSED = "proposed"
    REVIEWING = "reviewing"
    COUNTERED = "countered"
    ACCEPTED = "accepted"
    EXECUTING = "executing"
    COMPLETED = "completed"
    FAILED = "failed"
    DECLINED = "declined"
    EXPIRED = "expired"
    WITHDRAWN = "withdrawn"


TERMINAL = frozenset({State.COMPLETED, State.FAILED, State.DECLINED, State.EXPIRED, State.WITHDRAWN})


class EventKind(StrEnum):
    POSED = "posed"
    PROPOSED = "proposed"
    DECLINED = "declined"
    COUNTERED = "countered"
    REVIEWING = "reviewing"
    REVIEW_REQUESTED = "review_requested"
    REVIEW_DECIDED = "review_decided"
    ACCEPTED = "accepted"
    EXECUTING = "executing"
    COMPLETED = "completed"
    FAILED = "failed"
    EXPIRED = "expired"
    WITHDRAWN = "withdrawn"
    MESSAGE = "message"


class DeclineCode(StrEnum):
    CANNOT_PROVIDE = "cannot_provide"
    UNTRUSTED_CLIENT = "untrusted_client"
    OUT_OF_SCOPE = "out_of_scope"
    UNSATISFIED = "unsatisfied"  # client: the proposal does not meet its requirements
    OTHER = "other"


# Agent ids become Lean module-name components, so Lean keywords are refused.
LEAN_KEYWORDS = frozenset({
    "abbrev", "axiom", "by", "class", "def", "deriving", "do", "else", "end", "example", "export", "fun",
    "have", "if", "import", "in", "inductive", "instance", "let", "match", "mutual", "namespace", "open",
    "private", "protected", "section", "show", "structure", "then", "theorem", "universe", "variable",
    "where", "with"})


def check_agent_id(value: str) -> str:
    if not AGENT_ID.match(value) or value in LEAN_KEYWORDS:
        raise ValueError(f"agent id must match {AGENT_ID.pattern} and not be a Lean keyword: {value!r}")
    return value


# --- directory -------------------------------------------------------------------------------

class ExchangeRef(Model):
    exchange_id: str
    url: str


class ExecutorRef(Model):
    executor_id: str
    url: str


class AgentCard(Model):
    """What a provider advertises. Clients pick an exchange and executor both sides list."""
    agent_id: str
    display_name: str = ""
    description: str = ""
    families: list[str] = Field(default_factory=list)  # library families or free-form capability tags
    exchanges: list[ExchangeRef] = Field(default_factory=list)
    executors: list[ExecutorRef] = Field(default_factory=list)
    libraries: list[str] = Field(default_factory=list)

    _check = field_validator("agent_id")(check_agent_id)


# --- specs and packages ----------------------------------------------------------------------

class LibraryRef(Model):
    library_id: str  # e.g. "pxc-library"
    entry_id: str  # e.g. "data-access/projection"
    params: dict[str, Any] = Field(default_factory=dict)


class SpecSource(Model):
    """A machine-checkable requirement: a Lean module defining a `Verification.Specification`.

    `files` maps paths relative to the Dovetail tree to Lean text. For a library spec the files are
    the library's instantiation and `library` records where they came from.
    """
    module: str  # e.g. Dovetail.Exchange.Requests.alice.Nabc123def456V1
    declaration: str  # e.g. Dovetail.Exchange.Requests.alice.Nabc123def456V1.specification
    files: dict[str, str]
    library: LibraryRef | None = None


class Spec(Model):
    version: int
    english: str
    source: SpecSource
    source_sha256: str  # digest.digest(source)
    seal_sha256: str | None = None  # informative copy; each party trusts only its own sealed digest


class PackageIO(Model):
    """Execution contract. The entrypoint reads one JSON object {slot: payload} on stdin and prints
    one JSON object {slot: value}. Roles: "client", "provider" or "both"."""
    inputs: dict[str, Literal["client", "provider"]] = Field(default_factory=dict)
    outputs: dict[str, Literal["client", "provider", "both"]] = Field(default_factory=dict)


class Package(Model):
    """The agreement: everybody runs exactly these files."""
    files: dict[str, str]  # paths relative to the Dovetail tree -> Lean text
    manifest: dict[str, Any]  # Dovetail verification manifest (schema, module, bundle, certificate, ...)
    entrypoint: str | None = None  # Lean file run with `lake env lean --run` by the executor
    io: PackageIO | None = None
    library: LibraryRef | None = None  # set when this is a library reference package
    notes: str = ""


class Proposal(Model):
    round: int
    package_sha256: str
    executor: ExecutorRef | None = None
    notes: str = ""
    at: datetime


class Review(Model):
    review_id: str
    requested_by: str
    summary: str
    status: Literal["pending", "approved", "rejected"] = "pending"
    note: str = ""
    requested_at: datetime
    decided_at: datetime | None = None


class Agreement(Model):
    exchange_id: str
    neg_id: str
    round: int
    spec_version: int
    spec_source_sha256: str
    package_sha256: str
    executor: ExecutorRef | None
    client: str
    provider: str
    at: datetime


class Message(Model):
    sender: str
    text: str
    at: datetime


class Negotiation(Model):
    neg_id: str
    exchange_id: str
    client: str
    provider: str
    title: str
    state: State
    deadline_at: datetime | None
    spec_version: int
    round: int  # number of proposals so far
    specs: list[Spec]
    proposals: list[Proposal]
    messages: list[Message] = Field(default_factory=list)
    reviews: list[Review] = Field(default_factory=list)
    agreement: Agreement | None = None
    decline: dict[str, str] | None = None  # {"by", "code", "reason"}
    created_at: datetime
    updated_at: datetime


class Event(Model):
    event_id: int  # monotonic per exchange
    exchange_id: str
    neg_id: str
    kind: EventKind
    actor: str  # agent id, "system" or "human:<agent>"
    data: dict[str, Any] = Field(default_factory=dict)
    at: datetime


# --- party-local ----------------------------------------------------------------------------

class DeadlinePolicy(Model):
    provider_respond_days: float = 3
    client_respond_days: float = 2
    review_max_days: float = 7


class Policy(Model):
    """Human-authored rules the party gateway enforces deterministically; the LLM cannot relax them."""
    agent_id: str
    trusted_libraries: list[str] = Field(default_factory=list)
    trusted_executors: list[str] = Field(default_factory=list)
    preferred_exchanges: list[str] = Field(default_factory=list)
    allowed_families: list[str] | None = None  # None: any
    require_human_review: Literal["never", "non_library", "always"] = "non_library"
    trusted_clients: list[str] | None = None  # provider side; None: everyone not banned
    banned_clients: list[str] = Field(default_factory=list)
    banned_assumptions: list[str] = Field(default_factory=list)
    max_verify_seconds: int = 3600
    deadlines: DeadlinePolicy = Field(default_factory=DeadlinePolicy)

    _check = field_validator("agent_id")(check_agent_id)


class SealResult(Model):
    module: str
    declaration: str
    path: str  # sealed specification JSON written by Dovetail's scripts/specification.py
    sha256: str
    local_modules: list[str] = Field(default_factory=list)


class CompileResult(Model):
    ok: bool
    module: str
    diagnostics: str
    log_path: str | None = None
    duration_s: float = 0.0


class CheckReceipt(Model):
    """Evidence a gateway requires before accepting. Bound to exact digests."""
    kind: Literal["check-request", "library-trust"]
    ok: bool
    request_satisfied: bool
    package_sha256: str
    spec_seal_sha256: str | None  # None only for library-trust receipts
    spec_source_sha256: str
    report: dict[str, Any] = Field(default_factory=dict)  # Dovetail's JSON report, verbatim
    error: str | None = None
    log_path: str | None = None
    started_at: datetime
    finished_at: datetime


class RunResult(Model):
    ok: bool
    exit_code: int | None
    stdout: str
    stderr: str
    duration_s: float = 0.0
