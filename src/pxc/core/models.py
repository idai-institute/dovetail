"""Wire and storage types shared by every area. Changing a field here changes the protocol."""
from __future__ import annotations

import re
from datetime import datetime
from enum import StrEnum
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, Field, SerializerFunctionWrapHandler, field_validator, model_serializer

AGENT_ID = re.compile(r"^[a-z][a-z0-9_]{0,31}$")
NEG_ID = re.compile(r"^ng_[0-9a-f]{12}$")


class Model(BaseModel):
    model_config = ConfigDict(extra="forbid")


class State(StrEnum):
    """Negotiation states. `accepted` is the standing agreement: the client may start runs until
    either party closes it, it expires or its run quota is used up. Runs have their own status."""
    POSED = "posed"
    PROPOSED = "proposed"
    REVIEWING = "reviewing"
    COUNTERED = "countered"
    ACCEPTED = "accepted"
    CLOSED = "closed"
    DECLINED = "declined"
    EXPIRED = "expired"
    WITHDRAWN = "withdrawn"


TERMINAL = frozenset({State.CLOSED, State.DECLINED, State.EXPIRED, State.WITHDRAWN})


class EventKind(StrEnum):
    POSED = "posed"
    PROPOSED = "proposed"
    DECLINED = "declined"
    COUNTERED = "countered"
    REVIEWING = "reviewing"
    REVIEW_REQUESTED = "review_requested"
    REVIEW_DECIDED = "review_decided"
    ACCEPTED = "accepted"
    CLOSED = "closed"
    EXPIRED = "expired"
    WITHDRAWN = "withdrawn"
    MESSAGE = "message"
    RUN_OPENED = "run_opened"  # the client started a run; the provider serves its inputs
    RUN_STARTED = "run_started"
    RUN_COMPLETED = "run_completed"
    RUN_FAILED = "run_failed"


class DeclineCode(StrEnum):
    CANNOT_PROVIDE = "cannot_provide"
    UNTRUSTED_CLIENT = "untrusted_client"
    OUT_OF_SCOPE = "out_of_scope"
    UNSATISFIED = "unsatisfied"  # client: the proposal does not meet its requirements
    EXCEEDS_CEILING = "exceeds_ceiling"  # provider: the request exceeds its owner's release ceiling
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


class FieldDecl(Model):
    """One column of the provider's declared data interface (a CaMeL capability per field; Lean
    `Capability.Field`). `format`: "text", "digits" (a non-empty ASCII digit string) or a list of
    allowed values. `readers`: roles ("provider", "client", "both", "anyone") or agent ids that may
    read the raw values; by default only the provider."""
    name: str = Field(min_length=1)
    format: Literal["text", "digits"] | list[str] = "text"
    readers: Literal["anyone"] | list[str] = Field(default_factory=lambda: ["provider"])
    description: str = ""


LEAN_MODULE = re.compile(r"^Dovetail(?:\.[A-Za-z_][A-Za-z_0-9]*)+$")


class ReleaseCeiling(Model):
    """The most a provider's owner ever lets its data reveal: a Lean function `g : Dataset → C`
    (`Dovetail.Exchange.DataAccess.RespectsCeiling`). Human-authored, like the rest of `Policy`. The
    provider's gateway refuses `propose` unless Lean checked that the package's served code reveals
    at most `g` (a `release-ceiling` receipt bound to the package digest and `digest(ceiling)`).

    `declaration` is a closed Lean term of type `Dataset → C`: a declaration name, possibly applied
    to literal arguments (`Dovetail.Exchange.DataAccess.Policies.GroupMean.groupMeans 5 "dept"
    "salary"`). `module` is the Lean module that defines it, and `source_sha256` the sha256 of that
    module's source file (`module_path(module)` in the checking tree): the check refuses to run
    against any other text."""
    module: str
    declaration: str = Field(min_length=1, max_length=1000)
    english: str = Field(min_length=1)
    source_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")

    @field_validator("module")
    @classmethod
    def _module(cls, value: str) -> str:
        if not LEAN_MODULE.fullmatch(value):
            raise ValueError(f"module must be a Lean module under Dovetail, got {value!r}")
        return value

    @field_validator("declaration")
    @classmethod
    def _declaration(cls, value: str) -> str:
        if "\n" in value or "--" in value or "/-" in value or "sorry" in value or ":=" in value:
            raise ValueError("declaration must be one Lean term on one line, without comments or sorry")
        return value.strip()


def _drop_absent(data: dict[str, Any], *keys: str) -> dict[str, Any]:
    for key in keys:
        if data.get(key) is None:
            data.pop(key, None)
    return data


class AgentCard(Model):
    """What a provider advertises. Clients pick an exchange and executor both sides list."""
    agent_id: str
    display_name: str = ""
    description: str = ""
    families: list[str] = Field(default_factory=list)  # library families or free-form capability tags
    exchanges: list[ExchangeRef] = Field(default_factory=list)
    executors: list[ExecutorRef] = Field(default_factory=list)
    libraries: list[str] = Field(default_factory=list)
    # The owner's declared data interface (public: field names, formats, who may read raw values).
    data_schema: list[FieldDecl] | None = None
    # The owner's release ceiling (public, so a client can state its spec within it). Left out of the
    # serialization when absent.
    release_ceiling: ReleaseCeiling | None = None
    # Client side: the owner's acceptance condition (J2 adequacy and J3 cases), enforced at `accept`.
    acceptance: AcceptanceCondition | None = None

    _check = field_validator("agent_id")(check_agent_id)

    @model_serializer(mode="wrap")
    def _drop_absent_ceiling(self, handler: SerializerFunctionWrapHandler) -> dict[str, Any]:
        return _drop_absent(handler(self), "release_ceiling", "acceptance")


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


class DataInterface(Model):
    """The fields the agreed code may read (Lean `Schema`). The executor normalizes the provider's
    rows to it before every run: undeclared fields and malformed values never reach the code."""
    data_schema: list[FieldDecl]


class PackageIO(Model):
    """Execution contract. The entrypoint reads one JSON object {slot: payload} on stdin and prints
    one JSON object {slot: value}. Roles: "client", "provider" or "both". `interface` (optional, left
    out of the serialization when absent so older package digests are unchanged) is the declared data
    interface of the provider's input."""
    inputs: dict[str, Literal["client", "provider"]] = Field(default_factory=dict)
    outputs: dict[str, Literal["client", "provider", "both"]] = Field(default_factory=dict)
    interface: DataInterface | None = None

    @model_serializer(mode="wrap")
    def _drop_absent_interface(self, handler: SerializerFunctionWrapHandler) -> dict[str, Any]:
        data = handler(self)
        if data.get("interface") is None:
            data.pop("interface", None)
        return data


class Package(Model):
    """The agreement: everybody runs exactly these files."""
    files: dict[str, str]  # paths relative to the Dovetail tree -> Lean text
    manifest: dict[str, Any]  # Dovetail verification manifest (schema, module, bundle, certificate, ...)
    entrypoint: str | None = None  # Lean file run with `lake env lean --run` by the executor
    io: PackageIO | None = None
    library: LibraryRef | None = None  # set when this is a library reference package
    notes: str = ""


class Terms(Model):
    """How long, and how often, the client may run the agreed package. Proposed by the provider with
    the package and fixed by acceptance."""
    valid_days: float = Field(default=30, gt=0)
    max_runs: int | None = Field(default=None, ge=1)  # None: unlimited while valid


class Proposal(Model):
    round: int
    package_sha256: str
    executor: ExecutorRef | None = None
    terms: Terms = Field(default_factory=Terms)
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
    expires_at: datetime
    max_runs: int | None = None


RunStatus = Literal["opened", "executing", "completed", "failed"]


class RunRecord(Model):
    """One execution of the agreed package, as the executor reported it to the exchange."""
    run: int  # 1, 2, ... per agreement
    status: RunStatus
    requested_by: str
    summary: str = ""
    output_sha256: str | None = None
    opened_at: datetime
    updated_at: datetime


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
    runs: list[RunRecord] = Field(default_factory=list)
    decline: dict[str, str] | None = None  # {"by", "code", "reason"}
    closed: dict[str, str] | None = None  # {"by", "reason"} once the agreement is closed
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


class OwnerCase(Model):
    """One case of the client owner's acceptance condition: the executor input and the exact output."""
    case_id: str
    stdin: dict[str, Any]
    expected: dict[str, Any]


class AcceptanceCondition(Model):
    """Client side: what the owner requires of any agreement, beyond the spec the agent sealed
    (docs/design/negotiation-loop.md). The gateway refuses `accept` unless
    J2: the sealed spec provably implies `properties` (Lean, `<family namespace>.Adequate`), and
    J3: the package's canonical entrypoint gives exactly `expected` on every case and on every case of
    the negotiation's regression set."""
    english: str = ""
    family: Literal["auction"] = "auction"
    properties: list[str] = Field(default_factory=list)
    cases: list[OwnerCase] = Field(default_factory=list)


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
    # Provider side: the terms it offers with every package, and whether its gateway serves runs of
    # an active agreement automatically ("auto") or only when its agent calls serve_run ("manual").
    terms: Terms = Field(default_factory=Terms)
    serve_runs: Literal["auto", "manual"] = "auto"
    # Free-text instructions from the owner (e.g. what data may be released). Shown to the agent in
    # its AGENTS.md; unlike the fields above, the gateway does not enforce them.
    instructions: str | None = None
    # Provider side: the declared data interface of its private dataset (CaMeL capabilities per
    # field). Published on its card; packages built by its gateway carry the fields they read, and the
    # executor normalizes the data to them before every run.
    data_schema: list[FieldDecl] | None = None
    # Provider side: the most its data may ever reveal (see `ReleaseCeiling`). Published on its card;
    # its gateway refuses `propose` without a passing release-ceiling check of the exact package.
    release_ceiling: ReleaseCeiling | None = None
    # Client side: the owner's acceptance condition (J2 adequacy and J3 cases), enforced at `accept`.
    acceptance: AcceptanceCondition | None = None

    _check = field_validator("agent_id")(check_agent_id)

    @model_serializer(mode="wrap")
    def _drop_absent_ceiling(self, handler: SerializerFunctionWrapHandler) -> dict[str, Any]:
        return _drop_absent(handler(self), "release_ceiling", "acceptance")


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
    """Evidence a gateway requires before accepting or proposing. Bound to exact digests. For a
    `release-ceiling` receipt, `spec_source_sha256` is the ceiling's digest (`digest(ReleaseCeiling)`)
    and `spec_seal_sha256` is None."""
    kind: Literal["check-request", "library-trust", "release-ceiling"]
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
