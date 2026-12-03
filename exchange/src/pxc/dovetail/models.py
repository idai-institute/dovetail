"""Versioned protocol lifecycle contracts; evidence is always bound to exact inputs."""
from __future__ import annotations

from typing import Annotated, Any, Literal

from pydantic import BaseModel, ConfigDict, Field, field_validator, model_serializer, model_validator

from .encoding import canonical

Digest = Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]
Name = Annotated[str, Field(pattern=r"^[a-z][a-z0-9_-]{0,63}$")]


class Contract(BaseModel):
    model_config = ConfigDict(extra="forbid", validate_assignment=True, allow_inf_nan=False, strict=True)


class Participant(Contract):
    identity: Name
    public_key: Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]
    role: Literal["voter", "researcher", "provider", "client", "operator"] = "voter"


class Limits(Contract):
    memory_mib: int = Field(default=2048, ge=64, le=2048)
    cpu_percent: int = Field(default=200, ge=1, le=200)
    timeout_seconds: int = Field(default=600, ge=1, le=7200)
    max_input_bytes: int = Field(default=1_048_576, ge=1024, le=16_777_216)
    max_output_bytes: int = Field(default=4_194_304, ge=1024, le=16_777_216)
    max_attempts: int = Field(default=5, ge=1, le=100)


class Requirement(Contract):
    id: Name
    description: str = Field(min_length=1, max_length=4000)
    declaration: str | None = None
    kind: Literal["guarantee", "boundary", "assumption"] = "guarantee"
    formal_statement: str | None = Field(default=None, max_length=16000)
    imports: list[Annotated[str, Field(pattern=r"^(?:Dovetail|Mathlib|Init|Std)(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")]] = Field(default_factory=list, max_length=32)


class LibraryLock(Contract):
    schema_version: Literal["dovetail-library-lock-v1"] = "dovetail-library-lock-v1"
    source: Name
    kind: Literal["registry", "local"]
    entry: str = Field(pattern=r"^[a-z0-9]+(?:-[a-z0-9]+)*$", max_length=80)
    version: str = Field(pattern=r"^[A-Za-z0-9][A-Za-z0-9._-]{0,79}$")
    commit: str = Field(pattern=r"^[0-9a-f]{40}$")
    bundle_digest: Digest
    source_digest: Digest
    entry_digest: Digest
    authority_digest: Digest
    lean_toolchain: str = Field(min_length=1, max_length=100)
    profile_digests: dict[str, Digest] = Field(default_factory=dict)


class ProjectSpec(Contract):
    schema_version: Literal["dovetail-project-v1"] = "dovetail-project-v1"
    project: Name
    goal: str = Field(min_length=1, max_length=12000)
    profile: Name
    profile_digest: Digest | None = None
    participants: list[Participant] = Field(min_length=1, max_length=32)
    requirements: list[Requirement] = Field(default_factory=list, max_length=100)
    parameters: dict[str, Any] = Field(default_factory=dict)
    accepted_assumptions: list[str] = Field(default_factory=list, max_length=100)
    limits: Limits = Field(default_factory=Limits)
    library_commit: Annotated[str, Field(pattern=r"^[0-9a-f]{40}$")]
    library: LibraryLock | None = None

    @model_serializer(mode="wrap")
    def serialize(self, handler):
        value = handler(self)
        if self.library is None:
            value.pop("library", None)
        return value

    @model_validator(mode="after")
    def unique_ids(self) -> ProjectSpec:
        if self.library is not None and self.library.commit != self.library_commit:
            raise ValueError("library commit must match the immutable library lock")
        for values, label in (([p.identity for p in self.participants], "participant"),
                              ([p.public_key for p in self.participants], "participant key"),
                              ([r.id for r in self.requirements], "requirement")):
            if len(values) != len(set(values)):
                raise ValueError(f"duplicate {label}")
        if len(self.accepted_assumptions) != len(set(self.accepted_assumptions)):
            raise ValueError("duplicate accepted assumption")
        canonical(self.parameters)
        return self


class SourceFile(Contract):
    path: str = Field(min_length=1, max_length=240)
    sha256: Digest

    @field_validator("path")
    @classmethod
    def confined_path(cls, value: str) -> str:
        from pathlib import PurePosixPath
        parts = PurePosixPath(value).parts
        if (value.startswith("/") or "\\" in value or "\x00" in value or not parts
                or any(part in ("..", ".git", ".lake") for part in parts)
                or str(PurePosixPath(value)) != value):
            raise ValueError("source path must be a normalized relative path without cache or repository metadata")
        return value


class Candidate(Contract):
    schema_version: Literal["dovetail-candidate-v1"] = "dovetail-candidate-v1"
    spec_digest: Digest
    profile_digest: Digest
    files: list[SourceFile] = Field(default_factory=list, max_length=256)
    implementation: dict[str, Any] = Field(default_factory=dict)
    parent: Digest | None = None

    @model_validator(mode="after")
    def unique_files(self) -> Candidate:
        paths = [f.path for f in self.files]
        if paths != sorted(set(paths)):
            raise ValueError("candidate files must have unique paths in sorted order")
        canonical(self.implementation)
        return self


class EvidenceAxis(Contract):
    status: Literal["passed", "failed", "not_run", "unsupported", "assumed"]
    summary: str
    artifact: Digest | None = None


class VerificationReceipt(Contract):
    schema_version: Literal["dovetail-verification-receipt-v1"] = "dovetail-verification-receipt-v1"
    spec_digest: Digest
    candidate_digest: Digest
    profile_digest: Digest
    verifier_digest: Digest
    axes: dict[str, EvidenceAxis]
    assumptions: list[str]
    started_at: str
    finished_at: str
    logs: list[Digest] = Field(default_factory=list)


class Release(Contract):
    schema_version: Literal["dovetail-release-v1"] = "dovetail-release-v1"
    spec_digest: Digest
    candidate_digest: Digest
    profile_digest: Digest
    receipt_digest: Digest
    runtime_digest: Digest
    architecture: str
    entrypoint: str
    files: list[SourceFile]
    builder_digest: Digest


class DeploymentPlan(Contract):
    schema_version: Literal["dovetail-deployment-plan-v1"] = "dovetail-deployment-plan-v1"
    project: Name
    spec_digest: Digest
    release_digest: Digest
    participant: Name
    target: Literal["local-node", "trusted-executor", "ethereum-testnet"]
    configuration: dict[str, Any]
    secret_refs: list[str] = Field(default_factory=list)
    previous_release: Digest | None = None

    @field_validator("configuration")
    @classmethod
    def finite_configuration(cls, value: dict[str, Any]) -> dict[str, Any]:
        canonical(value)
        return value


class SignedRecord(Contract):
    schema_version: Literal["dovetail-signed-record-v1"] = "dovetail-signed-record-v1"
    purpose: Literal["requirements", "candidate", "deployment", "ballot", "attestation", "release", "evidence", "data-request", "data-response"]
    signer: Name
    public_key: Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]
    subject_digest: Digest
    context_digest: Digest
    signature: Annotated[str, Field(pattern=r"^[0-9a-f]{128}$")]


class Profile(Contract):
    schema_version: Literal["dovetail-runtime-profile-v1"] = "dovetail-runtime-profile-v1"
    id: Name
    title: str
    description: str
    assumptions: dict[str, str]
    guarantees: dict[str, str]
    boundaries: list[str]
    parameters_schema: dict[str, Any]
    minimum_participants: int
    maximum_participants: int
    deployment_target: Literal["local-node", "trusted-executor", "ethereum-testnet", "research-only"]
    required_axes: list[str]
    implementation_version: str
