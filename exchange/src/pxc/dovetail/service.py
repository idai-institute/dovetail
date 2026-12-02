"""One typed tool surface for agents, CLI clients, MCP and HTTP callers."""
from __future__ import annotations

import hashlib
import inspect
import secrets
import sqlite3
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Literal

from pydantic import Field, ValidationError
from tuf.api import exceptions as registry_exceptions

from pxc.core.config import dovetail_source

from .encoding import digest
from .errors import DovetailError, require
from .identity import KeyStore, verify
from .models import Candidate, Contract, Digest, LibraryLock, Limits, Name, Participant, ProjectSpec, Requirement, SignedRecord, SourceFile
from .profiles import ETHEREUM_PROFILES, catalog, missing_assumptions, profile_named, validate_spec
from .store import Store


class Empty(Contract):
    pass


class IdentityArgs(Contract):
    identity: Name


class ProfileArgs(Contract):
    profile: Name


class ProjectArgs(Contract):
    project: Name


class CreateProjectArgs(Contract):
    project: Name
    goal: str = Field(min_length=1, max_length=12000)
    profile: Name
    participants: list[Participant] = Field(min_length=1, max_length=32)
    parameters: dict[str, Any] = Field(default_factory=dict)
    accepted_assumptions: list[str] = Field(default_factory=list)
    requirements: list[Requirement] = Field(default_factory=list)
    limits: Limits = Field(default_factory=Limits)
    library: "LibraryLock | None" = None


class ReviseProjectArgs(ProjectArgs):
    expected_spec_digest: Digest
    goal: str | None = None
    parameters: dict[str, Any] | None = None
    accepted_assumptions: list[str] | None = None
    requirements: list[Requirement] | None = None
    participants: list[Participant] | None = None
    profile_digest: Digest | None = None
    limits: Limits | None = None
    library: "LibraryLock | None" = None


class RefreshArgs(ProjectArgs):
    expected_candidate_digest: Digest
    expected_source_digest: Digest


class ApprovalArgs(ProjectArgs):
    spec_digest: Digest


class ImportApprovalArgs(ProjectArgs):
    approval: SignedRecord


class SourceArgs(ProjectArgs):
    candidate_digest: Digest | None = None
    path: str


class WriteSourceArgs(ProjectArgs):
    expected_candidate_digest: Digest | None = None
    path: str
    content: str = Field(max_length=1_000_000)


class ImportProjectArgs(Contract):
    spec: ProjectSpec
    approvals: list[SignedRecord] = Field(default_factory=list, max_length=32)
    candidate: Candidate | None = None
    sources: dict[str, str] = Field(default_factory=dict)


class AdoptProjectArgs(ImportProjectArgs):
    expected_spec_digest: Digest
    expected_candidate_digest: Digest | None


class EventArgs(ProjectArgs):
    after: int = Field(default=0, ge=0)
    limit: int = Field(default=50, ge=1, le=200)


class JobArgs(Contract):
    job: str = Field(pattern=r"^job_[a-f0-9]{24}$")


class SubmitJobArgs(ProjectArgs):
    kind: Literal["verify", "build", "experiment", "ethereum-proof"]
    idempotency_key: str = Field(min_length=1, max_length=120)
    options: dict[str, Any] = Field(default_factory=dict)


class ExplainArgs(Contract):
    tool: str


@dataclass(frozen=True)
class Tool:
    name: str
    arguments: type[Contract]
    handler: Callable[..., Any]
    summary: str
    read_only: bool

    def descriptor(self) -> dict[str, Any]:
        return {"name": self.name, "description": self.summary,
                "input_schema": self.arguments.model_json_schema(), "read_only": self.read_only}


DISCOVERY_TOOLS = {"tools.list", "tools.describe"}


class Service:
    def __init__(self, home: Path, actor: str | None = None, *, repository: Path | None = None,
                 local_control: bool = True, discovery_only: bool = False):
        self.home = home if discovery_only else home.expanduser().absolute()
        self.store = None if discovery_only else Store(self.home)
        self.keys = None if discovery_only else KeyStore(self.store.home)
        self.actor = actor
        self.local_control = local_control
        source = repository or dovetail_source()
        self.repository = source if discovery_only else source.resolve()
        self.tools: dict[str, Tool] = {}
        for name, arguments, handler, summary, read_only in (
            ("tools.list", Empty, self.tools_list, "Discover installed Dovetail tools and their exact JSON schemas.", True),
            ("tools.describe", ExplainArgs, self.tools_describe, "Read one tool's schema and behavior before calling it.", True),
            ("identity.create", IdentityArgs, self.identity_create, "Create a local signing identity; returns only its public key.", False),
            ("identity.show", IdentityArgs, self.identity_show, "Read a local identity's public key. Keys must be authenticated out of band.", True),
            ("profiles.list", Empty, self.profiles_list, "List supported runtime and research profiles, guarantees and assumptions.", True),
            ("profiles.show", ProfileArgs, self.profiles_show, "Inspect exact parameters, proof boundaries and runtime requirements.", True),
            ("project.create", CreateProjectArgs, self.project_create, "Create an immutable initial specification with a pinned library revision.", False),
            ("project.show", ProjectArgs, self.project_show, "Read the current specification, approvals, candidate and next actions.", True),
            ("project.revise", ReviseProjectArgs, self.project_revise, "Create a new specification revision; previous evidence cannot authorize it.", False),
            ("project.export", ProjectArgs, self.project_export, "Export public requirements, approvals and sources for independent peer checking.", True),
            ("project.import", ImportProjectArgs, self.project_import, "Import a peer proposal. Verify roster keys independently before approving it.", False),
            ("project.adopt", AdoptProjectArgs, self.project_adopt, "Explicitly replace the inspected local proposal with a peer revision; old evidence and deployments cannot authorize the new inputs.", False),
            ("requirements.approve", ApprovalArgs, self.requirements_approve, "Sign this exact specification as the current local participant.", False),
            ("requirements.import-approval", ImportApprovalArgs, self.approval_import, "Verify and retain another participant's scoped requirements approval.", False),
            ("candidate.create", ProjectArgs, self.candidate_create, "Instantiate the supported implementation for the approved specification.", False),
            ("candidate.refresh", RefreshArgs, self.candidate_refresh, "Explicitly adopt a reviewed installed implementation revision, retaining authored sources and invalidating release authority.", False),
            ("source.read", SourceArgs, self.source_read, "Read one exact candidate source through Dovetail.", True),
            ("source.write", WriteSourceArgs, self.source_write, "Create a new immutable candidate with one source changed; old evidence stays bound to the old version.", False),
            ("events.list", EventArgs, self.events_list, "Read resumable, ordered lifecycle events without private runtime inputs.", True),
            ("jobs.submit", SubmitJobArgs, self.jobs_submit, "Queue a durable verification, build or research job for this exact candidate.", False),
            ("jobs.show", JobArgs, self.jobs_show, "Read job state and structured results; running does not mean verified.", True),
            ("jobs.start", JobArgs, self.jobs_start, "Start a queued job in a bounded background worker. Poll jobs.show for evidence.", False),
            ("jobs.recover", JobArgs, self.jobs_recover, "Detect an interrupted worker and requeue it without treating partial output as evidence.", False),
            ("jobs.cancel", JobArgs, self.jobs_cancel, "Request cancellation without converting incomplete evidence into success.", False),
        ):
            self.register(name, arguments, handler, summary, read_only)
        from . import auth, data_access, demo, deployment, ethereum_proof, ethereum_tools, library_submission, library_tools, node, registry_tools, releases, toolchain, voting_tools, workflow
        auth.install(self)
        deployment.install(self)
        ethereum_tools.install(self)
        ethereum_proof.install(self)
        node.install(self)
        toolchain.install(self)
        voting_tools.install(self)
        workflow.install(self)
        library_tools.install(self)
        registry_tools.install(self)
        library_submission.install(self)
        data_access.install(self)
        releases.install(self)
        demo.install(self)

    def close(self) -> None:
        if self.store is not None:
            self.store.close()

    def register(self, name: str, arguments: type[Contract], handler: Callable[..., Any], summary: str,
                 read_only: bool = False) -> None:
        require(name not in self.tools, "tool_conflict", "Tool is already registered.", tool=name)
        self.tools[name] = Tool(name, arguments, handler, summary, read_only)

    def invoke(self, name: str, arguments: dict[str, Any] | None = None) -> dict[str, Any]:
        request_id = "req_" + secrets.token_hex(8)
        try:
            tool = self.tools.get(name)
            require(tool is not None, "tool_unknown", "Tool is not installed. Call tools.list to discover supported operations.", tool=name)
            require(self.store is not None or name in DISCOVERY_TOOLS, "state_required",
                    "Open a private Dovetail home to run this tool.", tool=name)
            parsed = tool.arguments.model_validate(arguments if arguments is not None else {})
            result = tool.handler(parsed)
            require(not inspect.isawaitable(result), "internal_error", "An asynchronous handler was registered in the synchronous service.")
            return {"schema_version": "dovetail-response-v1", "request_id": request_id, "ok": True,
                    "tool": name, "result": result}
        except ValidationError as error:
            problem = DovetailError("invalid_arguments", "Arguments do not match the tool schema.",
                                    details={"fields": [{"path": list(item["loc"]), "message": item["msg"], "type": item["type"]}
                                                        for item in error.errors(include_url=False, include_input=False)]},
                                    next_actions=[{"tool": "tools.describe", "arguments": {"tool": name}}])
        except DovetailError as error:
            problem = error
        except (registry_exceptions.RepositoryError, registry_exceptions.DownloadError) as error:
            problem = DovetailError("registry_authentication_failed", "Registry metadata or downloaded content failed authentication.",
                                    details={"cause": type(error).__name__})
        except (OSError, subprocess.SubprocessError, sqlite3.Error) as error:
            problem = DovetailError("operation_failed", "A local dependency or filesystem operation failed.",
                                    details={"exception_type": type(error).__name__})
        except (ValueError, TypeError, KeyError, AttributeError) as error:
            problem = DovetailError("invalid_dependency_response", "An internal artifact or dependency returned an invalid value.",
                                    details={"exception_type": type(error).__name__})
        return {"schema_version": "dovetail-response-v1", "request_id": request_id, "ok": False,
                "tool": name, "error": problem.payload()}

    def _actor(self) -> str:
        require(self.actor is not None, "identity_required", "Choose the local identity that is making this request.",
                option="--identity")
        self.keys.public(self.actor)
        return self.actor

    def _project(self, project: str) -> tuple[dict[str, Any], ProjectSpec]:
        actor = self._actor()
        row = self.store.project(project)
        spec = ProjectSpec.model_validate(self.store.get(row["spec_digest"]))
        require(actor in {p.identity for p in spec.participants}, "forbidden", "The current identity is not a participant.")
        require(self.keys.public(actor)["public_key"] == self._roster(spec)[actor], "identity_key_mismatch",
                "Local signing key differs from the key in the agreed roster.")
        return row, spec

    def repository_for(self, spec: ProjectSpec) -> Path:
        if spec.library is None:
            return self.repository
        from .library_registry import Registry
        require(spec.library.profile_digests.get(spec.profile) == digest(profile_named(spec.profile)),
                "library_profile_incompatible", "The pinned library does not support this installed runtime profile; install a compatible Dovetail version.")
        return Registry(self).resolve(spec.library)

    @staticmethod
    def _roster(spec: ProjectSpec) -> dict[str, str]:
        return {p.identity: p.public_key for p in spec.participants}

    def _approvals(self, spec: ProjectSpec) -> list[dict[str, Any]]:
        identity = digest(spec)
        records = self.store.records("requirements", identity)
        for record in records:
            verify(SignedRecord.model_validate(record), purpose="requirements", subject=identity,
                   context=identity, trusted_keys=self._roster(spec))
        return records

    def _require_approved(self, spec: ProjectSpec) -> None:
        validate_spec(spec)
        unaccepted = missing_assumptions(spec)
        require(not unaccepted, "assumptions_unaccepted", "Review and explicitly accept the profile assumptions before proceeding.",
                assumptions=unaccepted)
        approvals = {record["signer"] for record in self._approvals(spec)}
        missing = sorted(set(self._roster(spec)) - approvals)
        if missing:
            raise DovetailError("requirements_unapproved", "Every participant must approve this exact specification.",
                                details={"missing": missing, "spec_digest": digest(spec)},
                                next_actions=[{"tool": "requirements.approve", "arguments": {
                                    "project": spec.project, "spec_digest": digest(spec)}}])

    def tools_list(self, _args: Empty) -> dict[str, Any]:
        return {"tools": [self.tools[name].descriptor() for name in sorted(self.tools)],
                "principles": ["Only completed evidence establishes a check result.",
                               "Approval and signatures bind exact revisions and explicit assumptions.",
                               "Use source and job tools; no external shell workflow is required."]}

    def tools_describe(self, args: ExplainArgs) -> dict[str, Any]:
        require(args.tool in self.tools, "tool_unknown", "Tool is not installed.")
        return self.tools[args.tool].descriptor()

    def identity_create(self, args: IdentityArgs) -> dict[str, str]:
        require(self.actor is None or self.actor == args.identity, "forbidden", "An agent cannot create another identity in its bound session.")
        return self.keys.create(args.identity)

    def identity_show(self, args: IdentityArgs) -> dict[str, str]:
        return self.keys.public(args.identity)

    def profiles_list(self, _args: Empty) -> dict[str, Any]:
        return {"profiles": [{"digest": digest(profile), **profile.model_dump(mode="json")} for profile in catalog().values()]}

    def profiles_show(self, args: ProfileArgs) -> dict[str, Any]:
        profile = profile_named(args.profile)
        return {"digest": digest(profile), **profile.model_dump(mode="json")}

    def project_create(self, args: CreateProjectArgs) -> dict[str, Any]:
        actor = self._actor()
        if args.library is None and not (self.repository / "lakefile.lean").is_file():
            from .library_registry import Registry
            from .library_tools import RUNTIME_ENTRIES
            profile = "ethereum-ballot-v1" if args.profile in {"ethereum-ballot-v2", "ethereum-ballot-cached-v1"} else args.profile
            entry = next((name for name, value in RUNTIME_ENTRIES.items() if value == profile), None)
            require(entry is not None, "library_selection_required", "Choose a library source with library.install and include its lock in this project's specification.")
            installed = Registry(self).install("dovetail/" + entry)
            args = args.model_copy(update={"library": LibraryLock.model_validate(installed["lock"])})
        commit = args.library.commit if args.library else subprocess.run(["git", "rev-parse", "HEAD"], cwd=self.repository,
                                    capture_output=True, text=True, check=True).stdout.strip()
        data = args.model_dump()
        if args.profile == "ethereum-ballot-v2" and "timeout_seconds" not in args.limits.model_fields_set:
            data["limits"]["timeout_seconds"] = 1800
        if not data["requirements"]:
            data["requirements"] = [{"id": identity, "description": description}
                                    for identity, description in profile_named(args.profile).guarantees.items()]
        spec = validate_spec(ProjectSpec(**data, library_commit=commit))
        self.repository_for(spec)
        require(self._roster(spec).get(actor) == self.keys.public(actor)["public_key"],
                "identity_key_mismatch", "The creator must be included with its own authenticated public key.")
        identity = self.store.put(spec)
        now = time.time()
        with self.store.transaction():
            existing = self.store.db.execute("SELECT id FROM projects WHERE id=?", (spec.project,)).fetchone()
            require(existing is None, "project_exists", "Project already exists; use project.revise for a new revision.")
            self.store.db.execute("INSERT INTO projects(id,owner,spec_digest,created_at,updated_at) VALUES(?,?,?,?,?)",
                                  (spec.project, actor, identity, now, now))
            self.store.db.execute("INSERT INTO revisions VALUES(?,?,?,?)", (spec.project, 1, identity, now))
            self.store.event(spec.project, "project.created", identity, {"owner": actor})
        return self.project_show(ProjectArgs(project=spec.project))

    def project_show(self, args: ProjectArgs) -> dict[str, Any]:
        from .workflow import next_step

        row, spec = self._project(args.project)
        approvals = self._approvals(spec)
        missing = sorted(set(self._roster(spec)) - {record["signer"] for record in approvals})
        phase, actions = next_step(self, row, spec, approvals)
        return {**row, "specification": spec.model_dump(mode="json"), "approvals": approvals,
                "missing_approvals": missing, "unaccepted_assumptions": missing_assumptions(spec),
                "phase": phase, "next_actions": actions}

    def project_revise(self, args: ReviseProjectArgs) -> dict[str, Any]:
        row, old = self._project(args.project)
        require(row["owner"] == self._actor(), "forbidden", "Only the project owner can propose a requirements revision.")
        require(row["spec_digest"] == args.expected_spec_digest, "revision_conflict", "Specification changed; inspect it before revising.")
        changes = args.model_dump(exclude={"project", "expected_spec_digest"}, exclude_none=True)
        data = {**old.model_dump(mode="json"), **changes}
        if args.library is not None:
            data["library_commit"] = args.library.commit
        spec = validate_spec(ProjectSpec.model_validate(data))
        if args.library is not None:
            self.repository_for(spec)
        require(self._roster(spec).get(self._actor()) == self.keys.public(self._actor())["public_key"],
                "identity_key_mismatch", "A revision must retain its owner's authenticated identity.")
        identity = self.store.put(spec)
        if identity == row["spec_digest"]:
            return self.project_show(ProjectArgs(project=args.project))
        with self.store.transaction():
            changed = self.store.db.execute("UPDATE projects SET spec_digest=?,candidate_digest=NULL,release_digest=NULL,"
                                            "revision=revision+1,updated_at=? WHERE id=? AND spec_digest=?",
                                            (identity, time.time(), args.project, args.expected_spec_digest))
            require(changed.rowcount == 1, "revision_conflict", "Another revision was committed concurrently.")
            self.store.db.execute("INSERT INTO revisions VALUES(?,?,?,?)", (args.project, row["revision"] + 1, identity, time.time()))
            self.store.event(args.project, "requirements.revised", identity, {"previous": row["spec_digest"]})
        return self.project_show(ProjectArgs(project=args.project))

    def requirements_approve(self, args: ApprovalArgs) -> dict[str, Any]:
        row, spec = self._project(args.project)
        validate_spec(spec)
        require(row["spec_digest"] == args.spec_digest, "revision_conflict", "Approval must name the current specification digest.")
        missing = missing_assumptions(spec)
        require(not missing, "assumptions_unaccepted", "Review and explicitly accept the profile assumptions before approving.",
                assumptions=missing)
        if spec.profile in ETHEREUM_PROFILES:
            from .wallet import public
            require(public(self.store.home, self._actor())["address"] == spec.parameters["accounts"][self._actor()],
                    "wallet_roster_mismatch", "The approved Ethereum roster must contain this identity's own locally controlled account.")
        approval = self.keys.sign(self._actor(), "requirements", args.spec_digest, args.spec_digest)
        self.store.remember("requirements", args.spec_digest, self._actor(), approval)
        self.store.event(args.project, "requirements.approved", args.spec_digest, {"signer": self._actor()})
        return {"approval": approval.model_dump(mode="json"), "next_actions": [
            {"tool": "project.export", "arguments": {"project": args.project}}]}

    def approval_import(self, args: ImportApprovalArgs) -> dict[str, Any]:
        row, spec = self._project(args.project)
        verify(args.approval, purpose="requirements", subject=row["spec_digest"], context=row["spec_digest"],
               trusted_keys=self._roster(spec))
        self.store.remember("requirements", row["spec_digest"], args.approval.signer, args.approval)
        return self.project_show(ProjectArgs(project=args.project))

    def candidate_create(self, args: ProjectArgs) -> dict[str, Any]:
        from .verification import fingerprint

        row, spec = self._project(args.project)
        self._require_approved(spec)
        candidate = Candidate(spec_digest=row["spec_digest"], profile_digest=digest(profile_named(spec.profile)),
                              implementation={"kind": "profile-reference", "profile": spec.profile,
                                              "parameters": spec.parameters, "source_digest": fingerprint(self.repository_for(spec))})
        identity = self.store.put(candidate)
        changed = self.store.db.execute("UPDATE projects SET candidate_digest=?,release_digest=NULL,updated_at=? "
                                        "WHERE id=? AND spec_digest=? AND (candidate_digest IS NULL OR candidate_digest=?)",
                                        (identity, time.time(), args.project, row["spec_digest"], identity))
        require(changed.rowcount == 1, "candidate_conflict", "A different candidate already exists; use source.write to revise it.")
        self.store.event(args.project, "candidate.created", identity, {"spec_digest": row["spec_digest"]})
        return {"candidate_digest": identity, "candidate": candidate.model_dump(mode="json")}

    def candidate_refresh(self, args: RefreshArgs) -> dict[str, Any]:
        from .verification import fingerprint

        row, spec = self._project(args.project)
        self._require_approved(spec)
        require(row["candidate_digest"] == args.expected_candidate_digest, "candidate_conflict", "Inspect the current candidate before refreshing it.")
        source_digest = fingerprint(self.repository_for(spec))
        require(source_digest == args.expected_source_digest, "implementation_changed", "The reviewed implementation changed again.", source_digest=source_digest)
        previous = Candidate.model_validate(self.store.get(args.expected_candidate_digest))
        if previous.implementation.get("source_digest") == source_digest:
            return {"candidate_digest": args.expected_candidate_digest, "candidate": previous.model_dump(mode="json")}
        candidate = previous.model_copy(update={"parent": args.expected_candidate_digest,
            "implementation": {**previous.implementation, "source_digest": source_digest}})
        identity = self.store.put(candidate)
        with self.store.transaction():
            changed = self.store.db.execute("UPDATE projects SET candidate_digest=?,release_digest=NULL,updated_at=? WHERE id=? AND candidate_digest=?",
                                            (identity, time.time(), args.project, args.expected_candidate_digest))
            require(changed.rowcount == 1, "candidate_conflict", "Candidate changed concurrently.")
            self.store.event(args.project, "candidate.refreshed", identity, {"previous": args.expected_candidate_digest, "source_digest": source_digest})
        return {"candidate_digest": identity, "candidate": candidate.model_dump(mode="json")}

    def source_read(self, args: SourceArgs) -> dict[str, Any]:
        row, _spec = self._project(args.project)
        identity = args.candidate_digest or row["candidate_digest"]
        require(bool(identity), "candidate_missing", "Create a candidate first.")
        candidate = Candidate.model_validate(self.store.get(identity))
        require(candidate.spec_digest == row["spec_digest"], "revision_conflict", "Candidate belongs to another specification.")
        source = next((entry for entry in candidate.files if entry.path == args.path), None)
        require(source is not None, "source_missing", "Candidate does not contain this path.", path=args.path)
        return {"path": source.path, "sha256": source.sha256, "content": self.store.get_bytes(source.sha256).decode("utf-8")}

    def source_write(self, args: WriteSourceArgs) -> dict[str, Any]:
        row, spec = self._project(args.project)
        self._require_approved(spec)
        require(row["candidate_digest"] == args.expected_candidate_digest, "candidate_conflict", "Candidate changed; inspect the new version before writing.")
        require(row["candidate_digest"] is not None, "candidate_missing", "Create a candidate before adding source files.")
        source = SourceFile(path=args.path, sha256=hashlib.sha256(args.content.encode("utf-8")).hexdigest())
        require(source.path.endswith((".lean", ".sol", ".json")), "source_type_unsupported",
                "Candidate sources must be Lean, Solidity or structured experiment JSON.")
        candidate = Candidate.model_validate(self.store.get(row["candidate_digest"]))
        files = {entry.path: entry for entry in candidate.files}
        files[source.path] = source
        require(len(files) <= 256, "source_limit", "Candidate file count exceeds its limit.")
        total = len(args.content.encode("utf-8")) + sum((self.store.blobs / entry.sha256).stat().st_size
                                                       for path, entry in files.items() if path != source.path)
        require(total <= spec.limits.max_input_bytes, "input_limit", "Candidate sources exceed the approved aggregate input budget.")
        self.store.put_bytes(args.content.encode("utf-8"))
        candidate = Candidate.model_validate({**candidate.model_dump(mode="json"),
            "files": [entry.model_dump(mode="json") for entry in sorted(files.values(), key=lambda entry: entry.path)],
            "parent": row["candidate_digest"], "implementation": {**candidate.implementation, "kind": "authored"}})
        identity = self.store.put(candidate)
        changed = self.store.db.execute("UPDATE projects SET candidate_digest=?,release_digest=NULL,updated_at=? "
                                        "WHERE id=? AND candidate_digest=? AND spec_digest=?",
                                        (identity, time.time(), args.project, args.expected_candidate_digest, row["spec_digest"]))
        require(changed.rowcount == 1, "candidate_conflict", "Candidate changed concurrently; your version remains an immutable artifact.")
        self.store.event(args.project, "candidate.revised", identity, {"previous": row["candidate_digest"], "path": source.path})
        return {"candidate_digest": identity, "candidate": candidate.model_dump(mode="json")}

    def project_export(self, args: ProjectArgs) -> dict[str, Any]:
        row, spec = self._project(args.project)
        candidate = Candidate.model_validate(self.store.get(row["candidate_digest"])) if row["candidate_digest"] else None
        return {"spec": spec.model_dump(mode="json"), "approvals": self._approvals(spec),
                "candidate": candidate.model_dump(mode="json") if candidate else None,
                "sources": {entry.path: self.store.get_bytes(entry.sha256).decode("utf-8") for entry in candidate.files}
                if candidate else {}}

    def project_import(self, args: ImportProjectArgs) -> dict[str, Any]:
        return self._import_project(args)

    def project_adopt(self, args: AdoptProjectArgs) -> dict[str, Any]:
        return self._import_project(args, (args.expected_spec_digest, args.expected_candidate_digest))

    def _import_project(self, args: ImportProjectArgs, expected: tuple[str, str | None] | None = None) -> dict[str, Any]:
        actor = self._actor()
        spec = validate_spec(args.spec)
        require(self._roster(spec).get(actor) == self.keys.public(actor)["public_key"], "identity_key_mismatch",
                "The proposed roster does not contain this node's authenticated identity.")
        identity = digest(spec)
        require(sum(len(content.encode("utf-8")) for content in args.sources.values()) <= spec.limits.max_input_bytes,
                "input_limit", "Candidate sources exceed the approved aggregate input budget.")
        for approval in args.approvals:
            verify(approval, purpose="requirements", subject=identity, context=identity, trusted_keys=self._roster(spec))
        if args.candidate:
            require(args.candidate.spec_digest == identity, "candidate_mismatch", "Candidate does not match the specification.")
            require(args.candidate.profile_digest == digest(profile_named(spec.profile)), "profile_mismatch", "Peer uses a different runtime profile.")
            require(set(args.sources) == {entry.path for entry in args.candidate.files}, "source_inventory_mismatch",
                    "Exported sources do not exactly match the candidate file inventory.")
            for entry in args.candidate.files:
                require(hashlib.sha256(args.sources[entry.path].encode("utf-8")).hexdigest() == entry.sha256,
                        "source_digest_mismatch", "A peer source was changed in transit.", path=entry.path)
        else:
            require(not args.sources, "source_inventory_mismatch", "Sources require a candidate manifest.")
        with self.store.transaction():
            existing = self.store.db.execute("SELECT * FROM projects WHERE id=?", (spec.project,)).fetchone()
            if expected is not None:
                require(existing is not None and (existing["spec_digest"], existing["candidate_digest"]) == expected,
                        "revision_conflict", "Local requirements or candidate changed before adoption; inspect the current proposal.")
                require(existing["owner"] == actor, "forbidden", "Only the local project owner can adopt a replacement proposal.")
                changed_spec = existing["spec_digest"] != identity
                candidate_identity = digest(args.candidate) if args.candidate else None
                if changed_spec or existing["candidate_digest"] != candidate_identity:
                    self.store.db.execute("UPDATE projects SET spec_digest=?,candidate_digest=NULL,release_digest=NULL,revision=revision+?,updated_at=? WHERE id=?",
                                          (identity, int(changed_spec), time.time(), spec.project))
                    if changed_spec:
                        self.store.db.execute("INSERT INTO revisions VALUES(?,?,?,?)", (spec.project, existing["revision"] + 1, identity, time.time()))
                    self.store.event(spec.project, "project.adopted", identity, {"previous_spec_digest": existing["spec_digest"],
                                     "previous_candidate_digest": existing["candidate_digest"]})
                    existing = self.store.project(spec.project)
            require(existing is None or existing["spec_digest"] == identity, "revision_conflict",
                    "Import cannot replace existing local requirements; explicitly review a revision first.")
            self.store.put(spec)
            if not existing:
                now = time.time()
                self.store.db.execute("INSERT INTO projects(id,owner,spec_digest,created_at,updated_at) VALUES(?,?,?,?,?)",
                                      (spec.project, actor, identity, now, now))
                self.store.db.execute("INSERT INTO revisions VALUES(?,?,?,?)", (spec.project, 1, identity, now))
            for approval in args.approvals:
                self.store.remember("requirements", identity, approval.signer, approval)
            if args.candidate:
                current = existing["candidate_digest"] if existing else None
                candidate_digest = digest(args.candidate)
                require(current is None or current == candidate_digest, "candidate_conflict", "Import cannot silently replace the local candidate.")
                for content in args.sources.values():
                    self.store.put_bytes(content.encode("utf-8"))
                self.store.put(args.candidate)
                self.store.db.execute("UPDATE projects SET candidate_digest=?,updated_at=? WHERE id=?",
                                      (candidate_digest, time.time(), spec.project))
                self.store.event(spec.project, "candidate.imported", candidate_digest, {})
            self.store.event(spec.project, "project.imported", identity, {"recipient": actor})
        return self.project_show(ProjectArgs(project=spec.project))

    def events_list(self, args: EventArgs) -> dict[str, Any]:
        self._project(args.project)
        events = [dict(row) for row in self.store.db.execute(
            "SELECT * FROM events WHERE project=? AND sequence>? ORDER BY sequence LIMIT ?",
            (args.project, args.after, args.limit))]
        return {"events": [{**row, "details": self.store.get(row["details_digest"])} for row in events],
                "cursor": events[-1]["sequence"] if events else args.after}

    def jobs_submit(self, args: SubmitJobArgs) -> dict[str, Any]:
        row, spec = self._project(args.project)
        self._require_approved(spec)
        require(bool(row["candidate_digest"]), "candidate_missing", "Create a candidate before submitting a job.")
        if args.kind == "ethereum-proof":
            require(spec.profile in ETHEREUM_PROFILES, "profile_mismatch", "Bytecode checks require the Ethereum ballot profile.")
        require(not args.options, "job_options_unsupported", "Set resource limits in the approved specification; this worker accepts no untyped job overrides.")
        pending = self.store.db.execute("SELECT COUNT(*) FROM jobs WHERE project=? AND state IN ('queued','running')",
                                       (args.project,)).fetchone()[0]
        previous = self.store.db.execute("SELECT id FROM jobs WHERE idempotency_key=?", (self._actor() + ":" + args.idempotency_key,)).fetchone()
        require(previous is not None or pending < spec.limits.max_attempts, "queue_limit", "This project has reached its pending-job budget.")
        job, created = self.store.start_job(args.kind, args.project, row["candidate_digest"], args.model_dump(mode="json"),
                                            self._actor() + ":" + args.idempotency_key)
        return {"job": job, "created": created,
                "next_actions": [{"tool": "jobs.start", "arguments": {"job": job["id"]}}]}

    def jobs_start(self, args: JobArgs) -> dict[str, Any]:
        from .job_control import launch

        job = self.store.job(args.job)
        row, spec = self._project(job["project"])
        self._require_approved(spec)
        require(row["owner"] == self._actor(), "forbidden", "Only the local project owner can start its jobs.")
        require(job["subject"] == row["candidate_digest"], "candidate_conflict", "The queued job is for a different candidate revision.")
        require(job["state"] in {"queued", "running"}, "job_not_startable", "Only queued jobs can start; inspect or recover an interrupted job.")
        if job["state"] == "queued":
            launch(self, job, spec)
        return {**self.jobs_show(args), "next_actions": [{"tool": "jobs.show", "arguments": {"job": args.job}}]}

    def jobs_recover(self, args: JobArgs) -> dict[str, Any]:
        import fcntl
        from .worker import job_lock

        job = self.store.job(args.job)
        row, _spec = self._project(job["project"])
        require(row["owner"] == self._actor(), "forbidden", "Only the local project owner can recover a job.")
        with job_lock(self.store, args.job) as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                raise DovetailError("worker_active", "This job still has an active worker.") from None
            if job["state"] == "running":
                self.store.transition_job(args.job, "running", "interrupted")
            if self.store.job(args.job)["state"] == "interrupted":
                self.store.transition_job(args.job, "interrupted", "queued")
        return self.jobs_show(args)

    def jobs_show(self, args: JobArgs) -> dict[str, Any]:
        from .progress import read as progress
        from .job_control import status

        job = self.store.job(args.job)
        self._project(job["project"])
        return {**job, **status(self.store, job), "progress": progress(self.store.home / "jobs" / args.job),
                "result": self.store.get(job["result_digest"]) if job["result_digest"] else None,
                "error": self.store.get(job["error_digest"]) if job["error_digest"] else None}

    def jobs_cancel(self, args: JobArgs) -> dict[str, Any]:
        job = self.store.job(args.job)
        row, _spec = self._project(job["project"])
        require(row["owner"] == self._actor(), "forbidden", "Only the local project owner can cancel its jobs.")
        if job["state"] == "queued":
            self.store.transition_job(args.job, "queued", "cancelled")
        elif job["state"] == "running":
            self.store.db.execute("UPDATE jobs SET cancel_requested=1,updated_at=? WHERE id=?", (time.time(), args.job))
        return self.jobs_show(args)
