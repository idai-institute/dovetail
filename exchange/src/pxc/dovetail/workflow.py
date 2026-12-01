"""Lifecycle guidance, evidence inspection and bounded research comparisons."""
from __future__ import annotations

import os
import platform
import shutil
import hashlib
from pathlib import Path

from pydantic import Field

from .encoding import decode, digest
from .errors import DovetailError, require
from .models import Candidate, Contract, Digest, Name
from .profiles import missing_assumptions, profile_named
from .verification import fingerprint, source_inventory


class Empty(Contract):
    pass


class ProjectArgs(Contract):
    project: Name


class ImplementationArgs(Contract):
    project: Name | None = None


class PageArgs(ProjectArgs):
    after: int = Field(default=0, ge=0)
    limit: int = Field(default=50, ge=1, le=100)


class RunArgs(ProjectArgs):
    idempotency_key: str = Field(min_length=1, max_length=120)


class RetryArgs(Contract):
    job: str = Field(pattern=r"^job_[a-f0-9]{24}$")
    idempotency_key: str = Field(min_length=1, max_length=120)


class ArtifactArgs(ProjectArgs):
    digest: Digest
    offset: int = Field(default=0, ge=0)
    limit: int = Field(default=65536, ge=1, le=262144)


class CompareArgs(ProjectArgs):
    jobs: list[str] = Field(min_length=2, max_length=20)


class LogArgs(Contract):
    job: str = Field(pattern=r"^job_[a-f0-9]{24}$")
    offset: int = Field(default=0, ge=0)
    limit: int = Field(default=65536, ge=1, le=262144)


def next_step(service, row, spec, approvals):
    project = {"project": spec.project}
    assumptions = missing_assumptions(spec)
    if assumptions:
        return "assumptions-pending", [{"tool": "profiles.show", "arguments": {"profile": spec.profile}}]
    missing = set(service._roster(spec)) - {record["signer"] for record in approvals}
    if missing:
        action = {"tool": "requirements.approve", "arguments": {**project, "spec_digest": row["spec_digest"]}}
        if service._actor() not in missing:
            action = {"tool": "project.export", "arguments": project}
        return "approval-pending", [action]
    try:
        current = fingerprint(service.repository_for(spec))
    except DovetailError as error:
        if spec.library is None:
            raise
        return "library-blocked", [{"tool": "library.install", "arguments": {
            "entry": f"{spec.library.source}/{spec.library.entry}", "version": spec.library.version}, "reason": error.code}]
    if spec.library is not None and not (service.repository_for(spec) / ".lake/build/bin/dovetail-audit").is_file():
        return "library-unprepared", [{"tool": "library.install", "arguments": {
            "entry": f"{spec.library.source}/{spec.library.entry}", "version": spec.library.version, "prepare": True}}]
    if row["candidate_digest"] is None:
        return "candidate-pending", [{"tool": "candidate.create", "arguments": project}]
    candidate = Candidate.model_validate(service.store.get(row["candidate_digest"]))
    if candidate.implementation.get("source_digest") != current:
        return "implementation-changed", [{"tool": "implementation.show", "arguments": project},
            {"tool": "candidate.refresh", "arguments": {**project, "expected_candidate_digest": row["candidate_digest"],
                "expected_source_digest": current}}]
    pending = service.store.db.execute("SELECT id,state FROM jobs WHERE project=? AND subject=? AND state IN ('queued','running') ORDER BY created_at DESC LIMIT 1",
                                      (spec.project, row["candidate_digest"])).fetchone()
    if pending:
        from .job_control import status
        worker = status(service.store, pending)
        if worker["interrupted"]:
            return "verification-interrupted", worker["next_actions"]
        return "verification-" + pending["state"], [{"tool": "jobs.show" if pending["state"] == "running" or worker["worker_active"] else "jobs.start",
                                                   "arguments": {"job": pending["id"]}}]
    profile = profile_named(spec.profile)
    if row["release_digest"] is not None:
        from .deployment import checked_release
        try:
            checked_release(service, spec.project, row["release_digest"])
        except DovetailError as error:
            return "release-blocked", [{"tool": "evidence.show", "arguments": project, "reason": error.code}]
        deployed = service.store.db.execute("SELECT id,state FROM deployments WHERE project=? AND release_digest=? AND participant=? AND state IN ('running','paused')",
                                           (spec.project, row["release_digest"], service._actor())).fetchone()
        if deployed:
            return "deployment-" + deployed["state"], [{"tool": "deploy.show", "arguments": project},
                                                       {"tool": "node.status", "arguments": {}}]
        active = service.store.db.execute("SELECT release_digest FROM deployments WHERE project=? AND participant=? AND state IN ('running','paused')",
                                         (spec.project, service._actor())).fetchone()
        return "release-ready", [{"tool": "deploy.plan", "arguments": {**project, "release_digest": row["release_digest"],
                                                                         "previous_release": active[0] if active else None}}]
    latest = service.store.db.execute("SELECT id,kind,state FROM jobs WHERE project=? AND subject=? ORDER BY created_at DESC LIMIT 1",
                                     (spec.project, row["candidate_digest"])).fetchone()
    if latest:
        if latest["state"] == "succeeded" and profile.deployment_target == "research-only":
            return "research-evidence", [{"tool": "evidence.show", "arguments": project}]
        if latest["state"] == "succeeded" and latest["kind"] == "ethereum-proof":
            return "bytecode-evidence-ready", [{"tool": "ethereum.assurance", "arguments": project},
                {"tool": "candidate.verify", "arguments": {**project, "idempotency_key": "verify-after-" + latest["id"]}}]
        if latest["state"] == "succeeded" and latest["kind"] == "verify":
            return "verification-complete", [{"tool": "evidence.show", "arguments": project},
                {"tool": "candidate.build", "arguments": {**project, "idempotency_key": "build-after-" + latest["id"]}}]
        return "verification-" + latest["state"], [{"tool": "jobs.show", "arguments": {"job": latest["id"]}}]
    kind = "verify" if profile.deployment_target == "research-only" else "build"
    return "verification-pending", [{"tool": "jobs.submit", "arguments": {**project, "kind": kind,
        "idempotency_key": kind + "-" + row["candidate_digest"]}}]


def accessible_artifact(service, project, target):
    row, _spec = service._project(project)
    pending = [(row[key], role) for key, role in (("spec_digest", "leaf"),
               ("candidate_digest", "candidate"), ("release_digest", "release")) if row[key]]
    for record in service.store.db.execute("SELECT spec_digest FROM revisions WHERE project=?", (project,)):
        pending.append((record[0], "leaf"))
    for job in service.store.db.execute("SELECT subject,request_digest,result_digest,error_digest FROM jobs WHERE project=?", (project,)):
        pending.extend((identity, role) for identity, role in zip(job, ("candidate", "leaf", "job-result", "error")) if identity)
    for record in service.store.db.execute("SELECT subject FROM events WHERE project=? AND kind LIKE 'candidate.%'", (project,)):
        pending.append((record[0], "candidate"))
    for query in ("SELECT details_digest FROM events WHERE project=?",
                  "SELECT plan_digest FROM deployments WHERE project=?"):
        pending.extend((record[0], "leaf") for record in service.store.db.execute(query, (project,)))
    visited = set()
    while pending and len(visited) < 4096:
        identity, role = pending.pop()
        if identity == target:
            return
        if (identity, role) in visited or role == "leaf":
            continue
        visited.add((identity, role))
        value = service.store.get(identity)
        if role == "candidate":
            pending.extend((entry["sha256"], "leaf") for entry in value["files"])
        elif role == "release":
            pending += [(value["receipt_digest"], "receipt"), (value["runtime_digest"], "leaf")]
        elif role == "job-result":
            pending.extend((value[key], child_role) for key, child_role in (
                ("receipt_digest", "receipt"), ("release_digest", "release"), ("runtime_digest", "leaf"),
                ("proof_receipt_digest", "ethereum-proof-receipt")) if value.get(key))
        elif role == "ethereum-proof-receipt":
            pending.append((value["report_digest"], "leaf"))
            pending.extend((identity, "leaf") for identity in value["logs"])
        elif role == "receipt":
            pending.extend((identity, "leaf") for identity in value["logs"])
            pending.extend((axis["artifact"], name if name in {"implementation", "solidity", "evm-refinement"} else "leaf")
                           for name, axis in value["axes"].items() if axis.get("artifact"))
        elif role == "evm-refinement":
            pending.append((value["report_digest"], "leaf"))
        elif role == "implementation":
            pending.extend((identity, "leaf") for identity in value["native_inputs"].values())
        elif role == "solidity":
            pending.extend((identity, "leaf") for identity in value["logs"])
            pending.extend((query[key], "leaf") for query in value["queries"] for key in ("query_digest", "answer_digest"))
        elif role == "error" and value.get("details", {}).get("log"):
            pending.append((value["details"]["log"], "leaf"))
    raise DovetailError("artifact_forbidden", "Artifact is not reachable from this project's lifecycle evidence.")


def install(service):
    def jobs(args):
        service._project(args.project)
        rows = [dict(row) for row in service.store.db.execute(
            "SELECT rowid AS cursor,id,kind,subject,state,result_digest,error_digest,created_at,updated_at FROM jobs WHERE project=? AND rowid>? ORDER BY rowid LIMIT ?",
            (args.project, args.after, args.limit))]
        return {"jobs": rows, "cursor": rows[-1]["cursor"] if rows else args.after}

    def sessions(args):
        service._project(args.project)
        rows = [dict(row) for row in service.store.db.execute(
            "SELECT rowid AS cursor,context,configuration_digest,certificate_digest,created_at FROM sessions WHERE project=? AND actor=? AND rowid>? ORDER BY rowid LIMIT ?",
            (args.project, service._actor(), args.after, args.limit))]
        return {"sessions": rows, "cursor": rows[-1]["cursor"] if rows else args.after}

    def start(args, kind):
        from .service import JobArgs, SubmitJobArgs
        submitted = service.jobs_submit(SubmitJobArgs(project=args.project, kind=kind, idempotency_key=args.idempotency_key))
        job = submitted["job"]
        return service.jobs_start(JobArgs(job=job["id"])) if job["state"] in {"queued", "running"} else service.jobs_show(JobArgs(job=job["id"]))

    def retry(args):
        from .service import JobArgs, SubmitJobArgs
        job = service.store.job(args.job)
        row, _spec = service._project(job["project"])
        require(job["state"] in {"failed", "cancelled", "interrupted"}, "retry_unavailable", "Only incomplete or failed jobs can be explicitly retried.")
        require(row["candidate_digest"] == job["subject"], "candidate_conflict", "This job belongs to another candidate; submit work for the current revision.")
        request = SubmitJobArgs.model_validate(service.store.get(job["request_digest"]))
        require(request.idempotency_key != args.idempotency_key, "idempotency_conflict", "A retry needs its own idempotency key.")
        submitted = service.jobs_submit(request.model_copy(update={"idempotency_key": args.idempotency_key}))
        next_job = submitted["job"]
        return service.jobs_start(JobArgs(job=next_job["id"])) if next_job["state"] in {"queued", "running"} else service.jobs_show(JobArgs(job=next_job["id"]))

    def implementation(args):
        repository = service.repository_for(service._project(args.project)[1]) if args.project else service.repository
        inventory = source_inventory(repository)
        return {"source_digest": digest(inventory), "files": inventory, "architecture": platform.machine(),
                "boundary": "Review installed sources before explicitly adopting a changed implementation."}

    def doctor(_args):
        dependencies = {name: shutil.which(name) for name in ("lake", "lean", "elan", "bwrap", "systemd-run", "prlimit")}
        boot = Path("/proc/sys/kernel/random/boot_id")
        return {"dependencies": {name: {"available": path is not None, "path": path} for name, path in dependencies.items()},
                "host": {"name": platform.node(), "boot_identity": hashlib.sha256(boot.read_bytes()).hexdigest() if boot.is_file() else None,
                         "boundary": "Self-reported host identity is a deployment check, not remote attestation."},
                "systemd_user_bus": Path(f"/run/user/{os.getuid()}/bus").exists(),
                "platform": platform.system(), "architecture": platform.machine(),
                "proof_limits": {"maximum_memory_mib": 2048, "maximum_cpu_percent": 200, "swap": False},
                "ready_to_attempt_proof_jobs": all(dependencies.values()) and Path(f"/run/user/{os.getuid()}/bus").exists(),
                "next_actions": [{"tool": "toolchain.show", "arguments": {}}],
                "boundary": "Dependency presence is a preflight; each worker must still establish its resource scope and sandbox."}

    def evidence(args):
        row, _spec = service._project(args.project)
        results = [dict(record) for record in service.store.db.execute(
            "SELECT id,kind,subject,state,result_digest,error_digest FROM jobs WHERE project=? ORDER BY created_at DESC LIMIT 100",
            (args.project,))]
        return {"candidate_digest": row["candidate_digest"], "release_digest": row["release_digest"],
                "jobs": [{**job, "current_candidate": job["subject"] == row["candidate_digest"],
                           "result": service.store.get(job["result_digest"]) if job["result_digest"] else None,
                           "error": service.store.get(job["error_digest"]) if job["error_digest"] else None} for job in results]}

    def artifact(args):
        import base64
        from .store import file_digest

        accessible_artifact(service, args.project, args.digest)
        path = service.store.blobs / args.digest
        require(file_digest(path) == args.digest, "artifact_corrupt", "Artifact no longer matches its digest.")
        with path.open("rb") as handle:
            handle.seek(args.offset)
            content = handle.read(args.limit)
        try:
            value, encoding = content.decode("utf-8"), "utf-8"
        except UnicodeError:
            value, encoding = base64.b64encode(content).decode(), "base64"
        result = {"digest": args.digest, "size": path.stat().st_size, "offset": args.offset,
                  "next_offset": args.offset + len(content), "encoding": encoding, "content": value}
        if args.offset == 0 and len(content) == path.stat().st_size:
            try:
                result["json"] = decode(content)
            except DovetailError:
                pass
        return result

    def log(args):
        job = service.store.job(args.job)
        service._project(job["project"])
        path = service.store.home / "jobs" / (args.job + ".log")
        require(path.exists() and not path.is_symlink(), "log_missing", "No regular worker launch log is available.")
        with path.open("rb") as handle:
            handle.seek(args.offset)
            content = handle.read(args.limit)
        return {"job": args.job, "content": content.decode("utf-8", errors="replace"),
                "next_offset": args.offset + len(content), "size": path.stat().st_size}

    def compare(args):
        service._project(args.project)
        experiments = []
        for identity in args.jobs:
            job = service.store.job(identity)
            require(job["project"] == args.project and job["state"] == "succeeded", "comparison_unavailable", "Compare completed jobs from this project.")
            result = service.store.get(job["result_digest"])
            if "experiment" in result:
                experiment = result["experiment"]
            else:
                axis = result.get("receipt", {}).get("axes", {}).get("experiments")
                require(axis is not None and axis.get("artifact"), "experiment_missing", "This job has no exploration result.")
                experiment = service.store.get(axis["artifact"])
            candidate = service.store.get(job["subject"])
            spec = service.store.get(candidate["spec_digest"])
            experiments.append({"job": identity, "spec_digest": candidate["spec_digest"], "parameters": spec["parameters"], "experiment": experiment})
        return {"experiments": experiments,
                "boundary": "Exhaustive finite certificate exploration is separate from universal protocol safety and liveness."}

    for name, arguments, handler, summary in (
        ("implementation.show", ImplementationArgs, implementation, "Inspect a project's pinned implementation or the development checkout before adopting an update."),
        ("system.doctor", Empty, doctor, "Inspect proof worker prerequisites and fixed local resource ceilings."),
        ("evidence.show", ProjectArgs, evidence, "Inspect verification axes and failures across immutable project revisions."),
        ("artifacts.read", ArtifactArgs, artifact, "Read a bounded, verified chunk of a project source or evidence artifact."),
        ("jobs.log", LogArgs, log, "Read bounded worker-launch diagnostics, including resource scope failures."),
        ("jobs.list", PageArgs, jobs, "Page through durable jobs, including interrupted and historical revisions."),
        ("sessions.list", PageArgs, sessions, "Page through this participant's current and historical ballot instances."),
        ("research.compare", CompareArgs, compare, "Compare completed experiments, counterexamples and parameters across research revisions."),
    ):
        service.register(name, arguments, handler, summary, True)
    service.register("candidate.verify", RunArgs, lambda args: start(args, "verify"), "Submit and start independent verification of the exact current candidate; inspect the returned durable job.")
    service.register("candidate.build", RunArgs, lambda args: start(args, "build"), "Submit and start a locally verified release build for the exact current candidate.")
    service.register("jobs.retry", RetryArgs, retry, "Explicitly retry incomplete work under its approved aggregate attempt budget, preserving the original result.")
