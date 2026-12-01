"""Exact-release staging and approval-bound, recoverable local deployment transitions."""
from __future__ import annotations

import platform
import secrets
import time
from typing import Any, Literal

from pydantic import Field

from .encoding import digest
from .errors import DovetailError, require
from .identity import verify
from .models import Contract, DeploymentPlan, Digest, Name, Release, SignedRecord, VerificationReceipt
from .profiles import profile_named
from .runtime import installed_core
from .verification import fingerprint


class ProjectArgs(Contract):
    project: Name


class PlanArgs(ProjectArgs):
    release_digest: Digest
    previous_release: Digest | None = None


class PlanIdentity(ProjectArgs):
    plan_digest: Digest


class DeploymentIdentity(ProjectArgs):
    deployment: str = Field(pattern=r"^dep_[a-f0-9]{24}$")


class StateArgs(DeploymentIdentity):
    state: Literal["paused", "running", "revoked"]


def checked_release(service, project: str, identity: str) -> tuple[Release, Any]:
    row, spec = service._project(project)
    service._require_approved(spec)
    release = Release.model_validate(service.store.get(identity))
    require(release.spec_digest == row["spec_digest"] and release.candidate_digest == row["candidate_digest"],
            "release_stale", "Release belongs to a different specification or candidate revision.")
    require(release.architecture == platform.machine(), "architecture_mismatch", "Build this release independently on the deployment node.")
    require(release.builder_digest == fingerprint(service.repository_for(spec)), "implementation_changed",
            "Installed adapters differ from the verified release. Build and approve a new release.")
    evidence = service.store.records("release", identity)
    local = next((r for r in evidence if r.get("release_signature", {}).get("signer") == service._actor()), None)
    require(local is not None, "local_verification_required", "This node must independently verify and build the candidate before deploying it.")
    verify(SignedRecord.model_validate(local["release_signature"]), purpose="release", subject=identity,
           context=row["spec_digest"], trusted_keys={service._actor(): service.keys.public(service._actor())["public_key"]})
    receipt = VerificationReceipt.model_validate(service.store.get(release.receipt_digest))
    verify(SignedRecord.model_validate(local["signature"]), purpose="evidence", subject=release.receipt_digest,
           context=row["spec_digest"], trusted_keys={service._actor(): service.keys.public(service._actor())["public_key"]})
    profile = profile_named(spec.profile)
    require(receipt.spec_digest == release.spec_digest and receipt.candidate_digest == release.candidate_digest
            and receipt.profile_digest == release.profile_digest == digest(profile)
            and receipt.verifier_digest == release.builder_digest,
            "evidence_mismatch", "Release evidence is bound to different inputs.")
    require(all(axis in receipt.axes and receipt.axes[axis].status == "passed" for axis in profile.required_axes),
            "evidence_incomplete", "Every required evidence axis must pass before deployment.")
    return release, spec


def active_runtime(service, project: str):
    row = service.store.db.execute("SELECT * FROM deployments WHERE project=? AND participant=? AND state='running'",
                                   (project, service._actor())).fetchone()
    require(row is not None, "deployment_inactive", "This node has no running deployment for the project.")
    release, spec = checked_release(service, project, row["release_digest"])
    return release, spec, installed_core(service.store, release.model_dump(mode="json"))


def install(service) -> None:
    def show(args: ProjectArgs) -> dict[str, Any]:
        service._project(args.project)
        rows = [dict(row) for row in service.store.db.execute(
            "SELECT * FROM deployments WHERE project=? AND participant=? ORDER BY updated_at DESC",
            (args.project, service._actor()))]
        for row in rows:
            row["effective_state"] = row["state"]
            if row["state"] == "running":
                try:
                    checked_release(service, args.project, row["release_digest"])
                except DovetailError as error:
                    row.update(effective_state="blocked", blocked_by=error.payload())
        return {"deployments": rows}

    def plan(args: PlanArgs) -> dict[str, Any]:
        release, spec = checked_release(service, args.project, args.release_digest)
        target = profile_named(spec.profile).deployment_target
        require(target != "research-only", "deployment_unsupported", "Research evidence cannot authorize a deployment.")
        current = service.store.db.execute("SELECT release_digest FROM deployments WHERE project=? AND participant=? AND state IN ('running','paused')",
                                          (args.project, service._actor())).fetchone()
        require((current[0] if current else None) == args.previous_release, "deployment_conflict",
                "An upgrade must explicitly name the active release it replaces.", active_release=current[0] if current else None)
        value = DeploymentPlan(project=args.project, spec_digest=release.spec_digest,
                               release_digest=args.release_digest, participant=service._actor(), target=target,
                               configuration={"runtime": "native-protocol-core", "transport": "dovetail-node",
                                              "state_migration": "new-session-preserve-signing-locks"},
                               previous_release=args.previous_release)
        identity = service.store.put(value)
        return {"plan_digest": identity, "plan": value.model_dump(mode="json"),
                "effects": ["Install the exact locally verified executable.", "Enable this participant's protocol tools.",
                            "Retain all signing locks and history across pause, recovery and upgrades."],
                "next_actions": [{"tool": "deploy.approve", "arguments": {"project": args.project, "plan_digest": identity}}]}

    def read_plan(args: PlanIdentity):
        value = DeploymentPlan.model_validate(service.store.get(args.plan_digest))
        require(value.project == args.project and value.participant == service._actor(), "plan_mismatch",
                "Deployment plan belongs to another project or participant.")
        release, spec = checked_release(service, args.project, value.release_digest)
        require(value.spec_digest == release.spec_digest, "plan_mismatch", "Plan requirements do not match the release.")
        return value, release, spec

    def approve(args: PlanIdentity) -> dict[str, Any]:
        value, _release, _spec = read_plan(args)
        signature = service.keys.sign(service._actor(), "deployment", args.plan_digest, value.spec_digest)
        service.store.remember("deployment", args.plan_digest, service._actor(), signature)
        return {"approval": signature.model_dump(mode="json"), "next_actions": [
            {"tool": "deploy.apply", "arguments": args.model_dump(mode="json")}]}

    def apply(args: PlanIdentity) -> dict[str, Any]:
        value, release, _spec = read_plan(args)
        approvals = service.store.records("deployment", args.plan_digest)
        require(len(approvals) == 1, "deployment_unapproved", "Approve this exact plan before applying it.")
        verify(SignedRecord.model_validate(approvals[0]), purpose="deployment", subject=args.plan_digest,
               context=value.spec_digest, trusted_keys={service._actor(): service.keys.public(service._actor())["public_key"]})
        core = installed_core(service.store, release.model_dump(mode="json"))
        require(core("lock", previous="probe", proposed="other") is False, "staging_failed", "The staged native runtime failed its smoke check.")
        with service.store.transaction():
            existing = service.store.db.execute("SELECT * FROM deployments WHERE plan_digest=?", (args.plan_digest,)).fetchone()
            if existing:
                require(existing["state"] == "running", "deployment_inactive", "This plan has already been applied and later paused, replaced or revoked.")
                return {"deployment": existing["id"], "state": "running", "release_digest": value.release_digest,
                        "next_actions": [{"tool": "node.start", "arguments": {}}]}
            current = service.store.db.execute("SELECT release_digest FROM deployments WHERE project=? AND participant=? AND state IN ('running','paused')",
                                              (args.project, service._actor())).fetchone()
            require((current[0] if current else None) == value.previous_release, "deployment_conflict", "Active release changed after planning.")
            if current:
                service.store.db.execute("UPDATE deployments SET state='superseded',updated_at=? WHERE project=? AND participant=? AND state IN ('running','paused')",
                                          (time.time(), args.project, service._actor()))
            identity = "dep_" + secrets.token_hex(12)
            service.store.db.execute("INSERT INTO deployments VALUES(?,?,?,?,?,'running',?,?)",
                                      (identity, args.project, service._actor(), args.plan_digest, value.release_digest,
                                       time.time(), service.store.put({"runtime_digest": release.runtime_digest})))
            service.store.event(args.project, "deployment.running", identity, {"release_digest": value.release_digest,
                                "previous_release": value.previous_release})
        return {"deployment": identity, "state": "running", "release_digest": value.release_digest,
                "next_actions": [{"tool": "node.start", "arguments": {}}]}

    def state(args: StateArgs) -> dict[str, Any]:
        service._project(args.project)
        with service.store.transaction():
            row = service.store.db.execute("SELECT * FROM deployments WHERE id=? AND project=? AND participant=?",
                                           (args.deployment, args.project, service._actor())).fetchone()
            require(row is not None, "deployment_missing", "Deployment was not found for this participant.")
            transitions = {"running": {"paused", "revoked"}, "paused": {"running", "revoked"}}
            require(args.state == row["state"] or args.state in transitions.get(row["state"], set()),
                    "deployment_transition", "Revoked and superseded deployments cannot resume.")
            if args.state == "running":
                checked_release(service, args.project, row["release_digest"])
            service.store.db.execute("UPDATE deployments SET state=?,updated_at=? WHERE id=?",
                                      (args.state, time.time(), args.deployment))
            service.store.event(args.project, "deployment." + args.state, args.deployment, {})
        return {"deployment": args.deployment, "state": args.state, "signing_locks_retained": True}

    for name, arguments, handler, summary, read_only in [
        ("deploy.plan", PlanArgs, plan, "Prepare exact-release deployment or upgrade effects for approval.", False),
        ("deploy.approve", PlanIdentity, approve, "Sign this participant's exact deployment plan.", False),
        ("deploy.apply", PlanIdentity, apply, "Stage the verified runtime and atomically apply an approved plan; retries are idempotent.", False),
        ("deploy.show", ProjectArgs, show, "Inspect deployments and their exact release identities.", True),
        ("deploy.state", StateArgs, state, "Pause, resume or permanently revoke a deployment while retaining signing locks.", False),
    ]:
        service.register(name, arguments, handler, summary, read_only)
