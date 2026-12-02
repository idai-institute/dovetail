"""Agent-facing bytecode proof evidence, kept separate from deployment approval."""
from __future__ import annotations

import json
import sys
import time

from .encoding import blob_digest, decode, digest
from .errors import DovetailError, require
from .profiles import ETHEREUM_PROFILES, PROVED_ETHEREUM_PROFILES, profile_named

SCHEMA = "dovetail-ethereum-module-check-v4"
FORKS = ["prague", "osaka", "bpo1", "bpo2", "amsterdam"]
CLAIMS = ["DovetailEthereum.Ballot." + name for name in (
    "attestation_refinement", "arbitrary_attestation_refinement", "runtime_other_preserves_state",
    "failed_frame_rollback", "message_refinement", "trace_refinement", "finalized_trace_tally",
    "Creation.constructor_refinement", "Creation.deployment_refinement", "getter_refinement",
    "attestation_progress", "attestation_progress_bounded", "arbitrary_attestation_events",
    "runtime_other_preserves_logs", "Creation.constructor_preserves_logs", "Creation.deployment_preserves_logs",
    "transaction_events", "transaction_refinement", "transaction_trace_refinement", "finalized_transaction_tally")]
REMAINING = []
PROGRESS = {"frame_gas": 1000000, "max_calldata_bytes": 1048576}
BOUNDARY = ("The backend proves exact runtime storage and events, accepted-call progress, constructor initialization "
            "and code installation, all getter values, settled-call rollback and conditional voting safety. "
            "Coverage is limited to the listed EVM forks, including Amsterdam. Constructor success and transaction "
            "inclusion are not guaranteed. A standalone proof receipt does not authorize deployment or change "
            "ethereum-ballot-v1's approved compiler and solver assumptions.")


def check_report(report: dict, runtime: bytes, creation: bytes, expected_claims: dict) -> None:
    """Require the complete installed claim set, byte identities, fork scope and progress bounds."""
    binding = {"manifest_sha256": blob_digest(json.dumps(expected_claims, sort_keys=True, separators=(",", ":")).encode()),
               "claims": CLAIMS, "bound_declarations": len(expected_claims["declarations"]),
               "foundation_references": len(expected_claims["foundations"])}
    require(expected_claims.get("claims") == CLAIMS
            and isinstance(report, dict) and report.get("schema_version") == SCHEMA
            and report.get("status") == "verified" and report.get("complete_registry_refinement") is True
            and report.get("attestation_progress") == PROGRESS and report.get("constructor_progress_proved") is False
            and report.get("remaining_obligations") == REMAINING
            and report.get("covered_forks") == FORKS
            and report.get("claim_binding") == binding
            and report.get("replay_scope") == ["Dovetail", "DovetailEthereum", "Blanc", "Jaune"]
            and report.get("runtime_sha256") == blob_digest(runtime)
            and report.get("creation_sha256") == blob_digest(creation)
            and isinstance(report.get("modules"), list) and bool(report["modules"])
            and isinstance(report.get("sources"), dict) and bool(report["sources"])
            and isinstance(report.get("compiled_artifacts"), dict) and bool(report["compiled_artifacts"]),
            "ethereum_proof_report_invalid", "Bytecode checker did not return evidence for the installed proof target.")


def run_check(verifier, spec, candidate):
    """Replay bytecode proofs within the caller's remaining approved job budget."""
    from .verification import fingerprint
    from .progress import ReplayProgress, write as progress

    require(spec.profile in ETHEREUM_PROFILES, "profile_mismatch", "Bytecode checks require the Ethereum ballot profile.")
    profile = profile_named(spec.profile)
    initial = fingerprint(verifier.repository)
    require(candidate.spec_digest == digest(spec) and candidate.profile_digest == digest(profile),
            "candidate_mismatch", "Candidate does not match this specification and profile.")
    require(candidate.implementation.get("source_digest") == initial, "implementation_changed",
            "Review the changed implementation and refresh the candidate before checking bytecode proofs.")
    root = verifier.repository / "ethereum"
    require((root / "check.py").is_file() and (root / "artifacts/runtime.hex").is_file()
            and (root / "artifacts/creation.hex").is_file(),
            "ethereum_backend_missing", "Install the pinned Ethereum backend from this repository before checking proofs.")
    verifier.workspace.mkdir(mode=0o700, parents=True, exist_ok=True)
    destination = verifier.workspace / "ethereum-proof.json"
    progress(verifier.workspace, "evm-build")
    verifier.command([sys.executable, str(root / "check.py"), "--report", str(destination)],
                     cwd=root, timeout=spec.limits.timeout_seconds, on_output=ReplayProgress(verifier.workspace))
    require(destination.is_file() and not destination.is_symlink()
            and destination.stat().st_nlink == 1 and destination.stat().st_size <= spec.limits.max_output_bytes,
            "ethereum_proof_report_invalid", "Expected one bounded, independent bytecode proof report.")
    report = decode(destination.read_bytes())
    runtime = bytes.fromhex((root / "artifacts/runtime.hex").read_text().strip())
    creation = bytes.fromhex((root / "artifacts/creation.hex").read_text().strip())
    expected_claims = decode((root / "artifacts/claims.json").read_bytes())
    check_report(report, runtime, creation, expected_claims)
    require(initial == fingerprint(verifier.repository), "source_changed",
            "Verifier source changed during the bytecode check; no evidence is issued.")
    progress(verifier.workspace, "evm-report-checked", claims=len(CLAIMS), modules=len(report["modules"]))
    return report, initial


def verify(verifier, spec, candidate):
    """Run a standalone proof job without authorizing a release."""
    verifier.deadline = time.monotonic() + spec.limits.timeout_seconds
    verifier.output_limit = spec.limits.max_output_bytes
    report, initial = run_check(verifier, spec, candidate)
    receipt = {"schema_version": "dovetail-ethereum-proof-receipt-v2", "spec_digest": digest(spec),
               "candidate_digest": digest(candidate), "verifier_digest": initial,
               "report_digest": verifier.store.put(report), "logs": verifier.logs,
               "complete_registry_refinement": True, "claim_binding": report["claim_binding"],
               "boundary": BOUNDARY, "covered_forks": FORKS, "attestation_progress": PROGRESS}
    return {"proof_receipt_digest": verifier.store.put(receipt), "status": "verified",
            "complete_registry_refinement": True, "deployable": False,
            "remaining_obligations": REMAINING, "boundary": BOUNDARY, "covered_forks": FORKS, "attestation_progress": PROGRESS}


def install(service):
    from .ethereum_tools import ProjectArgs
    from .workflow import RunArgs

    def assurance(args):
        row, spec = service._project(args.project)
        require(spec.profile in ETHEREUM_PROFILES, "profile_mismatch", "Assurance details require the Ethereum ballot profile.")
        from .verification import fingerprint
        latest = service.store.db.execute(
            "SELECT id,state,result_digest FROM jobs WHERE project=? AND subject=? AND kind='ethereum-proof' ORDER BY created_at DESC LIMIT 1",
            (args.project, row["candidate_digest"])).fetchone()
        result = service.store.get(latest["result_digest"]) if latest and latest["result_digest"] else None
        receipt = service.store.get(result["proof_receipt_digest"]) if result else None
        current = bool(receipt and receipt["verifier_digest"] == fingerprint(service.repository_for(spec)))
        checked = bool(current and latest["state"] == "succeeded" and result.get("status") == "verified"
                       and receipt.get("complete_registry_refinement") is True)
        release_check = None
        if spec.profile in PROVED_ETHEREUM_PROFILES and row["release_digest"]:
            from .deployment import checked_release
            from .ethereum_strict import check_artifact
            from .models import VerificationReceipt
            try:
                release, _ = checked_release(service, args.project, row["release_digest"])
                verification = VerificationReceipt.model_validate(service.store.get(release.receipt_digest))
                artifact_digest = verification.axes["evm-refinement"].artifact
                require(artifact_digest is not None, "ethereum_evidence_missing", "The local release lacks its bytecode proof artifact.")
                artifact = service.store.get(artifact_digest)
                check_artifact(service.repository_for(spec), service.store, artifact)
                release_check = {"release_digest": row["release_digest"], "status": "verified",
                                 "proof_artifact_digest": artifact_digest, "report_digest": artifact["report_digest"]}
                cache_axis = verification.axes.get("host-cache")
                release_check["verification_mode"] = "trusted-host-cache" if cache_axis else "independent"
                if cache_axis:
                    release_check["proof_reuse"] = service.store.get(cache_axis.artifact)
                checked = True
            except DovetailError as error:
                release_check = {"release_digest": row["release_digest"], "status": "blocked", "error": error.payload()}
        return {"profile": spec.profile, "complete_registry_refinement": checked, "available_refinement_complete": True,
                "local_release": release_check,
                "boundary": BOUNDARY, "attestation_progress": PROGRESS,
                "remaining_obligations": REMAINING, "available_claims": CLAIMS, "covered_forks": FORKS,
                "last_check": {"job": latest["id"], "state": latest["state"], "result": result,
                               "current_implementation": current} if latest else None,
                "trust_assumptions": profile_named(spec.profile).assumptions,
                "next_actions": [] if checked else [{"tool": "candidate.build" if spec.profile == "ethereum-ballot-cached-v1" else "ethereum.check-proofs", "arguments": {"project": args.project,
                    "idempotency_key": "evm-proof-" + row["candidate_digest"]}}] if row["candidate_digest"] else
                    [{"tool": "candidate.create", "arguments": {"project": args.project}}]}

    def start(args):
        from .service import JobArgs, SubmitJobArgs
        submitted = service.jobs_submit(SubmitJobArgs(project=args.project, kind="ethereum-proof", idempotency_key=args.idempotency_key))
        job = submitted["job"]
        return service.jobs_start(JobArgs(job=job["id"])) if job["state"] in {"queued", "running"} else service.jobs_show(JobArgs(job=job["id"]))

    service.register("ethereum.assurance", ProjectArgs, assurance,
                     "Explain Ethereum proof coverage, outstanding obligations and the latest local proof job.", True)
    service.register("ethereum.check-proofs", RunArgs, start,
                     "Independently check the pinned bytecode proofs in a bounded durable job; does not authorize deployment.")
