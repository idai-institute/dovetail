"""Agent-facing partial bytecode evidence, kept separate from deployment approval."""
from __future__ import annotations

import json
import sys
import time

from .encoding import blob_digest, decode, digest
from .errors import require
from .profiles import profile_named

SCHEMA = "dovetail-ethereum-module-check-v3"
FORKS = ["prague", "osaka", "bpo1", "bpo2"]
CLAIMS = ["DovetailEthereum.Ballot." + name for name in (
    "attestation_refinement", "arbitrary_attestation_refinement", "runtime_other_preserves_state",
    "failed_frame_rollback", "message_refinement", "trace_refinement", "finalized_trace_tally",
    "Creation.constructor_refinement", "Creation.deployment_refinement", "getter_refinement")]
REMAINING = ["event correspondence", "sufficient-gas progress"]
BOUNDARY = ("The installed backend proves runtime storage refinement, settled-message rollback and "
            "conditional voting safety over EVM traces, exact constructor initialization and code installation, "
            "and all getter return values. Event correspondence and gas progress are not proved. Partial evidence cannot authorize "
            "a compiler-independent deployment claim; ethereum-ballot-v1 retains its approved trust assumptions.")


def check_report(report: dict, runtime: bytes, creation: bytes, expected_claims: dict) -> None:
    """Accept only the installed partial-report format, never a stronger inferred claim."""
    binding = {"manifest_sha256": blob_digest(json.dumps(expected_claims, sort_keys=True, separators=(",", ":")).encode()),
               "claims": CLAIMS, "bound_declarations": len(expected_claims["declarations"]),
               "foundation_references": len(expected_claims["foundations"])}
    require(isinstance(report, dict) and report.get("schema_version") == SCHEMA
            and report.get("status") == "partial" and report.get("complete_registry_refinement") is False
            and report.get("remaining_obligations") == REMAINING
            and report.get("covered_forks") == FORKS
            and report.get("claim_binding") == binding
            and report.get("replay_scope") == ["Dovetail", "DovetailEthereum", "Blanc", "Jaune"]
            and report.get("runtime_sha256") == blob_digest(runtime)
            and report.get("creation_sha256") == blob_digest(creation)
            and isinstance(report.get("modules"), list) and bool(report["modules"])
            and isinstance(report.get("sources"), dict) and bool(report["sources"])
            and isinstance(report.get("compiled_artifacts"), dict) and bool(report["compiled_artifacts"]),
            "ethereum_proof_report_invalid", "Bytecode checker did not return evidence for the installed partial proof target.")


def verify(verifier, spec, candidate):
    """Run the installed checker within the existing worker's approved resource budget."""
    from .verification import fingerprint

    verifier.deadline = time.monotonic() + spec.limits.timeout_seconds
    verifier.output_limit = spec.limits.max_output_bytes
    require(spec.profile == "ethereum-ballot-v1", "profile_mismatch", "Bytecode checks require the Ethereum ballot profile.")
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
    verifier.command([sys.executable, str(root / "check.py"), "--report", str(destination)],
                     cwd=root, timeout=spec.limits.timeout_seconds)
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
    receipt = {"schema_version": "dovetail-ethereum-partial-receipt-v1", "spec_digest": digest(spec),
               "candidate_digest": digest(candidate), "verifier_digest": initial,
               "report_digest": verifier.store.put(report), "logs": verifier.logs,
               "complete_registry_refinement": False, "claim_binding": report["claim_binding"], "boundary": BOUNDARY}
    return {"proof_receipt_digest": verifier.store.put(receipt), "status": "partial",
            "complete_registry_refinement": False, "deployable": False,
            "remaining_obligations": REMAINING, "boundary": BOUNDARY}


def install(service):
    from .ethereum_tools import ProjectArgs
    from .workflow import RunArgs

    def assurance(args):
        row, spec = service._project(args.project)
        require(spec.profile == "ethereum-ballot-v1", "profile_mismatch", "Assurance details require the Ethereum ballot profile.")
        from .verification import fingerprint
        latest = service.store.db.execute(
            "SELECT id,state,result_digest FROM jobs WHERE project=? AND subject=? AND kind='ethereum-proof' ORDER BY created_at DESC LIMIT 1",
            (args.project, row["candidate_digest"])).fetchone()
        result = service.store.get(latest["result_digest"]) if latest and latest["result_digest"] else None
        receipt = service.store.get(result["proof_receipt_digest"]) if result else None
        return {"profile": spec.profile, "complete_registry_refinement": False, "boundary": BOUNDARY,
                "remaining_obligations": REMAINING, "available_claims": CLAIMS, "covered_forks": FORKS,
                "last_check": {"job": latest["id"], "state": latest["state"], "result": result,
                               "current_implementation": bool(receipt and receipt["verifier_digest"] == fingerprint(service.repository))} if latest else None,
                "trust_assumptions": profile_named(spec.profile).assumptions,
                "next_actions": [{"tool": "ethereum.check-proofs", "arguments": {"project": args.project,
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
                     "Independently check the pinned partial bytecode proofs in a bounded durable job; does not authorize deployment.")
