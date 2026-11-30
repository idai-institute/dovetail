"""Portable signed release reports, kept separate from independent local authority."""
from __future__ import annotations

from .encoding import digest
from .errors import require
from .identity import verify
from .models import Contract, Digest, Name, Release, SignedRecord, VerificationReceipt
from .profiles import profile_named


class ExportArgs(Contract):
    project: Name
    release_digest: Digest


class ReleaseReport(Contract):
    release: Release
    receipt: VerificationReceipt
    signature: SignedRecord
    release_signature: SignedRecord


class InspectArgs(Contract):
    project: Name
    report: ReleaseReport


def install(service):
    def export(args):
        row, spec = service._project(args.project)
        release = Release.model_validate(service.store.get(args.release_digest))
        require(release.spec_digest == row["spec_digest"], "release_stale", "Select the release's specification revision before exporting its report.")
        record = next((value for value in service.store.records("release", args.release_digest)
                       if value["release_signature"]["signer"] == service._actor()), None)
        require(record is not None, "local_verification_required", "No independently issued local release report exists.")
        report = ReleaseReport(release=release, receipt=VerificationReceipt.model_validate(service.store.get(release.receipt_digest)),
                               signature=SignedRecord.model_validate(record["signature"]),
                               release_signature=SignedRecord.model_validate(record["release_signature"]))
        validate(report, row, spec)
        return {"report": report.model_dump(mode="json"), "release_digest": args.release_digest,
                "boundary": "This signed report is portable evidence for comparison. Each recipient still verifies and builds independently."}

    def validate(report, row, spec):
        release, receipt = report.release, report.receipt
        require(release.spec_digest == receipt.spec_digest == row["spec_digest"]
                and release.candidate_digest == receipt.candidate_digest == row["candidate_digest"]
                and release.profile_digest == receipt.profile_digest == digest(profile_named(spec.profile))
                and release.receipt_digest == digest(receipt) and release.builder_digest == receipt.verifier_digest,
                "evidence_mismatch", "Release and receipt do not bind the current approved inputs.")
        require(report.signature.signer == report.release_signature.signer, "signature_scope_mismatch", "Both report signatures must come from the same participant.")
        verify(report.signature, purpose="evidence", subject=digest(receipt), context=row["spec_digest"], trusted_keys=service._roster(spec))
        verify(report.release_signature, purpose="release", subject=digest(release), context=row["spec_digest"], trusted_keys=service._roster(spec))

    def inspect(args):
        row, spec = service._project(args.project)
        validate(args.report, row, spec)
        release = args.report.release
        identity = service.store.put(release)
        service.store.put(args.report.receipt)
        service.store.remember("peer-release", identity, args.report.release_signature.signer, args.report)
        local = service.store.get(row["release_digest"]) if row["release_digest"] else None
        return {"release_digest": identity, "signer": args.report.release_signature.signer,
                "status": "authenticated-peer-report", "peer_claims": args.report.receipt.model_dump(mode="json"),
                "local_release_digest": row["release_digest"],
                "same_runtime_bytes": local["runtime_digest"] == release.runtime_digest if local else None,
                "deployment_authority_granted": False,
                "next_actions": [{"tool": "evidence.show", "arguments": {"project": args.project}}]}

    service.register("release.export", ExportArgs, export, "Export the signed receipt and exact release identities for independent peer comparison.", True)
    service.register("release.inspect", InspectArgs, inspect, "Authenticate a peer report and compare runtime hashes without importing deployment authority.")
