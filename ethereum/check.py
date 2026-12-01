#!/usr/bin/env python3
"""Check pinned Ethereum proof modules with dependency-ordered kernel replay.

Use the repository resource limiter on shared hosts. Reports bind the complete
registry claims to the covered forks and the exact creation/runtime artifacts.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import tempfile
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
SCOPE = ["Dovetail", "DovetailEthereum", "Blanc", "Jaune"]
TARGET = "DovetailEthereum.Audit"

CLAIMS = ["DovetailEthereum.Ballot." + name for name in (
    "attestation_refinement", "arbitrary_attestation_refinement", "runtime_other_preserves_state",
    "failed_frame_rollback", "message_refinement", "trace_refinement", "finalized_trace_tally",
    "Creation.constructor_refinement", "Creation.deployment_refinement", "getter_refinement",
    "attestation_progress", "attestation_progress_bounded", "arbitrary_attestation_events",
    "runtime_other_preserves_logs", "Creation.constructor_preserves_logs", "Creation.deployment_preserves_logs",
    "transaction_events", "transaction_refinement", "transaction_trace_refinement", "finalized_transaction_tally")]
REMAINING = []
PROGRESS = {"frame_gas": 1000000, "max_calldata_bytes": 1048576}


def canonical_digest(value) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def summarize_claims(report: dict, claims: list[str] | None = None) -> dict:
    """Hash structural theorem types and their complete semantic dependency closure."""
    claims = CLAIMS if claims is None else claims
    if (not isinstance(report, dict) or report.get("schema_version") != "dovetail-ethereum-claim-structure-v1"
            or report.get("claims") != claims or not claims):
        raise ValueError("Missing or substituted expected theorem list")
    groups = {}
    for key, field in (("declarations", "descriptor"), ("foundations", "identity")):
        rows = report.get(key)
        if not isinstance(rows, list) or not rows:
            raise ValueError("Missing claim dependency closure")
        result = {}
        for row in rows:
            if (not isinstance(row, dict) or set(row) != {"name", "module", field}
                    or not isinstance(row["name"], str) or not row["name"]
                    or not isinstance(row["module"], str) or not row["module"]
                    or row["name"] in result or not isinstance(row[field], list) or not row[field]):
                raise ValueError("Malformed or duplicate claim dependency")
            in_scope = row["module"].split(".")[0] in SCOPE
            if in_scope != (key == "declarations"):
                raise ValueError("Semantic dependency moved across the trusted foundation boundary")
            result[row["name"]] = {"module": row["module"], "sha256": canonical_digest(row[field])}
        groups[key] = result
    if set(groups["declarations"]) & set(groups["foundations"]) or not set(claims) <= set(groups["declarations"]):
        raise ValueError("Incomplete or overlapping claim dependency closure")
    return {"schema_version": "dovetail-ethereum-claim-bindings-v1", "claims": claims, **groups}


def check_claims(report: dict, expected: dict) -> dict:
    """Reject valid proofs of different statements or substituted semantic definitions."""
    actual = summarize_claims(report)
    if actual != expected:
        raise ValueError("Claim statements or their semantic definitions differ from the reviewed manifest")
    return {"manifest_sha256": canonical_digest(expected), "claims": CLAIMS,
            "bound_declarations": len(actual["declarations"]),
            "foundation_references": len(actual["foundations"])}


def checker_environment() -> dict[str, str]:
    """Let Lake resolve imports, then release it before the native checker starts."""
    command = ["lake", "env", "python3", "-c",
               "import json, os; print(json.dumps({key: os.environ.get(key) for key in ['LEAN_PATH', 'LEAN_SYSROOT', 'PATH']}))"]
    configured = json.loads(subprocess.run(command, cwd=ROOT, check=True, capture_output=True,
                                          text=True, timeout=30).stdout)
    return {**os.environ, **{key: value for key, value in configured.items() if value is not None}}


def sha256(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            value.update(chunk)
    return value.hexdigest()


def check_inventory(inventory: dict) -> list[dict]:
    """Require the complete in-scope DAG in dependency-first order."""
    if not isinstance(inventory, dict):
        raise ValueError("Checker inventory must be an object")
    if inventory.get("status") != "inventory" or inventory.get("replay_scope") != SCOPE:
        raise ValueError("Checker returned an unexpected inventory scope")
    rows = inventory.get("modules")
    if not isinstance(rows, list) or not rows:
        raise ValueError("Checker returned an empty dependency inventory")
    seen = set()
    for row in rows:
        if not isinstance(row, dict) or not isinstance(row.get("file"), str):
            raise ValueError("Dependency row must identify its compiled file")
        name, imports = row.get("module"), row.get("imports")
        if (not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name)
                or len(name) > 240 or name.split(".")[0] not in SCOPE or name in seen):
            raise ValueError("Invalid or duplicate dependency module")
        if not isinstance(imports, list) or not all(isinstance(item, str) for item in imports):
            raise ValueError("Invalid dependency imports")
        if any(item.split(".")[0] in SCOPE and item not in seen for item in imports):
            raise ValueError("In-scope dependency is absent or appears after its dependent")
        path = Path(row["file"])
        suffix = Path(*name.split(".")).with_suffix(".olean")
        if not path.is_absolute() or not path.as_posix().endswith("/" + suffix.as_posix()):
            raise ValueError("Module path does not match the compiled module identity")
        seen.add(name)
    if rows[-1]["module"] != TARGET:
        raise ValueError("Inventory does not end at the fixed assurance target")
    return rows


def artifacts(rows: list[dict]) -> dict[str, Path]:
    """Bind the actual module files, including auxiliary data when present."""
    result = {}
    for row in rows:
        path = Path(row["file"])
        result[row["module"] + ".olean"] = path
        for suffix in (".private", ".server"):
            companion = path.with_name(path.name + suffix)
            if companion.is_file():
                result[row["module"] + ".olean" + suffix] = companion
    result["checker"] = ROOT / ".lake/build/bin/dovetail-evm-audit"
    return result


def freeze_artifacts(files: dict[str, Path], hashes: dict[str, str], directory: Path) -> None:
    """Copy the checked graph so a concurrent cache rebuild cannot replace its inputs."""
    for identity, source in files.items():
        if identity == "checker":
            target = directory / "checker"
        else:
            module, separator, companion = identity.rpartition(".olean")
            if (not separator or companion not in {"", ".private", ".server"}
                    or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module)):

                raise ValueError("Invalid compiled artifact identity")
            target = directory.joinpath(*module.split("."))
            target = target.with_name(target.name + ".olean" + companion)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        target.chmod(0o500 if identity == "checker" else 0o400)
        if sha256(target) != hashes[identity]:
            raise ValueError("Compiled artifact changed while freezing the replay inputs")


def sources() -> dict[str, Path]:
    result = {"ethereum/" + str(path.relative_to(ROOT)): path
              for pattern in ("*.py", "*.lean", "DovetailEthereum/**/*.lean", "artifacts/*")
              for path in ROOT.glob(pattern) if path.is_file()}
    for name in ("lean-toolchain", "lake-manifest.json"):
        result["ethereum/" + name] = ROOT / name
    for name in ("Dovetail/Ethereum/Ballot.lean", "Dovetail/Ethereum/BallotStorage.lean",
                 "Dovetail/Ethereum/BallotComposition.lean", "Dovetail/Runtime/Ballot.lean",
                 "Dovetail/Consensus/UnanimousBallot.lean", "Dovetail/Protocol/KernelReplay.lean",
                 "exchange/src/pxc/dovetail/contracts/UnanimousBallot.sol"):
        result[name] = ROOT.parent / name
    return result


def snapshot(paths: dict[str, Path]) -> dict[str, str]:
    return {name: sha256(path) for name, path in sorted(paths.items())}


def checked_command(arguments: list[str], *, checker: Path | None = None,
                    environment: dict[str, str] | None = None) -> dict:
    command = [str(checker or ROOT / ".lake/build/bin/dovetail-evm-audit"), *arguments]
    environment = checker_environment() if environment is None else environment
    result = subprocess.run(command, cwd=ROOT, env=environment, text=True, capture_output=True, timeout=600)
    if result.returncode:
        raise RuntimeError(result.stderr[-12000:] or result.stdout[-12000:] or
                           f"Checker terminated with status {result.returncode}")
    report = json.loads(result.stdout)
    if not isinstance(report, dict):
        raise ValueError("Checker did not return an object")
    return report


def validate_results(module: str, replay: dict, audit: dict) -> None:
    """Require paired independent kernel and axiom checks for the same declarations."""
    def roots(value):
        result = value.get("roots")
        return isinstance(result, list) and all(isinstance(name, str) for name in result)

    if (replay.get("status") != "replayed-module" or replay.get("module") != module
            or replay.get("imports_require_replay") is not True
            or replay.get("axioms_require_audit") is not True
            or replay.get("complete_registry_refinement") is not False
            or not roots(replay) or type(replay.get("kernel_checked_declarations")) is not int
            or replay["kernel_checked_declarations"] < len(replay["roots"])):
        raise ValueError("Invalid independent replay result")
    if (audit.get("status") != "audited-module" or audit.get("module") != module
            or audit.get("complete_registry_refinement") is not False or not roots(audit)
            or sorted(audit["roots"]) != sorted(replay["roots"])
            or type(audit.get("axiom_walk_declarations")) is not int
            or audit["axiom_walk_declarations"] < len(set(audit["roots"]))
            or not isinstance(audit.get("axioms"), list)
            or not all(isinstance(name, str) for name in audit["axioms"])
            or set(audit["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}):
        raise ValueError("Invalid independent axiom audit result")


def verify_inputs() -> tuple[str, str]:
    """Check that the manifest still describes the committed code and Solidity input."""
    manifest = json.loads((ROOT / "artifacts/manifest.json").read_text())
    runtime = (ROOT / "artifacts/runtime.hex").read_text().strip()
    creation = (ROOT / "artifacts/creation.hex").read_text().strip()
    if (manifest.get("schema_version") != "dovetail-ethereum-proof-input-v1"
            or not re.fullmatch("[0-9a-f]+", runtime) or len(runtime) % 2
            or not re.fullmatch("[0-9a-f]+", creation) or len(creation) % 2):
        raise ValueError("Invalid pinned bytecode input format")
    for kind, code in (("runtime", runtime), ("creation", creation)):
        content = bytes.fromhex(code)
        if (manifest.get(kind + "_sha256") != hashlib.sha256(content).hexdigest()
                or manifest.get(kind + "_bytes") != len(content)):
            raise ValueError("Manifest does not match the committed " + kind + " bytes")
    if manifest.get("source_sha256") != sha256(ROOT.parent / "exchange/src/pxc/dovetail/contracts/UnanimousBallot.sol"):
        raise ValueError("Manifest does not match the Solidity source; regenerate and review the proof target")
    return runtime, creation


def check() -> dict:
    started = time.time()
    runtime, creation = verify_inputs()
    inputs = sources()
    source_snapshot = snapshot(inputs)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True, stdout=sys.stderr)
    if snapshot(sources()) != source_snapshot:
        raise ValueError("Proof source changed during the build")
    rows = check_inventory(checked_command(["--inventory", TARGET]))
    files = artifacts(rows)
    before = snapshot(files)
    reports = []
    with tempfile.TemporaryDirectory(prefix="proof-replay-", dir=ROOT / ".lake") as directory:
        frozen = Path(directory)
        freeze_artifacts(files, before, frozen)
        environment = checker_environment()
        environment["LEAN_PATH"] = str(frozen) + ":" + environment.get("LEAN_PATH", "")
        claims = checked_command(["--claims", TARGET, *CLAIMS], checker=frozen / "checker", environment=environment)
        claim_binding = check_claims(claims, json.loads((ROOT / "artifacts/claims.json").read_text()))
        del claims
        for index, row in enumerate(rows):
            report = checked_command(["--single", row["module"]], checker=frozen / "checker", environment=environment)
            audited = checked_command(["--axioms", row["module"]], checker=frozen / "checker", environment=environment)
            validate_results(row["module"], report, audited)
            report["axiom_audit"] = audited
            reports.append(report)
            print(f"Replayed {index + 1}/{len(rows)}: {row['module']}", file=sys.stderr, flush=True)
        for kind, module, code in (("runtime", "DovetailEthereum.Ballot.Entry", runtime),
                                   ("creation", "DovetailEthereum.Ballot.Creation.Lift", creation)):
            bound = checked_command(["--bind-" + kind, module, code],
                                    checker=frozen / "checker", environment=environment)
            if (bound.get("status") != kind + "-bound" or bound.get("module") != module
                    or bound.get("bytes") != len(bytes.fromhex(code))):
                raise ValueError(kind.capitalize() + " artifact was not bound to the checked code literal")
    if snapshot(artifacts(rows)) != before or snapshot(sources()) != source_snapshot:
        raise ValueError("Proof source or compiled artifacts changed during replay; no evidence issued")
    return {"schema_version": "dovetail-ethereum-module-check-v4", "status": "verified",
            "runtime_sha256": hashlib.sha256(bytes.fromhex(runtime)).hexdigest(),
            "creation_sha256": hashlib.sha256(bytes.fromhex(creation)).hexdigest(),
            "replay_scope": SCOPE, "covered_forks": ["prague", "osaka", "bpo1", "bpo2", "amsterdam"],
            "compiled_artifacts": before, "sources": source_snapshot, "claim_binding": claim_binding,
            "modules": reports, "elapsed_seconds": round(time.time() - started, 3),
            "complete_registry_refinement": True,
            "attestation_progress": PROGRESS, "constructor_progress_proved": False,
            "remaining_obligations": REMAINING,
            "boundary": "Exact registry refinement and accepted-call progress on the listed EVM forks. "
                        "Constructor success is conditional; transaction inclusion, RPC integrity and finality are not proved. "
                        "Pinned Lean, Mathlib and the EVM semantics remain trusted foundations."}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report", type=Path)
    mode.add_argument("--propose-claims", type=Path,
                      help="write a fresh manifest candidate for review; does not issue proof evidence")
    args = parser.parse_args()
    if args.propose_claims:
        if args.propose_claims.exists():
            parser.error("claim candidate already exists; choose a fresh review path")
        subprocess.run(["lake", "build"], cwd=ROOT, check=True, stdout=sys.stderr)
        report = checked_command(["--claims", TARGET, *CLAIMS])
        manifest = summarize_claims(report)
        with args.propose_claims.open("x") as stream:
            stream.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        print("Claim manifest candidate written for review; this is not proof evidence.")
        return
    if args.report.exists():
        parser.error("report already exists; use a fresh path to avoid stale evidence")
    report = check()
    with args.report.open("x") as stream:
        stream.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in
                      ("schema_version", "status", "runtime_sha256", "creation_sha256", "complete_registry_refinement")}, sort_keys=True))


if __name__ == "__main__":
    main()
