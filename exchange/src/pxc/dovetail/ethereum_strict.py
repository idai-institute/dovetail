"""Release and transaction gates for the exact, proof-checked Ethereum ballot."""
from __future__ import annotations

from eth_utils import keccak

from .encoding import decode, digest
from .errors import require


def inputs(repository):
    root = repository / "ethereum/artifacts"
    return (bytes.fromhex((root / "runtime.hex").read_text().strip()),
            bytes.fromhex((root / "creation.hex").read_text().strip()),
            decode((root / "claims.json").read_bytes()))


def artifact(repository, report):
    from .ethereum_proof import check_report

    runtime, creation, claims = inputs(repository)
    check_report(report, runtime, creation, claims)
    return {"schema_version": "dovetail-ethereum-refinement-artifact-v1",
            "report_digest": digest(report), "creation_bytecode": "0x" + creation.hex(),
            "runtime_bytecode": "0x" + runtime.hex(), "runtime_code_hash": "0x" + keccak(runtime).hex(),
            "covered_forks": report["covered_forks"], "attestation_progress": report["attestation_progress"],
            "claim_binding": report["claim_binding"]}


def check_artifact(repository, store, value):
    require(isinstance(value, dict) and isinstance(value.get("report_digest"), str),
            "ethereum_evidence_invalid", "The strict release requires its independent bytecode proof report.")
    expected = artifact(repository, store.get(value["report_digest"]))
    require(value == expected, "ethereum_evidence_invalid",
            "Release bytecode or proof scope differs from the installed, independently checked target.")


def check_fork(rpc, expected: str) -> dict:
    from .ethereum_proof import FORKS

    require(expected in FORKS, "evm_fork_unsupported", "This EVM fork has no installed bytecode refinement proof.")
    rpc.check_chain()
    if rpc.chain_id == 11155111:
        from .sepolia import check
        return check(rpc, expected)
    require(rpc.chain_id == 31337, "chain_unsupported", "Use local Ethereum or Sepolia for strict deployment.")
    info = rpc.call("anvil_nodeInfo")
    require(isinstance(info, dict) and info.get("network") == "ethereum"
            and isinstance(info.get("environment"), dict) and info["environment"].get("chainId") == 31337
            and isinstance(info.get("forkConfig"), dict) and "forkUrl" in info["forkConfig"]
            and info["forkConfig"]["forkUrl"] is None,
            "evm_configuration_unsupported", "Use a fresh local Ethereum EVM with fixed rules and no upstream state fork.")
    actual = str(info.get("hardFork", "")).lower()
    require(actual == expected, "evm_fork_mismatch", "The running EVM fork differs from the approved specification.",
            expected=expected, actual=actual)
    return {"fork": actual, "chain_id": rpc.chain_id}


def attestation_gas(data: str, fork: str) -> int:
    from .ethereum_proof import FORKS, PROGRESS

    require(fork in FORKS, "evm_fork_unsupported", "Gas budgeting requires a covered EVM fork.")
    payload = bytes.fromhex(data.removeprefix("0x"))
    require(len(payload) <= PROGRESS["max_calldata_bytes"], "calldata_budget_exceeded",
            "Calldata exceeds the proved progress theorem's size bound.")
    tokens = sum(1 if byte == 0 else 4 for byte in payload)
    if fork == "amsterdam":
        return max(15000 + 4 * tokens + PROGRESS["frame_gas"], 15000 + 64 * len(payload))
    return max(21000 + 4 * tokens + PROGRESS["frame_gas"], 21000 + 10 * tokens)


def check_plan(spec, plan, proof_digest: str) -> None:
    require(plan.schema_version == "dovetail-ethereum-plan-v2" and plan.fork == spec.parameters["fork"]
            and plan.proof_artifact_digest == proof_digest,
            "transaction_proof_mismatch", "The transaction plan must bind this release's proof artifact and approved EVM fork.")
    if plan.action == "attest":
        require(plan.gas >= attestation_gas(plan.data, spec.parameters["fork"]), "transaction_gas_insufficient",
                "Attestation gas must cover the proved frame budget plus transaction intrinsic gas and calldata floor.")
