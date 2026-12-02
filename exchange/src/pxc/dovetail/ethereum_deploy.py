"""Independent checks connecting a confirmed contract, a release and a local certificate."""
from __future__ import annotations

from eth_utils import keccak, to_checksum_address

from .deployment import checked_release
from .encoding import digest
from .profiles import ETHEREUM_PROFILES, PROVED_ETHEREUM_PROFILES
from .errors import require
from .ethereum_rpc import RPC
from .evm import creation_data, view
from .models import VerificationReceipt


def configuration(service, project: str, release_digest: str | None = None):
    row, spec = service._project(project)
    require(spec.profile in ETHEREUM_PROFILES, "profile_mismatch", "This operation needs the Ethereum ballot profile.")
    identity = release_digest or row["release_digest"]
    require(identity is not None, "release_missing", "Independently verify and build this node's release first.")
    release, spec = checked_release(service, project, identity)
    receipt = VerificationReceipt.model_validate(service.store.get(release.receipt_digest))
    strict = spec.profile in PROVED_ETHEREUM_PROFILES
    artifact_digest = receipt.axes["evm-refinement" if strict else "solidity"].artifact
    require(artifact_digest is not None, "ethereum_evidence_missing", "This release lacks its required contract verifier artifact.")
    artifact = service.store.get(artifact_digest)
    rpc = RPC(spec.parameters["rpc_url"], spec.parameters["chain_id"])
    if strict:
        from .ethereum_strict import check_artifact, check_fork
        check_artifact(service.repository_for(spec), service.store, artifact)
        check_fork(rpc, spec.parameters["fork"])
        require(int(digest(spec), 16) != 0, "ethereum_configuration_invalid", "The contract requires a nonzero specification digest.")
    return row, spec, release, artifact_digest, artifact, rpc


def check_contract(rpc: RPC, spec, artifact: dict, transaction_hash: str) -> dict:
    strict = spec.profile in PROVED_ETHEREUM_PROFILES
    if strict:
        from .ethereum_strict import check_fork
        check_fork(rpc, spec.parameters["fork"])
    status = rpc.receipt(transaction_hash, spec.parameters["confirmations"])
    require(status["state"] == "confirmed", "contract_unconfirmed", "Contract deployment needs a successful canonical receipt at the approved confirmation depth.",
            state=status["state"], confirmations=status["confirmations"], required=spec.parameters["confirmations"])
    receipt = status["receipt"]
    require(receipt.get("contractAddress") is not None and receipt.get("to") is None,
            "deployment_receipt_invalid", "Expected a contract-creation receipt.")
    address = to_checksum_address(receipt["contractAddress"])
    if strict:
        require(receipt.get("logs") == [], "deployment_receipt_invalid", "The proved constructor emits no committed logs.")
        require(int(address, 16) > 65535, "contract_address_unsupported", "The proved message boundary excludes precompile addresses.")
    accounts = [spec.parameters["accounts"][name] for name in sorted(spec.parameters["accounts"])]
    transaction = rpc.call("eth_getTransactionByHash", [transaction_hash])
    require(transaction and transaction["from"].lower() == accounts[0].lower()
            and transaction.get("to") is None and int(transaction["value"], 16) == 0
            and transaction["input"].lower() == creation_data(artifact, digest(spec), accounts, len(spec.parameters["choices"])).lower(),
            "deployment_transaction_mismatch", "Deployment sender or constructor input differs from the approved specification.")
    if strict:
        require(transaction.get("type") == "0x2" and not transaction.get("authorizationList")
                and not transaction.get("accessList"), "deployment_transaction_mismatch",
                "Strict deployment requires the approved type-2 transaction without authorization or access lists.")
    block = receipt["blockNumber"]
    code = rpc.call("eth_getCode", [address, block])
    require(code == artifact["runtime_bytecode"] and "0x" + keccak(bytes.fromhex(code[2:])).hex() == artifact["runtime_code_hash"],
            "contract_code_mismatch", "Deployed contract bytecode differs from the locally verified Solidity artifact.")
    require(view(rpc, address, "specification()", "bytes32", block).hex() == digest(spec),
            "contract_specification_mismatch", "Contract is bound to another specification.")
    for index, account in enumerate(accounts):
        require(view(rpc, address, f"participant{index}()", "address", block).lower() == account.lower(),
                "contract_roster_mismatch", "Contract membership differs from the independently authenticated roster.")
    require(view(rpc, address, "choiceCount()", "uint8", block) == len(spec.parameters["choices"]),
            "contract_choices_mismatch", "Contract choice count differs from the specification.")
    block_header = rpc.call("eth_getBlockByNumber", [block, False])
    require(block_header["hash"] == receipt["blockHash"],
            "chain_reorganized", "Deployment block changed while checking contract state; retry verification.")
    if strict:
        if rpc.chain_id == 11155111:
            from .sepolia import check_block
            check_block(block_header, spec.parameters["fork"])
        check_fork(rpc, spec.parameters["fork"])
        require(rpc.call("eth_getCode", [address, "latest"]) == artifact["runtime_bytecode"],
                "contract_code_mismatch", "Current contract code differs from the proved runtime.")
    return {**({"fork": spec.parameters["fork"], "claim_manifest_sha256": artifact["claim_binding"]["manifest_sha256"]} if strict else {}),
            "chain_id": rpc.chain_id, "contract_address": address, "deployment_transaction": transaction_hash,
            "runtime_code_hash": artifact["runtime_code_hash"], "genesis_hash": rpc.genesis()}


def binding(service, project: str):
    row, spec, release, _artifact_digest, artifact, rpc = configuration(service, project)
    saved = service.store.db.execute("SELECT * FROM ethereum_contracts WHERE project=? AND actor=? AND spec_digest=? AND candidate_digest=?",
                                     (project, service._actor(), row["spec_digest"], row["candidate_digest"])).fetchone()
    require(saved is not None, "contract_unbound", "Independently bind the confirmed deployment through ethereum.bind before voting.")
    anchor = check_contract(rpc, spec, artifact, saved["transaction_hash"])
    require(digest(anchor) == saved["anchor_digest"], "chain_changed", "The bound contract's chain or identity changed.")
    return row, spec, release, artifact, rpc, anchor
