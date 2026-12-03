"""Agent-facing testnet deployment, local wallets and recoverable signed transactions."""
from __future__ import annotations

import time
from typing import Annotated, Literal

from eth_utils import to_checksum_address
from pydantic import Field

from . import evm, wallet
from .encoding import digest
from .profiles import ETHEREUM_PROFILES, PROVED_ETHEREUM_PROFILES
from .errors import DovetailError, require
from .ethereum_deploy import binding, check_contract, configuration
from .ethereum_rpc import RPC, SEPOLIA_RPC
from .identity import verify
from .models import Contract, Digest, Name, SignedRecord
from .voting import Certificate

Hash = Annotated[str, Field(pattern=r"^0x[0-9a-fA-F]{64}$")]
Address = Annotated[str, Field(pattern=r"^0x[0-9a-fA-F]{40}$")]


class Empty(Contract):
    pass


class EvmStartArgs(Contract):
    fork: Literal["prague", "osaka", "bpo1", "bpo2", "amsterdam"] | None = None


class ProjectArgs(Contract):
    project: Name


class ProbeArgs(Contract):
    fork: Literal["prague", "osaka", "bpo1", "bpo2", "amsterdam"] | None = None
    rpc_url: str = Field(default=SEPOLIA_RPC, max_length=2048)
    chain_id: Literal[31337, 11155111] = 11155111


class MineArgs(Contract):
    blocks: int = Field(default=1, ge=1, le=128)


class BindArgs(ProjectArgs):
    transaction_hash: Hash


class AttestArgs(ProjectArgs):
    context: Digest


class PlanArgs(ProjectArgs):
    plan_digest: Digest


class TransactionPlan(Contract):
    schema_version: Literal["dovetail-ethereum-plan-v1", "dovetail-ethereum-plan-v2"] = "dovetail-ethereum-plan-v1"
    action: Literal["deploy", "attest"]
    project: Name
    actor: Name
    spec_digest: Digest
    release_digest: Digest
    chain_id: Literal[31337, 11155111]
    genesis_hash: Hash | None = None
    fork: Literal["prague", "osaka", "bpo1", "bpo2", "amsterdam"] | None = None
    proof_artifact_digest: Digest | None = None
    sender: Address
    nonce: int = Field(ge=0, le=2**63 - 1)
    to: Address | None = None
    data: str = Field(pattern=r"^0x(?:[0-9a-f]{2})+$", max_length=65536)
    gas: int = Field(ge=21000, le=5_000_000)
    max_fee_per_gas: int = Field(ge=1, le=100_000_000_000)
    max_priority_fee_per_gas: int = Field(ge=0, le=100_000_000_000)
    context: Digest | None = None
    created_at: float
    expires_at: float


def install(service) -> None:
    def local_evm():
        require(service.local_control, "local_control_required", "Manage the disposable EVM through a local Dovetail session.")
        chain = evm.running(service.store.home)
        require(chain["state"] == "running", "evm_not_running", "Start the disposable local EVM through evm.start.")
        rpc = RPC(chain["rpc_url"], 31337)
        rpc.check_chain()
        return chain, rpc

    def probe(args: ProbeArgs):
        rpc = RPC(args.rpc_url, args.chain_id)
        result = rpc.probe()
        if args.fork is not None:
            from .ethereum_strict import check_fork
            result["fork_check"] = check_fork(rpc, args.fork)
        return result

    def create_wallet(_args):
        return wallet.create(service.store.home, service._actor())

    def show_wallet(_args):
        return wallet.public(service.store.home, service._actor())

    def start_evm(args):
        require(service.local_control, "local_control_required", "Manage the disposable EVM through a local Dovetail session.")
        service._actor()
        return evm.start(service.store.home, args.fork)

    def stop_evm(_args):
        require(service.local_control, "local_control_required", "Manage the disposable EVM through a local Dovetail session.")
        return evm.stop(service.store.home)

    def mine(args: MineArgs):
        _chain, rpc = local_evm()
        rpc.call("anvil_mine", [hex(args.blocks)])
        return rpc.probe()

    def fund(args: ProjectArgs):
        chain, rpc = local_evm()
        _row, spec = service._project(args.project)
        require(spec.profile in ETHEREUM_PROFILES and spec.parameters["chain_id"] == 31337
                and spec.parameters["rpc_url"] == chain["rpc_url"],
                "test_chain_required", "Development funding is restricted to this managed disposable chain.")
        for address in spec.parameters["accounts"].values():
            rpc.call("anvil_setBalance", [address, hex(10**19)])
        return {"chain_id": 31337, "funded": list(spec.parameters["accounts"].values()), "test_wei_per_account": str(10**19)}

    def expected_payload(project: str, action: str, context: str | None = None):
        row, spec, release, artifact_digest, artifact, rpc = configuration(service, project)
        account = wallet.public(service.store.home, service._actor())
        require(spec.parameters["accounts"][service._actor()] == account["address"], "wallet_roster_mismatch",
                "The local Ethereum account differs from this participant's approved address.")
        if action == "deploy":
            names = sorted(spec.parameters["accounts"])
            require(service._actor() == names[0], "deployment_coordinator", "The first identity in canonical roster order coordinates contract creation.",
                    coordinator=names[0])
            require(context is None, "plan_context_invalid", "Contract creation cannot carry an attestation context.")
            data = evm.creation_data(artifact, digest(spec), [spec.parameters["accounts"][name] for name in names], len(spec.parameters["choices"]))
            to = None
        else:
            from .voting_tools import session_node

            require(context is not None, "session_required", "Attestation needs a completed local ballot session.")
            _row, _spec, _release, _artifact, _rpc, anchor = binding(service, project)
            node = session_node(service, context)
            require(node.spec.project == project and node.session.anchor == anchor, "session_anchor_mismatch", "The certificate belongs to another contract or project.")
            status = node.status()
            require(status["certificate"] is not None, "certificate_missing", "Assemble and verify all three off-chain signatures before attesting on-chain.")
            certificate = Certificate.model_validate(status["certificate"])
            node.verify_certificate(certificate)
            data = evm.calldata("attest(bytes32,uint8)", ["bytes32", "uint8"],
                                [bytes.fromhex(digest(certificate.proposal)), certificate.proposal.winner])
            to = anchor["contract_address"]
        return row, spec, release, rpc, account, data, to, artifact_digest

    def make_plan(project: str, action: str, context: str | None = None):
        row, spec, _release, rpc, account, data, to, artifact_digest = expected_payload(project, action, context)
        rpc.check_chain()
        genesis = rpc.genesis()
        maximum = spec.parameters["max_gas"]
        fees = spec.parameters["max_fee_gwei"] * 10**9
        transaction = {"from": account["address"], "data": data, "value": "0x0"}
        if to:
            transaction["to"] = to
        estimate = int(rpc.call("eth_estimateGas", [transaction]), 16)
        gas = max(21000, (estimate * 12 + 9) // 10)
        strict = spec.profile in PROVED_ETHEREUM_PROFILES
        if strict and action == "attest":
            from .ethereum_strict import attestation_gas
            gas = max(gas, attestation_gas(data, spec.parameters["fork"]))
        require(gas <= maximum, "gas_budget_exceeded", "Estimated transaction gas exceeds the approved protocol budget.", estimate=gas, maximum=maximum)
        now = time.time()
        proof = {"schema_version": "dovetail-ethereum-plan-v2", "fork": spec.parameters["fork"],
                 "proof_artifact_digest": artifact_digest} if strict else {}
        value = TransactionPlan(**proof, action=action, project=project, actor=service._actor(), spec_digest=digest(spec),
                                release_digest=row["release_digest"], chain_id=rpc.chain_id, genesis_hash=genesis, sender=account["address"],
                                nonce=int(rpc.call("eth_getTransactionCount", [account["address"], "pending"]), 16),
                                to=to, data=data, gas=gas, max_fee_per_gas=fees,
                                max_priority_fee_per_gas=min(10**9, fees), context=context, created_at=now, expires_at=now + 600)
        identity = service.store.put(value)
        balance = int(rpc.call("eth_getBalance", [account["address"], "latest"]), 16)
        return {"plan_digest": identity, "plan": value.model_dump(mode="json"), "value_wei": "0",
                "maximum_testnet_fee_wei": str(gas * fees), "balance_wei": str(balance),
                "funding_sufficient": balance >= gas * fees,
                "next_actions": [{"tool": "ethereum.approve", "arguments": {"project": project, "plan_digest": identity}}]}

    def read_plan(args: PlanArgs):
        value = TransactionPlan.model_validate(service.store.get(args.plan_digest))
        require(value.project == args.project and value.actor == service._actor(), "plan_mismatch", "Transaction plan belongs to another project or identity.")
        row, spec, _release, rpc, account, data, to, artifact_digest = expected_payload(args.project, value.action, value.context)
        require(value.genesis_hash == rpc.genesis(), "chain_changed", "The chain was reset or changed after planning; inspect it and prepare a new plan.")
        require(value.spec_digest == row["spec_digest"] and value.release_digest == row["release_digest"]
                and value.chain_id == rpc.chain_id and value.sender == account["address"] and value.to == to and value.data == data,
                "transaction_scope_mismatch", "Transaction differs from the current approved protocol action.")
        require(value.gas <= spec.parameters["max_gas"] and value.max_fee_per_gas <= spec.parameters["max_fee_gwei"] * 10**9
                and value.max_priority_fee_per_gas <= value.max_fee_per_gas,
                "transaction_budget_exceeded", "Transaction exceeds approved gas or fee limits.")
        if spec.profile in PROVED_ETHEREUM_PROFILES:
            from .ethereum_strict import check_plan
            check_plan(spec, value, artifact_digest)
        return value, spec, rpc

    def approve(args: PlanArgs):
        value, _spec, _rpc = read_plan(args)
        require(time.time() < value.expires_at, "plan_expired", "Refresh this transaction plan before approval.")
        signature = service.keys.sign(service._actor(), "deployment", args.plan_digest, value.spec_digest)
        service.store.remember("ethereum-approval", args.plan_digest, service._actor(), signature)
        return {"approval": signature.model_dump(mode="json"), "next_actions": [
            {"tool": "ethereum.submit", "arguments": args.model_dump(mode="json")}]}

    def submit(args: PlanArgs):
        value, spec, rpc = read_plan(args)
        rpc.check_chain()
        signatures = service.store.records("ethereum-approval", args.plan_digest)
        require(len(signatures) == 1, "transaction_unapproved", "Approve this exact transaction plan before signing it.")
        verify(SignedRecord.model_validate(signatures[0]), purpose="deployment", subject=args.plan_digest,
               context=value.spec_digest, trusted_keys={service._actor(): service.keys.public(service._actor())["public_key"]})
        with service.store.transaction():
            existing = service.store.db.execute("SELECT * FROM ethereum_transactions WHERE plan_digest=?", (args.plan_digest,)).fetchone()
            if existing:
                signed_hex = service.store.get_bytes(existing["signed_digest"]).decode()
                identity = existing["transaction_hash"]
            else:
                require(time.time() < value.expires_at, "plan_expired", "Transaction plan expired before its first submission.")
                pending_nonce = int(rpc.call("eth_getTransactionCount", [value.sender, "pending"]), 16)
                require(pending_nonce == value.nonce, "nonce_changed", "Account nonce changed; prepare and approve a fresh plan.", expected=value.nonce, actual=pending_nonce)
                claimed = service.store.db.execute("SELECT plan_digest FROM ethereum_transactions WHERE chain_id=? AND genesis_hash IN (?, '') AND sender=? AND nonce=?",
                                                   (value.chain_id, value.genesis_hash, value.sender, value.nonce)).fetchone()
                require(claimed is None, "nonce_reserved", "Another approved transaction already reserved this nonce; inspect its status before proceeding.")
                balance = int(rpc.call("eth_getBalance", [value.sender, "latest"]), 16)
                require(balance >= value.gas * value.max_fee_per_gas, "testnet_funding_required", "The testnet account needs enough gas funding for the approved fee cap.",
                        address=value.sender, balance_wei=str(balance), required_wei=str(value.gas * value.max_fee_per_gas))
                transaction = {"chainId": value.chain_id, "nonce": value.nonce, "gas": value.gas,
                               "maxFeePerGas": value.max_fee_per_gas, "maxPriorityFeePerGas": value.max_priority_fee_per_gas,
                               "value": 0, "data": value.data}
                if value.to:
                    transaction["to"] = to_checksum_address(value.to)
                signed = wallet.account(service.store.home, service._actor()).sign_transaction(transaction)
                identity = "0x" + bytes(signed.hash).hex()
                signed_hex = "0x" + bytes(signed.raw_transaction).hex()
                artifact = service.store.put_bytes(signed_hex.encode())
                service.store.db.execute("INSERT INTO ethereum_transactions VALUES(?,?,?,?,?,?,?,?,?,?)",
                                          (args.plan_digest, args.project, service._actor(), value.chain_id, value.sender,
                                           value.nonce, identity, artifact, time.time(), value.genesis_hash))
        status = rpc.receipt(identity, spec.parameters["confirmations"])
        if status["state"] == "pending":
            try:
                returned = rpc.call("eth_sendRawTransaction", [signed_hex])
                require(returned == identity, "transaction_hash_mismatch", "RPC returned an unexpected transaction hash.")
            except DovetailError as error:
                return {"plan_digest": args.plan_digest, "transaction_hash": identity, "state": "submission_uncertain",
                        "error": error.payload(), "next_actions": [{"tool": "ethereum.transaction", "arguments": args.model_dump(mode="json")} ]}
        return {"plan_digest": args.plan_digest, **rpc.receipt(identity, spec.parameters["confirmations"])}

    def transaction(args: PlanArgs):
        _row, spec = service._project(args.project)
        value = service.store.db.execute("SELECT * FROM ethereum_transactions WHERE plan_digest=? AND project=? AND actor=?",
                                         (args.plan_digest, args.project, service._actor())).fetchone()
        require(value is not None, "transaction_missing", "This node has not signed a transaction for this plan.")
        plan = TransactionPlan.model_validate(service.store.get(args.plan_digest))
        require(spec.profile in ETHEREUM_PROFILES and value["chain_id"] == spec.parameters["chain_id"],
                "chain_mismatch", "Current project belongs to a different chain; inspect its original revision.")
        rpc = RPC(spec.parameters["rpc_url"], value["chain_id"])
        require(plan.genesis_hash is None or plan.genesis_hash == rpc.genesis(), "chain_changed", "This transaction belongs to another chain instance.")
        return {"plan_digest": args.plan_digest, "action": plan.action,
                **rpc.receipt(value["transaction_hash"], spec.parameters["confirmations"])}

    def bind(args: BindArgs):
        row, spec, _release, artifact_digest, artifact, rpc = configuration(service, args.project)
        anchor = check_contract(rpc, spec, artifact, args.transaction_hash)
        identity = service.store.put(anchor)
        with service.store.transaction():
            old = service.store.db.execute("SELECT anchor_digest FROM ethereum_contracts WHERE project=? AND actor=? AND spec_digest=? AND candidate_digest=?",
                                           (args.project, service._actor(), row["spec_digest"], row["candidate_digest"])).fetchone()
            require(old is None or old[0] == identity, "contract_binding_conflict", "This candidate is already bound to another contract; review a new protocol revision before replacing it.")
            service.store.db.execute("INSERT OR IGNORE INTO ethereum_contracts VALUES(?,?,?,?,?,?,?,?)",
                                      (args.project, service._actor(), row["spec_digest"], row["candidate_digest"], anchor["contract_address"],
                                       args.transaction_hash, artifact_digest, identity))
        return {"anchor": anchor, "independently_checked": True, "next_actions": [
            {"tool": "voting.open", "arguments": {"project": args.project, "session": "ballot", "anchor": anchor}}]}

    def status(args: ProjectArgs):
        _row, spec, _release, _artifact, rpc, anchor = binding(service, args.project)
        block = rpc.call("eth_getBlockByNumber", ["latest", False])
        address = anchor["contract_address"]
        result = {"anchor": anchor, "block_hash": block["hash"], "block_number": int(block["number"], 16),
                  "finalized": evm.view(rpc, address, "finalized()", "bool", block["number"]),
                  "result_root": "0x" + evm.view(rpc, address, "resultRoot()", "bytes32", block["number"]).hex(),
                  "winning_choice": evm.view(rpc, address, "winningChoice()", "uint8", block["number"]),
                  "signed": [evm.view(rpc, address, f"signed{i}()", "bool", block["number"]) for i in range(3)],
                  "required_confirmations": spec.parameters["confirmations"],
                  "boundary": "Contract finalization is unanimity in this block; it is distinct from Ethereum consensus finality."}
        require(rpc.call("eth_getBlockByNumber", [block["number"], False])["hash"] == block["hash"],
                "chain_reorganized", "Chain changed while reading contract status; retry.")
        return result

    for name, arguments, handler, summary, read_only in [
        ("wallet.create", Empty, create_wallet, "Create this participant's local testnet signing account; return only its address.", False),
        ("wallet.show", Empty, show_wallet, "Read this participant's public Ethereum address and opaque key reference.", True),
        ("chain.probe", ProbeArgs, probe, "Check testnet identity and its current block; optionally require a covered execution fork without signing or spending gas.", True),
        ("evm.start", EvmStartArgs, start_evm, "Start the pinned disposable local EVM, bound to loopback with no unlocked accounts.", False),
        ("evm.stop", Empty, stop_evm, "Stop and discard this local test chain; node keys and protocol locks are retained.", False),
        ("evm.mine", MineArgs, mine, "Advance only this locally managed test chain for confirmation tests.", False),
        ("evm.fund", ProjectArgs, fund, "Give the approved roster disposable local test funds; never calls a public-chain faucet.", False),
        ("ethereum.plan-deploy", ProjectArgs, lambda a: make_plan(a.project, "deploy"), "Prepare a zero-value contract deployment with exact bytecode, nonce and fee caps.", False),
        ("ethereum.plan-attest", AttestArgs, lambda a: make_plan(a.project, "attest", a.context), "Plan an on-chain attestation only after independently checking the complete local certificate.", False),
        ("ethereum.approve", PlanArgs, approve, "Approve this exact testnet transaction plan under the agreed gas and fee budget.", False),
        ("ethereum.submit", PlanArgs, submit, "Persist the signed transaction before broadcast; retries reuse the same nonce and signed bytes.", False),
        ("ethereum.transaction", PlanArgs, transaction, "Reconcile a pending, reverted, reorganized or confirmed transaction by its exact hash.", True),
        ("ethereum.bind", BindArgs, bind, "Independently check deployment receipt, bytecode, constructor data and roster before binding a contract.", False),
        ("ethereum.status", ProjectArgs, status, "Read independently checked contract identity and block-scoped unanimity state.", True),
    ]:
        service.register(name, arguments, handler, summary, read_only)
