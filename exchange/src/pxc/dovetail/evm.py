"""A private, locally managed EVM for repeatable deployment and adversarial contract checks."""
from __future__ import annotations

import os
import fcntl
import select
import signal
import socket
import subprocess
import time
from urllib.parse import urlparse
from pathlib import Path

from eth_abi import decode as abi_decode
from eth_abi import encode as abi_encode
from eth_utils import keccak, to_checksum_address

from .encoding import canonical, decode
from .errors import DovetailError, require
from .ethereum_rpc import RPC
from .node import process_identity
from .store import atomic_write
from .toolchain import resolve


def calldata(signature: str, types: list[str] | None = None, arguments: list | None = None) -> str:
    return "0x" + (keccak(text=signature)[:4] + abi_encode(types or [], arguments or [])).hex()


def view(rpc: RPC, address: str, signature: str, result_type: str, block: str = "latest"):
    encoded = rpc.call("eth_call", [{"to": address, "data": calldata(signature)}, block])
    require(isinstance(encoded, str) and encoded.startswith("0x"), "contract_response_invalid", "Contract returned malformed ABI data.")
    try:
        return abi_decode([result_type], bytes.fromhex(encoded[2:]))[0]
    except (ValueError, TypeError) as error:
        raise DovetailError("contract_response_invalid", "Contract returned invalid ABI data.") from error


def creation_data(artifact: dict, specification: str, accounts: list[str], choices: int) -> str:
    arguments = abi_encode(["bytes32", "address", "address", "address", "uint8"],
                           [bytes.fromhex(specification), *accounts, choices])
    return artifact["creation_bytecode"] + arguments.hex()


def running(home: Path) -> dict:
    path = home / "evm.json"
    require(not path.is_symlink(), "unsafe_home", "EVM state cannot be a symbolic link.")
    if not path.exists():
        return {"state": "stopped"}
    value = decode(path.read_bytes())
    actual = process_identity(value["pid"])
    return {**value, "state": "running" if actual and actual == value["process"] else "stopped"}


def start(home: Path, fork: str | None = None, *, persistent: bool = False) -> dict:
    descriptor = os.open(home / "evm.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return _start(home, fork, persistent=persistent)


def _start(home: Path, fork: str | None = None, *, persistent: bool = False) -> dict:
    from .ethereum_proof import FORKS
    from .ethereum_strict import check_fork

    require(fork is None or fork in FORKS, "evm_fork_unsupported", "Select an EVM fork covered by the installed proofs.")
    previous = running(home)
    require(not previous.get("pid") or previous.get("persistent", False) == persistent,
            "evm_configuration_mismatch", "Reuse the EVM's original persistence setting.")
    if previous["state"] == "running":
        if fork:
            check_fork(RPC(previous["rpc_url"], 31337), fork)
        return {**previous, **({"fork": fork} if fork else {})}
    executable = resolve("anvil")
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", urlparse(previous["rpc_url"]).port if persistent and previous.get("rpc_url") else 0))
        port = sock.getsockname()[1]
    command = [str(executable), "--host", "127.0.0.1", "--port", str(port), "--chain-id", "31337",
               "--accounts", "0", "--threads", "1", "--silent"]
    if fork:
        command += ["--hardfork", fork]
    if persistent:
        state = home / "evm-state.json"
        require(not state.is_symlink() and (not state.exists() or state.is_file()), "unsafe_home", "EVM snapshots must be regular files.")
        command += ["--state", str(state), "--state-interval", "5", "--preserve-historical-states"]
    process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL, start_new_session=True)
    value = {"pid": process.pid, "process": process_identity(process.pid), "chain_id": 31337,
             "rpc_url": f"http://127.0.0.1:{port}", "state": "running", "persistent": persistent, **({"fork": fork} if fork else {})}
    atomic_write(home / "evm.json", canonical(value))
    rpc = RPC(value["rpc_url"], 31337)
    for _ in range(100):
        require(process.poll() is None, "evm_start_failed", "The pinned local EVM exited during startup.")
        try:
            rpc.check_chain()
            if fork:
                check_fork(rpc, fork)
            return {**value, "boundary": "Local test funds have no value. " +
                    ("Chain state is retained across graceful stops." if persistent else "This disposable chain resets when stopped.")}
        except DovetailError:
            time.sleep(0.05)
    _stop(home)
    raise DovetailError("evm_start_timeout", "The local EVM did not become available within five seconds.")


def stop(home: Path) -> dict:
    descriptor = os.open(home / "evm.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return _stop(home)


def _stop(home: Path) -> dict:
    value = running(home)
    if value["state"] == "running":
        descriptor = os.pidfd_open(value["pid"])
        try:
            require(process_identity(value["pid"]) == value["process"], "evm_process_changed", "Local EVM process changed before shutdown.")
            signal.pidfd_send_signal(descriptor, signal.SIGTERM)
            stopped = bool(select.select([descriptor], [], [], 5)[0])
        finally:
            os.close(descriptor)
    else:
        stopped = True
    return {"state": "stopped" if stopped else "stopping"}


def send_local(rpc: RPC, account, data: str, address: str | None = None, *, gas: int = 2_000_000) -> str:
    rpc.check_chain()
    require(rpc.chain_id == 31337, "test_chain_required", "Regression transactions can only run on the disposable local EVM.")
    transaction = {"chainId": 31337, "nonce": int(rpc.call("eth_getTransactionCount", [account.address, "pending"]), 16),
                   "gas": gas, "gasPrice": int(rpc.call("eth_gasPrice"), 16), "value": 0, "data": data}
    if address:
        transaction["to"] = to_checksum_address(address)
    signed = account.sign_transaction(transaction)
    identity = "0x" + bytes(signed.hash).hex()
    require(rpc.call("eth_sendRawTransaction", ["0x" + bytes(signed.raw_transaction).hex()]) == identity,
            "transaction_hash_mismatch", "RPC returned an unexpected transaction hash.")
    return identity


def regression_tests(store, workspace: Path, artifact: dict, *, fork: str | None = None) -> dict:
    from eth_account import Account

    workspace.mkdir(mode=0o700, parents=True, exist_ok=True)
    chain = start(workspace, fork)
    rpc = RPC(chain["rpc_url"], 31337)
    accounts = [Account.create() for _ in range(4)]
    try:
        for account in accounts:
            rpc.call("anvil_setBalance", [account.address, hex(10**19)])
        creation = creation_data(artifact, "a" * 64, [account.address for account in accounts[:3]], 3)
        deployment = send_local(rpc, accounts[0], creation, gas=5_000_000 if fork == "amsterdam" else 2_000_000)
        receipt = rpc.receipt(deployment, 1)
        require(receipt["state"] == "confirmed", "evm_test_failed", "Contract deployment did not succeed on the local EVM.")
        address = receipt["receipt"]["contractAddress"]
        require(receipt["receipt"]["logs"] == [], "evm_test_failed", "Constructor emitted unexpected logs.")

        def logs(transaction, events):
            actual = rpc.receipt(transaction, 1)["receipt"]["logs"]
            observed = [{"address": log["address"].lower(), "topics": log["topics"], "data": log["data"]} for log in actual]
            expected = [{"address": address.lower(), "topics": topics, "data": "0x" + abi_encode(["uint8"], [2]).hex()}
                        for topics in events]
            require(observed == expected, "evm_test_failed", "Committed event address, topics, data or order differs from the ballot model.")

        attested = "0x" + keccak(text="Attested(address,bytes32,uint8)").hex()
        finalized = "0x" + keccak(text="Finalized(bytes32,uint8)").hex()
        root_topic = "0x" + "b" * 64

        def accepted_logs(account, first_finalization=False):
            result = [[attested, "0x" + abi_encode(["address"], [account.address]).hex(), root_topic]]
            return result + ([[finalized, root_topic]] if first_finalization else [])
        code = rpc.call("eth_getCode", [address, "latest"])
        require(code == artifact["runtime_bytecode"], "evm_code_mismatch", "Deployed runtime differs from the pinned compiler artifact.")
        root = bytes.fromhex("b" * 64)
        valid = calldata("attest(bytes32,uint8)", ["bytes32", "uint8"], [root, 2])
        from .ethereum_strict import attestation_gas
        gas = attestation_gas(valid, fork) if fork else 2_000_000
        stranger = send_local(rpc, accounts[3], valid, address)
        require(rpc.receipt(stranger, 1)["state"] == "reverted", "evm_test_failed", "An unregistered account was allowed to attest.")
        logs(stranger, [])
        for rejected in [calldata("attest(bytes32,uint8)", ["bytes32", "uint8"], [bytes(32), 2]),
                         calldata("attest(bytes32,uint8)", ["bytes32", "uint8"], [root, 3]), valid[:10]]:
            transaction = send_local(rpc, accounts[0], rejected, address)
            require(rpc.receipt(transaction, 1)["state"] == "reverted", "evm_test_failed", "Malformed attestation was accepted.")
            logs(transaction, [])
        hashes = []
        for index, account in enumerate(accounts[:3]):
            transaction = send_local(rpc, account, valid, address, gas=gas)
            require(rpc.receipt(transaction, 1)["state"] == "confirmed", "evm_test_failed", "Registered attestation failed.")
            require(view(rpc, address, "finalized()", "bool") == (index == 2),
                    "evm_test_failed", "Contract finalized without all three participants.")
            logs(transaction, accepted_logs(account, index == 2))
            hashes.append(transaction)
        conflicting = calldata("attest(bytes32,uint8)", ["bytes32", "uint8"], [bytes.fromhex("c" * 64), 0])
        changed = send_local(rpc, accounts[0], conflicting, address)
        require(rpc.receipt(changed, 1)["state"] == "reverted", "evm_test_failed", "A finalized result was replaced.")
        logs(changed, [])
        require(view(rpc, address, "resultRoot()", "bytes32") == root
                and view(rpc, address, "winningChoice()", "uint8") == 2,
                "evm_test_failed", "Finalized contract state differs from the attested result.")
        duplicate = send_local(rpc, accounts[0], valid, address, gas=gas)
        require(rpc.receipt(duplicate, 1)["state"] == "confirmed", "evm_test_failed", "Idempotent repeated attestation failed.")
        logs(duplicate, accepted_logs(accounts[0]))
        return {"chain_id": 31337, "fork": fork, "attestation_gas": gas, "deployment_transaction": deployment, "contract_address": address,
                "runtime_code_hash": artifact["runtime_code_hash"], "attestations": hashes,
                "cases": ["exact-runtime", "unregistered-signer-rejected", "withholding-blocks-finalization",
                          "three-independent-signers", "immutable-final-result", "idempotent-attestation",
                          "constructor-log-silence", "invalid-attestation-rejected", "exact-committed-events", "failed-transaction-log-silence"]
                         + (["proved-attestation-gas-budget"] if fork else []),
                "receipt_artifact": store.put(receipt), "boundary": "Disposable local EVM tests; this is not a live Sepolia deployment."}
    finally:
        stop(workspace)
