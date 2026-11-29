"""Chain identity, receipt confirmation and wallet boundaries without a live RPC."""
from __future__ import annotations

import pytest
import os

from pxc.dovetail import wallet
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.ethereum_rpc import RPC, endpoint
from pxc.dovetail.identity import KeyStore
from pxc.dovetail.profiles import EthereumParameters


def test_rpc_endpoints_and_chains_exclude_mainnet_and_remote_plaintext():
    for url in ("http://example.com", "https://user:password@example.com", "file:///tmp/rpc", "https://example.com/#token"):
        with pytest.raises(DovetailError):
            endpoint(url)
    assert endpoint("http://127.0.0.1:8545")
    assert endpoint("https://ethereum-sepolia-rpc.publicnode.com")
    with pytest.raises(DovetailError, match="Only local"):
        RPC("https://example.com", 1)


def test_receipts_distinguish_pending_confirming_reverted_and_reorged(monkeypatch):
    rpc = RPC("http://127.0.0.1:8545", 31337)
    tx = "0x" + "ab" * 32
    block_hash = "0x" + "cd" * 32
    values = {"eth_chainId": hex(31337), "eth_getTransactionReceipt": None,
              "eth_getBlockByNumber": {"hash": block_hash}, "eth_blockNumber": "0x10"}
    monkeypatch.setattr(rpc, "call", lambda method, parameters=None: values[method])
    assert rpc.receipt(tx, 2)["state"] == "pending"
    receipt = {"transactionHash": tx, "blockNumber": "0x10", "blockHash": block_hash, "status": "0x1"}
    values["eth_getTransactionReceipt"] = receipt
    assert rpc.receipt(tx, 2)["state"] == "confirming"
    values["eth_blockNumber"] = "0x11"
    assert rpc.receipt(tx, 2)["state"] == "confirmed"
    receipt["status"] = "0x0"
    assert rpc.receipt(tx, 2)["state"] == "reverted"
    values["eth_getBlockByNumber"] = {"hash": "0x" + "ef" * 32}
    assert rpc.receipt(tx, 2)["state"] == "reorged"
    receipt["transactionHash"] = "0x" + "00" * 32
    with pytest.raises(DovetailError, match="another transaction"):
        rpc.receipt(tx, 2)
    values["eth_chainId"] = "0x1"
    with pytest.raises(DovetailError, match="different chain"):
        rpc.receipt(tx, 2)


def test_wallet_public_interface_and_approved_accounts(tmp_path):
    home = tmp_path / "node"
    home.mkdir(mode=0o700)
    KeyStore(home).create("alice")
    public = wallet.create(home, "alice")
    assert public == wallet.public(home, "alice")
    assert wallet.account(home, "alice").address == public["address"]
    assert set(public) == {"identity", "address", "key_ref", "usage"}
    with pytest.raises(DovetailError):
        wallet.create(home, "alice")
    parameters = EthereumParameters(accounts={"alice": public["address"].lower()})
    assert parameters.accounts["alice"] == public["address"]
    with pytest.raises(ValueError, match="distinct"):
        EthereumParameters(accounts={"alice": public["address"], "bob": public["address"]})


@pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="requires pinned local EVM")
def test_concurrent_local_evm_start_owns_one_process_and_stops_before_restart(tmp_path):
    from concurrent.futures import ThreadPoolExecutor
    from pxc.dovetail import evm

    home = tmp_path / "evm"
    home.mkdir(mode=0o700)
    try:
        with ThreadPoolExecutor(2) as pool:
            states = list(pool.map(lambda _: evm.start(home), range(2)))
        assert states[0]["pid"] == states[1]["pid"]
        assert RPC(states[0]["rpc_url"], 31337).genesis().startswith("0x")
        assert evm.stop(home)["state"] == "stopped"
        assert evm.start(home)["pid"] != states[0]["pid"]
    finally:
        evm.stop(home)
