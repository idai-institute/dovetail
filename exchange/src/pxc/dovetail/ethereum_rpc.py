"""Bounded Ethereum JSON-RPC with explicit chain identity and confirmation checks."""
from __future__ import annotations

import ipaddress
import secrets
import re
from typing import Any
from urllib.parse import urlsplit

import httpx2

from .encoding import canonical, decode
from .errors import DovetailError, require

SEPOLIA_RPC = "https://ethereum-sepolia-rpc.publicnode.com"
SUPPORTED_CHAINS = {31337, 11155111}


def endpoint(url: str) -> str:
    parsed = urlsplit(url)
    try:
        loopback = parsed.hostname == "localhost" or ipaddress.ip_address(parsed.hostname or "").is_loopback
    except ValueError:
        loopback = False
    require(parsed.hostname and parsed.username is None and parsed.password is None and not parsed.fragment
            and (parsed.scheme == "https" or (parsed.scheme == "http" and loopback)),
            "rpc_url_invalid", "Use HTTPS for a remote RPC or HTTP on a loopback address; do not embed credentials.")
    return url


class RPC:
    def __init__(self, url: str, chain_id: int):
        require(chain_id in SUPPORTED_CHAINS, "chain_unsupported", "Only local chain 31337 and Ethereum Sepolia 11155111 are supported.")
        self.url, self.chain_id = endpoint(url), chain_id

    def call(self, method: str, parameters: list[Any] | None = None) -> Any:
        identity = secrets.token_hex(8)
        request = {"jsonrpc": "2.0", "id": identity, "method": method, "params": parameters or []}
        try:
            with httpx2.Client(timeout=15, follow_redirects=False, trust_env=False) as client:
                with client.stream("POST", self.url, content=canonical(request), headers={"Content-Type": "application/json"}) as response:
                    require(response.status_code == 200, "rpc_unavailable", "RPC rejected the request.", status=response.status_code)
                    content = bytearray()
                    for chunk in response.iter_bytes():
                        content.extend(chunk)
                        require(len(content) <= 2_097_152, "rpc_output_limit", "RPC response exceeds 2 MiB.")
            result = decode(bytes(content))
            require(isinstance(result, dict) and result.get("jsonrpc") == "2.0" and result.get("id") == identity,
                    "rpc_response_invalid", "RPC returned an invalid response envelope.")
            if "error" in result:
                error = result["error"]
                raise DovetailError("rpc_rejected", "RPC rejected the operation.",
                                    details={"method": method, "rpc_code": error.get("code") if isinstance(error, dict) else None})
            require("result" in result, "rpc_response_invalid", "RPC response omitted its result.")
            return result["result"]
        except httpx2.HTTPError as error:
            raise DovetailError("rpc_unavailable", "RPC connection failed or timed out.", retryable=True) from error

    def check_chain(self) -> None:
        require(self.call("eth_chainId") == hex(self.chain_id), "chain_mismatch", "RPC is connected to a different chain.",
                expected_chain_id=self.chain_id)

    def genesis(self) -> str:
        value = self.call("eth_getBlockByNumber", ["0x0", False])
        require(isinstance(value, dict) and isinstance(value.get("hash"), str)
                and re.fullmatch(r"0x[0-9a-fA-F]{64}", value["hash"]),
                "rpc_response_invalid", "RPC did not return a valid genesis block identity.")
        return value["hash"].lower()

    def probe(self) -> dict:
        self.check_chain()
        block = self.call("eth_getBlockByNumber", ["latest", False])
        require(isinstance(block, dict) and "number" in block and "hash" in block, "rpc_response_invalid", "RPC did not return a current block.")
        return {"chain_id": self.chain_id, "rpc_url": self.url, "block_number": int(block["number"], 16),
                "block_hash": block["hash"], "timestamp": int(block["timestamp"], 16),
                "boundary": "RPC-reported chain data is trusted under the accepted RPC-integrity assumption; no light-client proof is claimed."}

    def receipt(self, transaction: str, confirmations: int) -> dict:
        self.check_chain()
        receipt = self.call("eth_getTransactionReceipt", [transaction])
        if receipt is None:
            return {"transaction_hash": transaction, "state": "pending", "confirmations": 0}
        require(receipt.get("transactionHash", "").lower() == transaction.lower(), "receipt_mismatch", "RPC returned another transaction's receipt.")
        block = self.call("eth_getBlockByNumber", [receipt["blockNumber"], False])
        if not block or block["hash"] != receipt["blockHash"]:
            return {"transaction_hash": transaction, "state": "reorged", "confirmations": 0}
        depth = int(self.call("eth_blockNumber"), 16) - int(receipt["blockNumber"], 16) + 1
        return {"transaction_hash": transaction, "state": "reverted" if receipt["status"] != "0x1" else
                "confirmed" if depth >= confirmations else "confirming", "confirmations": max(0, depth),
                "required_confirmations": confirmations, "receipt": receipt}
