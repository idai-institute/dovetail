"""Sepolia identity and current fork-schedule checks for the strict deployment profile."""
from __future__ import annotations

import time

import httpx2

from .encoding import decode, digest
from .errors import DovetailError, require

GENESIS = "0x25a5cc106eea7138acab33231d7160d69cb777ee0c2c553fcddf5138993e6dd9"
SCHEDULE_URL = "https://raw.githubusercontent.com/ethereum/go-ethereum/master/params/chainspecs/sepolia.json"
ACTIVATIONS = {"shanghaiTime": 1677557088, "cancunTime": 1706655072,
               "pragueTime": 1741159776, "osakaTime": 1760427360,
               "bpo1Time": 1761017184, "bpo2Time": 1761607008,
               "amsterdamTime": 1791294816}

HISTORICAL_BLOCKS = {name + "Block": 0 for name in (
    "homestead", "eip150", "eip155", "eip158", "eip170", "byzantium", "constantinople",
    "petersburg", "istanbul", "muirGlacier", "berlin", "london")}
HISTORICAL_BLOCKS["mergeNetsplitBlock"] = 1735371


def current_schedule() -> dict:
    """Fetch the official schedule without redirects, cached responses, or an unbounded body."""
    try:
        with httpx2.Client(timeout=15, follow_redirects=False, trust_env=False) as client:
            with client.stream("GET", SCHEDULE_URL, headers={"Cache-Control": "no-cache"}) as response:
                require(response.status_code == 200, "fork_schedule_unavailable",
                        "The current official Sepolia fork schedule could not be checked.")
                content = bytearray()
                for chunk in response.iter_bytes():
                    content.extend(chunk)
                    require(len(content) <= 65536, "fork_schedule_invalid", "The fork schedule exceeds its size limit.")
        value = decode(bytes(content))
    except httpx2.HTTPError as error:
        raise DovetailError("fork_schedule_unavailable", "The official fork schedule could not be reached.", retryable=True) from error
    require(isinstance(value, dict) and value.get("chainId") == 11155111,
            "fork_schedule_invalid", "The official schedule does not identify Sepolia.")
    return value


def active_fork(schedule: dict, timestamp: int) -> str:
    """Refuse changed historical activations and active upgrades outside the installed proof scope."""
    require(isinstance(schedule, dict) and schedule.get("chainId") == 11155111
            and all(type(schedule.get(key)) is int and schedule[key] == expected for key, expected in {**ACTIVATIONS, **HISTORICAL_BLOCKS}.items()),
            "fork_schedule_changed", "Sepolia's reviewed fork schedule changed; update the proof profile before deploying.")
    active = []
    for key, activation in schedule.items():
        require(not key.endswith("Block") or key in HISTORICAL_BLOCKS or activation is None,
                "evm_fork_unsupported", "The official schedule contains an unreviewed block-based upgrade.", fork=key)
        if not key.endswith("Time") or activation is None:
            continue
        require(type(activation) is int and activation >= 0, "fork_schedule_invalid", "The fork activation time is invalid.")
        if activation <= timestamp:
            require(key in ACTIVATIONS, "evm_fork_unsupported",
                    "Sepolia has activated an upgrade outside this release's bytecode proof scope.", fork=key)
            active.append((activation, key.removesuffix("Time")))
    require(active, "evm_fork_unsupported", "The RPC block predates the supported Sepolia forks.")
    return max(active)[1]


def check_block(block: dict, expected: str) -> None:
    """Require the approved execution rules at the actual deployment block."""
    require(isinstance(block, dict) and isinstance(block.get("timestamp"), str),
            "rpc_response_invalid", "RPC did not return the deployment block's timestamp.")
    try:
        timestamp = int(block["timestamp"], 16)
    except ValueError as error:
        raise DovetailError("rpc_response_invalid", "RPC returned an invalid deployment timestamp.") from error
    require(active_fork(current_schedule(), timestamp) == expected, "evm_fork_mismatch",
            "The deployment block used different rules from the approved execution fork.")


def check(rpc, expected: str) -> dict:
    """Bind the RPC chain to Sepolia and check its head against the current official fork schedule."""
    require(rpc.genesis() == GENESIS, "chain_mismatch", "RPC genesis does not match Ethereum Sepolia.")
    block = rpc.call("eth_getBlockByNumber", ["latest", False])
    require(isinstance(block, dict) and isinstance(block.get("timestamp"), str),
            "rpc_response_invalid", "RPC did not return a timestamped head block.")
    try:
        timestamp = int(block["timestamp"], 16)
    except ValueError as error:
        raise DovetailError("rpc_response_invalid", "RPC returned an invalid head timestamp.") from error
    now = int(time.time())
    require(now - 900 <= timestamp <= now + 60, "rpc_head_stale",
            "The RPC head is stale or ahead of the local clock; retry with a current endpoint.")
    schedule = current_schedule()
    actual = active_fork(schedule, max(now, timestamp))
    require(actual == expected, "evm_fork_mismatch", "The current Sepolia fork differs from the approved specification.",
            expected=expected, actual=actual)
    require(active_fork(schedule, timestamp) == actual, "rpc_head_stale", "The RPC head predates an active network upgrade.")
    return {"fork": actual, "chain_id": rpc.chain_id, "genesis_hash": GENESIS,
            "schedule_digest": digest(schedule), "schedule_url": SCHEDULE_URL}
