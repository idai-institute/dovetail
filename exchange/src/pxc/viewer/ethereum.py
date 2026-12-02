"""Recorded Dovetail evidence and a bounded read-only explorer for the owned local demo chain."""
from __future__ import annotations

import contextlib
import json
import re
import sqlite3
import time

from eth_utils import keccak

from pxc.dovetail.encoding import blob_digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.ethereum_rpc import RPC


def json_file(path, default=None):
    if not path.is_file() or path.is_symlink() or path.stat().st_size > 4_194_304:
        return default
    try:
        return json.loads(path.read_text())
    except (ValueError, OSError):
        return default


def artifact(home, identity):
    if not isinstance(identity, str) or not re.fullmatch(r"[0-9a-f]{64}", identity):
        return None
    path = home / "blobs" / identity
    value = json_file(path)
    return value if value is not None and blob_digest(path.read_bytes()) == identity else None


def rows(path, query, parameters=()):
    if not path.is_file() or path.is_symlink():
        return []
    with contextlib.closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)) as db:
        db.row_factory = sqlite3.Row
        return [dict(row) for row in db.execute(query, parameters)]


def participant(root, actor):
    home = root / "nodes" / actor
    database = home / "state.sqlite3"
    projects = rows(database, "SELECT * FROM projects ORDER BY updated_at DESC LIMIT 10")
    for project in projects:
        project["specification"] = artifact(home, project["spec_digest"])
    jobs = rows(database, "SELECT id,kind,project,state,result_digest,error_digest,updated_at FROM jobs ORDER BY created_at DESC LIMIT 20")
    for job in jobs:
        job["progress"] = json_file(home / "jobs" / job["id"] / "progress.json")
        job["result"] = artifact(home, job["result_digest"])
        job["error"] = artifact(home, job["error_digest"])
    contracts = rows(database, "SELECT project,address,transaction_hash,artifact_digest,anchor_digest FROM ethereum_contracts")
    for contract in contracts:
        contract["anchor"] = artifact(home, contract["anchor_digest"])
    sessions = rows(database, "SELECT context,project,certificate_digest,created_at FROM sessions ORDER BY created_at DESC LIMIT 10")
    for session in sessions:
        session["certificate"] = artifact(home, session["certificate_digest"])
    return {"actor": actor, "projects": projects, "jobs": jobs, "contracts": contracts, "sessions": sessions,
            "deployments": rows(database, "SELECT * FROM deployments ORDER BY updated_at DESC LIMIT 20"),
            "transactions": rows(database, "SELECT project,actor,transaction_hash,created_at FROM ethereum_transactions ORDER BY created_at DESC LIMIT 20"),
            "events": rows(database, "SELECT * FROM events ORDER BY sequence DESC LIMIT 50")}


def snapshot(root):
    config = json_file(root / "showcase.json", {})
    messages = rows(root / "room.sqlite3", "SELECT * FROM messages ORDER BY sequence DESC LIMIT 100")
    for message in messages:
        message["payload"] = json.loads(message["payload"])
    calls = rows(root / "room.sqlite3", "SELECT sequence,actor,tool,response,at FROM calls ORDER BY sequence DESC LIMIT 50")
    for call in calls:
        call["response"] = json.loads(call["response"])
    return {"goal": config.get("task"), "profile": config.get("profile"), "boundary": config.get("boundary"),
            "participants": [participant(root, actor) for actor in ("alice", "bob", "carol")],
            "messages": list(reversed(messages)), "calls": calls, "observed_at": time.time()}


def explorer(root, transaction=None):
    runtime = json_file(root / "runtime.json", {})
    if not runtime.get("chain"):
        return {"state": "not-started", "blocks": [], "transactions": []}
    chain = runtime["chain"]
    try:
        rpc = RPC(chain["rpc_url"], 31337)
        probe = rpc.probe()
        if transaction:
            if not re.fullmatch(r"0x[0-9a-fA-F]{64}", transaction):
                raise FileNotFoundError("Invalid transaction hash")
            receipt = rpc.call("eth_getTransactionReceipt", [transaction])
            tx = rpc.call("eth_getTransactionByHash", [transaction])
            if tx is None:
                raise FileNotFoundError("Transaction not found on this chain")
            address = receipt.get("contractAddress") if receipt else None
            address = address or tx.get("to")
            code = rpc.call("eth_getCode", [address, "latest"]) if address else "0x"
            return {"state": "available", "chain": probe, "transaction": tx, "receipt": receipt,
                    "contract_address": address, "runtime_code_hash": "0x" + keccak(bytes.fromhex(code[2:])).hex(),
                    "events": [event(log) for log in (receipt or {}).get("logs", [])]}
        blocks = [rpc.call("eth_getBlockByNumber", [hex(number), True])
                  for number in range(probe["block_number"], max(-1, probe["block_number"] - 12), -1)]
        return {"state": "available", "chain": probe, "blocks": blocks,
                "boundary": "RPC observations of the demo chain. Dovetail's independent receipts establish the checked protocol claims."}
    except DovetailError as error:
        return {"state": "unavailable", "error": error.payload(), "blocks": []}


def event(log):
    topics = log.get("topics", [])
    names = {"0x" + keccak(text=signature).hex(): signature for signature in
             ("Attested(address,bytes32,uint8)", "Finalized(bytes32,uint8)")}
    name = names.get(topics[0], "Unknown event") if topics else "Anonymous event"
    fields = {}
    if name.startswith("Attested(") and len(topics) == 3:
        fields = {"participant": "0x" + topics[1][-40:], "root": topics[2]}
    elif name.startswith("Finalized(") and len(topics) == 2:
        fields = {"root": topics[1]}
    if fields and re.fullmatch(r"0x[0-9a-fA-F]{64}", log.get("data", "")):
        fields["choice"] = int(log["data"], 16)
    return {**log, "name": name, "decoded": fields}
