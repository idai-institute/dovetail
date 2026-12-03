"""Pinned Solidity compilation and independently executed SMT-LIB Horn queries."""
from __future__ import annotations

import time
from pathlib import Path
from typing import Callable

from eth_utils import keccak

from .encoding import blob_digest, canonical, decode
from .errors import require
from .process import run
from .toolchain import VERSIONS, resolve


def verify_contract(store, *, cancelled: Callable[[], bool] = lambda: False, timeout: float = 180,
                    output_limit: int = 4_194_304) -> dict:
    started = time.monotonic()
    compiler, solver = resolve("solc"), resolve("z3")
    source = (Path(__file__).parent / "contracts/UnanimousBallot.sol").read_text()
    settings = {"optimizer": {"enabled": True, "runs": 200}, "evmVersion": "paris",
                "metadata": {"bytecodeHash": "none", "appendCBOR": False},
                "modelChecker": {"engine": "chc", "solvers": ["smtlib2"], "targets": ["assert", "underflow", "overflow"],
                                 "showProvedSafe": True, "showUnproved": True, "timeout": 30000},
                "outputSelection": {"*": {"*": ["abi", "evm.bytecode.object", "evm.deployedBytecode.object"]}}}
    request = {"language": "Solidity", "sources": {"UnanimousBallot.sol": {"content": source}}, "settings": settings}
    responses: dict[str, str] = {}
    query_evidence = []
    logs = []

    def invoke(command, data):
        remaining = timeout - (time.monotonic() - started)
        require(remaining > 0, "time_limit", "Solidity verification exceeded its approved time budget.")
        result = run(command, input_data=data, timeout=min(remaining, 40), output_limit=output_limit, cancelled=cancelled)
        logs.append(store.put(result))
        require(result["returncode"] == 0, "solidity_verification_failed", "Pinned compiler or solver failed.", log=logs[-1])
        return result["stdout"]

    for _round in range(8):
        if responses:
            request["auxiliaryInput"] = {"smtlib2responses": responses}
        output = decode(invoke([str(compiler), "--standard-json"], canonical(request)))
        require(not any(error["severity"] == "error" for error in output.get("errors", [])),
                "solidity_compile_failed", "Solidity compiler rejected the contract.", log=logs[-1])
        queries = output.get("auxiliaryInputRequested", {}).get("smtlib2queries", {})
        if not queries:
            break
        require(len(responses) + len(queries) <= 64, "solver_query_limit", "Contract verification exceeds 64 solver queries.")
        for identity, query in sorted(queries.items()):
            require(identity not in responses, "solver_stalled", "Compiler requested an already supplied solver answer.")
            answer = invoke([str(solver), "-in", "-T:35"], query.encode())
            require(answer.strip() in {"sat", "unsat", "unknown"}, "solver_response_invalid", "Solver returned an unexpected response.")
            responses[identity] = answer
            query_evidence.append({"query_id": identity, "query_digest": store.put_bytes(query.encode()),
                                   "answer_digest": store.put_bytes(answer.encode())})
    else:
        require(False, "solver_round_limit", "Compiler did not finish within eight solver rounds.")
    warnings = [error for error in output.get("errors", []) if error["severity"] != "info"]
    require(not warnings, "solidity_unproved", "The SMTChecker reported an unresolved or unsafe condition.", log=logs[-1])
    proved = [error for error in output.get("errors", []) if error.get("errorCode") == "9576"
              and "Assertion violation check is safe" in error.get("message", "")]
    require(len(proved) == 8 and query_evidence, "solidity_evidence_incomplete",
            "Expected all eight contract assertions to be proved by actual solver queries.", proved_assertions=len(proved))
    contract = output["contracts"]["UnanimousBallot.sol"]["UnanimousBallot"]
    code = contract["evm"]["deployedBytecode"]["object"]
    return {"schema_version": "dovetail-solidity-artifact-v1", "source_digest": blob_digest(source.encode()),
            "compiler": VERSIONS["solc"], "compiler_digest": blob_digest(compiler.read_bytes()),
            "solver": VERSIONS["z3"], "solver_digest": blob_digest(solver.read_bytes()), "settings": settings,
            "abi": contract["abi"], "creation_bytecode": "0x" + contract["evm"]["bytecode"]["object"],
            "runtime_bytecode": "0x" + code, "runtime_code_hash": "0x" + keccak(bytes.fromhex(code)).hex(),
            "proved_assertions": len(proved), "queries": query_evidence, "logs": logs,
            "boundary": "SMTChecker and solver correctness are explicit assumptions, separate from Lean kernel replay."}
