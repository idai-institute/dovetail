"""Executor test helpers: an in-memory fake exchange and a scriptable Lean toolkit."""
from __future__ import annotations

import json
import threading
from collections.abc import Callable
from dataclasses import dataclass, field
from datetime import UTC, datetime, timedelta
from pathlib import Path
from typing import Any

from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError

from pxc.core.auth import current_agent, require_agent
from pxc.core.digest import digest
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.mcp_client import McpClient, ToolCallError
from pxc.core.models import (Agreement, ExecutorRef, Negotiation, Package, PackageIO, Proposal, RunRecord,
                             RunResult, Spec, SpecSource, State)
from pxc.executor import ExecutorServer
from pxc.executor.exchange_reader import FetchedPackage

EXCHANGE_URL = "http://exchange.test/exchange/mcp"
EXECUTOR_ID = "exec_one"
CLIENT, PROVIDER = "alice", "bob"
NEG = "ng_0123456789ab"
CANDIDATE = "Dovetail/Exchange/Candidates/bob/N0123456789abR1.lean"
ENTRY = "Dovetail/Exchange/Candidates/bob/N0123456789abR1Exec.lean"
T0 = datetime(2026, 3, 1, tzinfo=UTC)


def make_package(**changes: Any) -> Package:
    base: dict[str, Any] = dict(
        files={CANDIDATE: "theorem ok : True := trivial", ENTRY: "def main : IO Unit := pure ()"},
        manifest={"schema": "dovetail-verification-v1", "module": "Dovetail.Exchange.Candidates.bob.N0123456789abR1"},
        entrypoint=ENTRY,
        io=PackageIO(inputs={"dataset": "provider", "queries": "client"},
                     outputs={"answers": "client", "audit": "provider", "count": "both"}))
    base.update(changes)
    return Package(**base)


def make_negotiation(package: Package, *, executor_id: str | None = EXECUTOR_ID,
                     state: State = State.ACCEPTED, neg_id: str = NEG) -> Negotiation:
    sha = digest(package)
    source = SpecSource(module="Dovetail.Exchange.Requests.alice.N0123456789abV1",
                        declaration="Dovetail.Exchange.Requests.alice.N0123456789abV1.specification",
                        files={"Dovetail/Exchange/Requests/alice/N0123456789abV1.lean": "-- spec"})
    executor = ExecutorRef(executor_id=executor_id, url="http://exec.test/executor/mcp") if executor_id else None
    agreement = Agreement(exchange_id="exchange-x", neg_id=neg_id, round=1, spec_version=1,
                          spec_source_sha256=digest(source), package_sha256=sha, executor=executor,
                          client=CLIENT, provider=PROVIDER, at=T0, expires_at=T0 + timedelta(days=30))
    return Negotiation(
        neg_id=neg_id, exchange_id="exchange-x", client=CLIENT, provider=PROVIDER, title="projection",
        state=state, deadline_at=None, spec_version=1, round=1,
        specs=[Spec(version=1, english="only selected fields", source=source, source_sha256=digest(source))],
        proposals=[Proposal(round=1, package_sha256=sha, executor=executor, at=T0)],
        agreement=agreement if state not in (State.POSED, State.PROPOSED) else None,
        created_at=T0, updated_at=T0)


@dataclass
class FakeExchange:
    """Implements `ExchangeReader` in memory and mimics the exchange's run rules."""
    negotiations: dict[str, Negotiation] = field(default_factory=dict)
    packages: dict[tuple[str, int], Package] = field(default_factory=dict)
    reports: list[dict[str, Any]] = field(default_factory=list)
    runs: dict[str, list[str]] = field(default_factory=dict)  # neg_id -> status of run 1, 2, ...
    max_runs: int | None = None
    unreachable: bool = False

    def add(self, package: Package, **kwargs: Any) -> Negotiation:
        neg = make_negotiation(package, **kwargs)
        self.negotiations[neg.neg_id] = neg
        self.packages[(neg.neg_id, neg.round)] = package
        return neg

    def set_state(self, neg_id: str, state: State) -> None:
        self.negotiations[neg_id] = self.negotiations[neg_id].model_copy(update={"state": state})

    def _check(self) -> None:
        if self.unreachable:
            raise ConnectionError("exchange down")

    async def get_negotiation(self, neg_id: str) -> Negotiation:
        self._check()
        if neg_id not in self.negotiations:
            raise ToolCallError("get_negotiation", f"unknown negotiation {neg_id}")
        return self.negotiations[neg_id]

    async def fetch_package(self, neg_id: str, round: int | None = None) -> FetchedPackage:
        self._check()
        neg = self.negotiations[neg_id]
        round = round or neg.round
        return FetchedPackage(round=round, package_sha256=neg.proposals[round - 1].package_sha256,
                              package=self.packages[(neg_id, round)], executor=neg.proposals[round - 1].executor)

    async def open_run(self, neg_id: str, requested_by: str) -> RunRecord:
        self._check()
        neg = self.negotiations[neg_id]
        if neg.state != State.ACCEPTED:
            raise ToolCallError("open_run", f"the agreement is {neg.state.value}")
        if requested_by != neg.client:
            raise ToolCallError("open_run", "only the client may start runs")
        runs = self.runs.setdefault(neg_id, [])
        if self.max_runs is not None and len(runs) >= self.max_runs:
            raise ToolCallError("open_run", f"all {self.max_runs} runs of the agreement are used")
        runs.append("opened")
        return RunRecord(run=len(runs), status="opened", requested_by=requested_by, opened_at=T0, updated_at=T0)

    async def report_run(self, neg_id: str, run: int, status: str, summary: str,
                         output_sha256: str | None = None) -> dict[str, Any]:
        self._check()
        neg = self.negotiations[neg_id]
        if status == "executing" and neg.state != State.ACCEPTED:
            raise ToolCallError("report_run", f"the agreement is {neg.state.value}")
        self.reports.append({"neg_id": neg_id, "run": run, "status": status, "summary": summary,
                             "output_sha256": output_sha256})
        self.runs[neg_id][run - 1] = status
        return {"ok": True}

    def statuses(self) -> list[str]:
        return [r["status"] for r in self.reports]

    def as_mcp(self, executor_id: str = EXECUTOR_ID) -> MCPServer:
        """The same fake behind MCP tools with the CONTRACTS access rules (for McpExchangeReader)."""
        server = MCPServer("fake-exchange")

        def allowed(neg_id: str) -> None:
            agent, neg = require_agent(), self.negotiations.get(neg_id)
            if neg is None:
                raise ToolError("unknown negotiation")
            executor = neg.agreement.executor.executor_id if neg.agreement and neg.agreement.executor else None
            if agent not in (neg.client, neg.provider, executor):
                raise ToolError("not a party")

        @server.tool()
        async def get_negotiation(neg_id: str) -> dict:
            allowed(neg_id)
            return (await self.get_negotiation(neg_id)).model_dump(mode="json")

        @server.tool()
        async def fetch_package(neg_id: str, round: int | None = None) -> dict:
            allowed(neg_id)
            return (await self.fetch_package(neg_id, round)).model_dump(mode="json")

        @server.tool()
        async def open_run(neg_id: str, requested_by: str) -> dict:
            if require_agent() != executor_id:
                raise ToolError("only the agreement's executor may open runs")
            try:
                return (await self.open_run(neg_id, requested_by)).model_dump(mode="json")
            except ToolCallError as error:
                raise ToolError(error.message) from None

        @server.tool()
        async def report_run(neg_id: str, run: int, status: str, summary: str,
                             output_sha256: str | None = None) -> dict:
            if require_agent() != executor_id:
                raise ToolError("only the agreement's executor may report")
            try:
                return await self.report_run(neg_id, run, status, summary, output_sha256)
            except ToolCallError as error:
                raise ToolError(error.message) from None

        return server


class ScriptedLean(FakeLeanToolkit):
    """FakeLeanToolkit whose entrypoint computes outputs from stdin with `program`."""

    def __init__(self, workspace: Path, program: Callable[[dict[str, Any]], RunResult | dict | str]):
        super().__init__(workspace)
        self.program = program
        self.stdins: list[dict[str, Any]] = []
        self.gate: threading.Event | None = None  # set to block runs until released

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        self.calls.append(("run_entrypoint", entrypoint))
        self.stdins.append(json.loads(stdin))
        if self.gate is not None:
            assert self.gate.wait(10)
        out = self.program(json.loads(stdin))
        if isinstance(out, RunResult):
            return out
        return RunResult(ok=True, exit_code=0, stdout=out if isinstance(out, str) else json.dumps(out), stderr="")


def projection(inputs: dict[str, Any]) -> dict[str, Any]:
    rows, wanted = inputs["dataset"], inputs["queries"]
    answers = [{k: row[k] for k in wanted} for row in rows]
    return {"answers": answers, "audit": f"served {len(wanted)} fields", "count": len(rows), "extra": "dropped"}


DATASET = [{"name": "ann", "age": 41, "salary": 100}, {"name": "ben", "age": 35, "salary": 90}]


async def call(executor: ExecutorServer, agent: str | None, tool: str, **arguments: Any) -> Any:
    """Call an executor tool in-process as `agent`."""
    token = current_agent.set(agent)
    try:
        async with McpClient(executor.mcp) as client:
            return await client.call(tool, **arguments)
    finally:
        current_agent.reset(token)
