"""Gateway tools for running an agreed package on its executor, as often as the agreement allows.

An accepted negotiation is a standing agreement. The client starts each run (`start_run`); the
provider serves it (`serve_run`), which its runner does automatically when the provider's policy says
`serve_runs = "auto"`, so a provider accepts runs from that client without an LLM turn.

Private inputs never pass through the model unless the client chooses to: by default a slot's payload
is read from the party's own `state/<agent>/inputs/<neg_id>/<slot>.json` or
`state/<agent>/inputs/<slot>.json`. The client may instead pass payloads for its own slots per run
(for example a new query); the provider's inputs always come from its local files.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
from typing import TYPE_CHECKING, Any

from mcp.server.mcpserver.exceptions import ToolError

from ..core.config import executor_token_env
from ..core.mcp_client import McpClient, ToolCallError
from ..core.models import ExecutorRef, Negotiation, State

if TYPE_CHECKING:
    from .server import Gateway


def input_file(state_dir: Path, neg_id: str, slot: str) -> Path | None:
    for path in (state_dir / "inputs" / neg_id / f"{slot}.json", state_dir / "inputs" / f"{slot}.json"):
        if path.is_file():
            return path
    return None


class Execution:
    def __init__(self, gw: Gateway):
        self.gw = gw

    async def _agreement(self, neg_id: str, *, active: bool = False) -> tuple[Negotiation, ExecutorRef, str]:
        neg = await self.gw.negotiation(neg_id)
        if neg.agreement is None:
            raise ToolError(f"{neg_id} is {neg.state.value}; runs need an accepted agreement")
        if active and neg.state != State.ACCEPTED:
            raise ToolError(f"the agreement {neg_id} is {neg.state.value}; no new runs")
        agreed = neg.agreement.executor
        if agreed is None:
            raise ToolError(f"the agreement for {neg_id} names no executor")
        configured = {ref.executor_id: ref for ref in self.gw.config.executors}
        if agreed.executor_id not in configured or agreed.executor_id not in self.gw.policy.trusted_executors:
            raise ToolError(f"executor {agreed.executor_id!r} is not configured and trusted by {self.gw.me}")
        if configured[agreed.executor_id].url != agreed.url:
            raise ToolError(f"executor {agreed.executor_id!r} URL differs from this party's configuration")
        return neg, configured[agreed.executor_id], self.gw.endpoint(neg.exchange_id).url

    async def _call(self, executor: ExecutorRef, tool: str, **arguments: Any) -> Any:
        name = executor_token_env(self.gw.me, executor.executor_id)
        token = os.environ.get(name)
        if not token:
            raise ToolError(f"no executor token for {executor.executor_id} ({name} is not set for the gateway)")
        try:
            async with McpClient(executor.url, token=token) as client:
                return await client.call(tool, **arguments)
        except ToolCallError as error:
            raise ToolError(f"executor {executor.executor_id} refused {tool}: {error.message}") from error

    async def _submit_own(self, executor: ExecutorRef, exchange_url: str, neg_id: str, run: dict[str, Any],
                          role: str, given: dict[str, Any]) -> tuple[list[str], list[str]]:
        submitted, missing = [], []
        for slot, owner in sorted((run.get("inputs") or {}).items()):
            if owner != role:
                continue
            if slot in given:
                payload = given[slot]
            else:
                path = input_file(self.gw.config.state_dir, neg_id, slot)
                if path is None:
                    missing.append(slot)
                    continue
                payload = json.loads(path.read_text())
            await self._call(executor, "submit_input", neg_id=neg_id, slot=slot, payload=payload,
                             run=run["run"], exchange_url=exchange_url)
            submitted.append(slot)
        return submitted, missing

    async def start(self, neg_id: str, inputs: dict[str, Any] | None) -> dict[str, Any]:
        neg, executor, exchange_url = await self._agreement(neg_id, active=True)
        if self.gw.role_in(neg) != "client":
            raise ToolError("only the client starts runs; the provider serves them (serve_run)")
        given = dict(inputs or {})
        run = await self._call(executor, "open_run", exchange_url=exchange_url, neg_id=neg_id)
        unknown = sorted(set(given) - {s for s, owner in (run.get("inputs") or {}).items() if owner == "client"})
        if unknown:
            raise ToolError(f"run {run['run']} opened, but {unknown} are not client input slots; "
                            f"submit_input(neg_id, slot, payload, run={run['run']}) for the right slots")
        submitted, missing = await self._submit_own(executor, exchange_url, neg_id, run, "client", given)
        self.gw.store.audit("start_run", neg_id, True, (), run=run["run"], submitted=submitted)
        return {"run": run["run"], "status": run.get("status"), "inputs": run.get("inputs"),
                "submitted": submitted, "missing_inputs": missing,
                "next": f"wait for run_completed, then get_output(neg_id, run={run['run']})"}

    async def serve(self, neg_id: str, run: int) -> dict[str, Any]:
        neg, executor, exchange_url = await self._agreement(neg_id, active=True)
        if self.gw.role_in(neg) != "provider":
            raise ToolError("only the provider serves runs")
        self.gw._require_client_allowed(neg, "serve_run")
        status = await self._call(executor, "run_status", neg_id=neg_id, run=run, exchange_url=exchange_url)
        assert neg.agreement is not None
        fetched = await self.gw.ncall(neg_id, "fetch_package", round=neg.agreement.round)
        slots = ((fetched.get("package") or {}).get("io") or {}).get("inputs") or {}
        slots = {slot: owner for slot, owner in slots.items() if slot not in status["received"]}
        submitted, missing = await self._submit_own(executor, exchange_url, neg_id, {"run": run, "inputs": slots},
                                                    "provider", {})
        self.gw.store.audit("serve_run", neg_id, not missing, missing, run=run, submitted=submitted)
        return {"run": run, "status_before": status.get("status"), "submitted": submitted,
                "missing_inputs": missing}

    async def submit(self, neg_id: str, slot: str, payload: Any, run: int | None) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        if payload is None:
            path = input_file(self.gw.config.state_dir, neg_id, slot)
            if path is None:
                raise ToolError(f"no payload given and no local input file for slot {slot!r}")
            payload = json.loads(path.read_text())
        return await self._call(executor, "submit_input", neg_id=neg_id, slot=slot, payload=payload, run=run,
                                exchange_url=exchange_url)

    async def status(self, neg_id: str, run: int | None) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        return await self._call(executor, "run_status", neg_id=neg_id, run=run, exchange_url=exchange_url)

    async def runs(self, neg_id: str) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        return await self._call(executor, "list_runs", neg_id=neg_id, exchange_url=exchange_url)

    async def output(self, neg_id: str, run: int | None) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        return await self._call(executor, "get_output", neg_id=neg_id, run=run, exchange_url=exchange_url)


def register(server: Any, gw: Gateway) -> None:
    execution = Execution(gw)
    tool = server.tool

    @tool()
    async def start_run(neg_id: str, inputs: dict[str, Any] | None = None) -> dict[str, Any]:
        """Client: run the agreed package once more under the accepted agreement (as often as its terms
        allow). The executor re-checks the package digest and the exchange checks the agreement is still
        active. Your input slots are filled from `inputs` ({slot: payload}, e.g. this run's query) or,
        for slots you omit, from your local private input files. Returns the run number."""
        return await execution.start(neg_id, inputs)

    @tool()
    async def serve_run(neg_id: str, run: int) -> dict[str, Any]:
        """Provider: supply your private inputs to run `run` of an accepted agreement, from your local
        files, skipping inputs the executor already received. Your runner does this automatically
        when your policy says serve_runs = "auto"."""
        return await execution.serve(neg_id, run)

    @tool()
    async def submit_input(neg_id: str, slot: str, payload: Any = None, run: int | None = None) -> dict[str, Any]:
        """Submit one input slot you own for a run (default: the latest). Omit `payload` to send your
        local private input file for it."""
        return await execution.submit(neg_id, slot, payload, run)

    @tool()
    async def run_status(neg_id: str, run: int | None = None) -> dict[str, Any]:
        """A run's status on the executor (default: the latest): opened | running | completed | failed."""
        return await execution.status(neg_id, run)

    @tool()
    async def list_runs(neg_id: str) -> dict[str, Any]:
        """Every run of this agreement on its executor."""
        return await execution.runs(neg_id)

    @tool()
    async def get_output(neg_id: str, run: int | None = None) -> dict[str, Any]:
        """Your share of the outputs of a completed run (default: the latest; only slots for your role
        or both)."""
        return await execution.output(neg_id, run)
