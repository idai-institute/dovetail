"""Gateway tools for running an agreed package on its executor.

Private inputs never pass through the model: by default a slot's payload is read from the party's
own `state/<agent>/inputs/<neg_id>/<slot>.json` or `state/<agent>/inputs/<slot>.json`.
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

RUNNABLE = {State.ACCEPTED, State.EXECUTING, State.COMPLETED, State.FAILED}


def input_file(state_dir: Path, neg_id: str, slot: str) -> Path | None:
    for path in (state_dir / "inputs" / neg_id / f"{slot}.json", state_dir / "inputs" / f"{slot}.json"):
        if path.is_file():
            return path
    return None


class Execution:
    def __init__(self, gw: Gateway):
        self.gw = gw

    async def _agreement(self, neg_id: str) -> tuple[Negotiation, ExecutorRef, str]:
        neg = await self.gw.negotiation(neg_id)
        if neg.state not in RUNNABLE or neg.agreement is None:
            raise ToolError(f"{neg_id} is {neg.state.value}; execution needs an accepted agreement")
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

    async def start(self, neg_id: str) -> dict[str, Any]:
        neg, executor, exchange_url = await self._agreement(neg_id)
        run = await self._call(executor, "open_run", exchange_url=exchange_url, neg_id=neg_id)
        role = self.gw.role_in(neg)
        submitted, missing = [], []
        for slot, owner in sorted((run.get("inputs") or {}).items()):
            if owner != role:
                continue
            path = input_file(self.gw.config.state_dir, neg_id, slot)
            if path is None:
                missing.append(slot)
                continue
            await self._call(executor, "submit_input", neg_id=neg_id, slot=slot,
                             payload=json.loads(path.read_text()), exchange_url=exchange_url)
            submitted.append(slot)
        return {"run": run, "submitted_from_local_inputs": submitted, "missing_inputs": missing}

    async def submit(self, neg_id: str, slot: str, payload: Any) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        if payload is None:
            path = input_file(self.gw.config.state_dir, neg_id, slot)
            if path is None:
                raise ToolError(f"no payload given and no local input file for slot {slot!r}")
            payload = json.loads(path.read_text())
        return await self._call(executor, "submit_input", neg_id=neg_id, slot=slot, payload=payload,
                                exchange_url=exchange_url)

    async def status(self, neg_id: str) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        return await self._call(executor, "run_status", neg_id=neg_id, exchange_url=exchange_url)

    async def output(self, neg_id: str) -> dict[str, Any]:
        _, executor, exchange_url = await self._agreement(neg_id)
        return await self._call(executor, "get_output", neg_id=neg_id, exchange_url=exchange_url)


def register(server: Any, gw: Gateway) -> None:
    execution = Execution(gw)
    tool = server.tool

    @tool()
    async def start_execution(neg_id: str) -> dict[str, Any]:
        """After acceptance: open the run on the agreed executor (it re-checks the package digest against
        the agreement) and submit every input slot you own from your local private inputs, so the data
        never passes through this conversation. Returns the run, submitted slots and any missing ones."""
        return await execution.start(neg_id)

    @tool()
    async def submit_input(neg_id: str, slot: str, payload: Any = None) -> dict[str, Any]:
        """Submit one input slot you own. Omit `payload` to send your local private input file for it."""
        return await execution.submit(neg_id, slot, payload)

    @tool()
    async def execution_status(neg_id: str) -> dict[str, Any]:
        """Run status on the executor: opened | running | completed | failed, received slots, errors."""
        return await execution.status(neg_id)

    @tool()
    async def get_output(neg_id: str) -> dict[str, Any]:
        """Your share of the outputs of a completed run (only slots for your role or both)."""
        return await execution.output(neg_id)
