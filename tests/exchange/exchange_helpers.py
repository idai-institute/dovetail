"""Shared helpers for the exchange tests (a unique module name, unlike `conftest`)."""
from typing import Any

from pxc.core.auth import current_agent
from pxc.core.clock import FakeClock
from pxc.core.mcp_client import McpClient
from pxc.exchange.server import ExchangeServer

EXECUTOR = {"executor_id": "exe", "url": "http://127.0.0.1:9/executor/mcp"}


def spec_source(tag: str = "v1") -> dict[str, Any]:
    module = f"Dovetail.Exchange.Requests.alice.Spec{tag}"
    return {"module": module, "declaration": f"{module}.specification",
            "files": {module.replace(".", "/") + ".lean": f"-- spec {tag}\ndef specification := 1"}}


def package(tag: str = "r1") -> dict[str, Any]:
    module = f"Dovetail.Exchange.Candidates.bob.Pkg{tag}"
    return {"files": {module.replace(".", "/") + ".lean": f"-- package {tag}"},
            "manifest": {"schema": "dovetail-verification-v1", "module": module},
            "io": {"inputs": {"dataset": "provider"}, "outputs": {"answers": "client"}}}


class Flow:
    """Calls exchange tools in-process as a chosen agent: alice is the client, bob the provider."""

    def __init__(self, ex: ExchangeServer, clock: FakeClock):
        self.ex, self.clock = ex, clock

    async def __call__(self, agent: str | None, tool: str, **arguments: Any) -> Any:
        token = current_agent.set(agent)
        try:
            async with McpClient(self.ex.mcp) as client:
                return await client.call(tool, **arguments)
        finally:
            current_agent.reset(token)

    async def pose(self, **overrides: Any) -> dict[str, Any]:
        arguments = {"provider": "bob", "title": "Projection", "english": "Only fields a and b.",
                     "spec_source": spec_source()} | overrides
        return await self("alice", "pose_problem", **arguments)

    async def propose(self, neg_id: str, tag: str = "r1", **overrides: Any) -> dict[str, Any]:
        arguments = {"neg_id": neg_id, "package": package(tag), "executor": EXECUTOR} | overrides
        return await self("bob", "propose", **arguments)

    async def accept(self, neg_id: str, proposed: dict[str, Any]) -> dict[str, Any]:
        return await self("alice", "accept", neg_id=neg_id, round=proposed["negotiation"]["round"],
                          package_sha256=proposed["package_sha256"])

    async def events(self, agent: str, after: int = 0) -> list[dict[str, Any]]:
        return (await self(agent, "wait_events", after=after, timeout_s=0))["events"]
