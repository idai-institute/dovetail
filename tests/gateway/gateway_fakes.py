"""In-process connections from a party gateway to exchange servers, for gateway tests only."""
from __future__ import annotations

from typing import Any

from mcp.server.mcpserver import MCPServer

from pxc.core.auth import current_agent
from pxc.core.mcp_client import McpClient


class AgentSession:
    """An in-process MCP client to `server` acting as `agent` (stands in for a bearer token)."""

    def __init__(self, server: MCPServer, agent: str):
        self.server, self.agent = server, agent

    async def __aenter__(self) -> McpClient:
        self._token = current_agent.set(self.agent)
        self._client = McpClient(self.server)
        return await self._client.__aenter__()

    async def __aexit__(self, *exc: Any) -> None:
        try:
            await self._client.__aexit__(*exc)
        finally:
            current_agent.reset(self._token)


class Connector:
    """`exchange_connector` for tests: endpoint.exchange_id -> in-process server, as `agent`."""

    def __init__(self, servers: dict[str, MCPServer], agent: str):
        self.servers, self.agent = servers, agent

    def __call__(self, endpoint: Any) -> AgentSession:
        return AgentSession(self.servers[endpoint.exchange_id], self.agent)
