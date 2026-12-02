"""Thin MCP client: call a tool, get JSON back, raise on tool errors.

Works over Streamable HTTP (with a bearer token), stdio, or in-process (tests).
"""
from __future__ import annotations

import json
from contextlib import AsyncExitStack
from typing import Any

import httpx2
from mcp import Client
from mcp.client.stdio import StdioServerParameters
from mcp.client.streamable_http import streamable_http_client
from mcp.server.mcpserver import MCPServer


class ToolCallError(RuntimeError):
    def __init__(self, tool: str, message: str):
        super().__init__(f"{tool}: {message}")
        self.tool, self.message = tool, message


def result_json(result: Any) -> Any:
    """Decode a CallToolResult: structured content if present, else JSON (or raw) text."""
    if getattr(result, "structured_content", None) is not None:
        return result.structured_content
    texts = [block.text for block in result.content if getattr(block, "type", None) == "text"]
    text = "\n".join(texts)
    try:
        return json.loads(text) if text else None
    except json.JSONDecodeError:
        return text


class McpClient:
    def __init__(self, target: str | StdioServerParameters | MCPServer, *, token: str | None = None,
                 headers: dict[str, str] | None = None, timeout_s: float = 120):
        self.target, self.timeout_s = target, timeout_s
        self.headers = dict(headers or {})
        if token:
            self.headers["Authorization"] = f"Bearer {token}"
        self._stack: AsyncExitStack | None = None
        self._client: Client | None = None

    async def __aenter__(self) -> McpClient:
        self._stack = AsyncExitStack()
        if isinstance(self.target, str):
            http = await self._stack.enter_async_context(
                httpx2.AsyncClient(headers=self.headers, timeout=self.timeout_s))
            transport: Any = streamable_http_client(self.target, http_client=http)
        else:
            transport = self.target
        self._client = await self._stack.enter_async_context(
            Client(transport, read_timeout_seconds=self.timeout_s))
        return self

    async def __aexit__(self, *exc: Any) -> None:
        assert self._stack is not None
        await self._stack.aclose()
        self._stack = self._client = None

    async def call(self, tool: str, **arguments: Any) -> Any:
        assert self._client is not None, "use `async with McpClient(...)`"
        result = await self._client.call_tool(tool, arguments)
        if result.is_error:
            raise ToolCallError(tool, str(result_json(result)))
        return result_json(result)

    async def tools(self) -> list[tuple[str, str]]:
        assert self._client is not None
        return [(tool.name, tool.description or "") for tool in (await self._client.list_tools()).tools]

    async def tool_names(self) -> list[str]:
        assert self._client is not None
        return [tool.name for tool in (await self._client.list_tools()).tools]


async def call_once(target: str | StdioServerParameters | MCPServer, tool: str, *,
                    token: str | None = None, **arguments: Any) -> Any:
    async with McpClient(target, token=token) as client:
        return await client.call(tool, **arguments)
