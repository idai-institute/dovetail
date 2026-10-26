"""Mount several MCP servers in one Starlette app, each keeping its own path and auth."""
from __future__ import annotations

import contextlib
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from mcp.server.mcpserver import MCPServer
from mcp.server.transport_security import TransportSecuritySettings
from starlette.applications import Starlette
from starlette.routing import Mount


@dataclass
class Mounted:
    prefix: str  # e.g. "/exchange"; the MCP endpoint is then "/exchange/mcp"
    server: MCPServer
    wrap: Callable[[Any], Any] | None = None  # ASGI middleware factory, e.g. bearer auth


def build_app(mounts: list[Mounted], allowed_hosts: list[str] | None = None,
              background: list[Callable[[], Any]] | None = None) -> Starlette:
    """`background` coroutine factories run for the app's lifetime (sweepers, runners)."""
    security = TransportSecuritySettings(
        enable_dns_rebinding_protection=allowed_hosts is not None,
        allowed_hosts=allowed_hosts or [], allowed_origins=[])
    routes = []
    for m in mounts:
        app = m.server.streamable_http_app(json_response=True, streamable_http_path="/mcp",
                                           transport_security=security)
        routes.append(Mount(m.prefix, app=m.wrap(app) if m.wrap else app))

    @contextlib.asynccontextmanager
    async def lifespan(_app: Starlette):
        import asyncio
        async with contextlib.AsyncExitStack() as stack:
            for m in mounts:
                await stack.enter_async_context(m.server.session_manager.run())
            tasks = [asyncio.create_task(factory()) for factory in background or []]
            try:
                yield
            finally:
                for task in tasks:
                    task.cancel()
                await asyncio.gather(*tasks, return_exceptions=True)

    return Starlette(routes=routes, lifespan=lifespan)
