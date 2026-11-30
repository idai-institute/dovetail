"""Authenticated HTTP tools, public signed peer transport and the shared MCP schema."""
from __future__ import annotations

import asyncio
import ipaddress
import json
import time
from collections import defaultdict, deque
from pathlib import Path

from starlette.applications import Starlette
from starlette.requests import Request
from starlette.responses import JSONResponse, Response
from starlette.routing import Route

from pxc.core.config import dovetail_source

from .auth import authenticate
from .encoding import decode
from .errors import DovetailError, require
from .service import Service
from .store import Store
from .verification import fingerprint


def loopback(address: str | None) -> bool:
    try:
        return ipaddress.ip_address(address or "").is_loopback
    except ValueError:
        return False


def error_response(error: DovetailError, status: int = 400) -> JSONResponse:
    return JSONResponse({"schema_version": "dovetail-response-v1", "ok": False, "error": error.payload()}, status_code=status)


async def body(request: Request, maximum: int) -> dict:
    data = bytearray()
    try:
        async with asyncio.timeout(15):
            async for chunk in request.stream():
                data.extend(chunk)
                require(len(data) <= maximum, "input_limit", "Request exceeds its byte limit.")
    except TimeoutError as error:
        raise DovetailError("request_timeout", "Request body exceeded its time budget.") from error
    result = decode(bytes(data))
    require(isinstance(result, dict), "invalid_arguments", "Expected a JSON object.")
    return result


def create_app(home: Path, actor: str, *, repository: Path | None = None, instance: str = "foreground") -> Starlette:
    rates: dict[str, deque] = defaultdict(deque)
    repository = (repository or dovetail_source()).resolve()
    loaded_source = fingerprint(repository)

    def open_service():
        require(fingerprint(repository) == loaded_source, "implementation_changed",
                "Installed sources changed after this node started; restart it before making further calls.")
        return Service(home, actor, repository=repository, local_control=False)

    async def health(_request):
        def read():
            service = Service(home, actor, repository=repository, local_control=False)
            try:
                return {"service": "dovetail", "instance": instance, **service.keys.public(actor)}
            finally:
                service.close()
        return JSONResponse(await asyncio.to_thread(read))

    async def tool(request: Request):
        try:
            host = request.url.hostname
            local_client = request.client is not None and loopback(request.client.host)
            require(request.url.scheme == "https" or (local_client and (host == "localhost" or loopback(host))),
                    "transport_insecure", "Remote tool clients require HTTPS; local clients may use loopback HTTP.")
            origin = request.headers.get("origin")
            require(origin is None or origin == str(request.base_url).rstrip("/"), "origin_rejected", "Cross-origin tool requests are not accepted.")
            arguments = await body(request, 4_194_304)

            def invoke():
                store = Store(home)
                try:
                    capability = authenticate(store, request.headers.get("authorization"))
                finally:
                    store.close()
                require(capability["actor"] == actor, "forbidden", "This node is bound to another identity.")
                service = open_service()
                try:
                    name = request.path_params["name"]
                    entry = service.tools.get(name)
                    require(entry is not None, "tool_unknown", "Discover available tools before calling them.")
                    require(capability["scopes"]["access"] == "operate" or entry.read_only,
                            "forbidden", "This capability grants read access only.")
                    return service.invoke(name, arguments)
                finally:
                    service.close()
            result = await asyncio.to_thread(invoke)
            return JSONResponse(result, status_code=200 if result["ok"] else 400)
        except DovetailError as error:
            return error_response(error, 401 if error.code == "unauthorized" else 403 if error.code == "forbidden" else 400)

    async def peer(request: Request):
        try:
            key = request.client.host if request.client else "unknown"
            now = time.monotonic()
            if key not in rates and len(rates) >= 1024:
                for previous in list(rates):
                    if not rates[previous] or rates[previous][-1] < now - 60:
                        del rates[previous]
                require(len(rates) < 1024, "rate_limit", "Peer capacity is temporarily exhausted.")
            window = rates[key]
            while window and window[0] < now - 60:
                window.popleft()
            require(len(window) < 120, "rate_limit", "Peer requests exceeded the per-minute limit.")
            window.append(now)
            payload = await body(request, 262144) if request.method == "POST" else None

            def exchange():
                from .models import Contract, Digest
                from .voting_tools import session_node

                class Context(Contract):
                    context: Digest

                context = Context(context=request.path_params["context"]).context
                service = open_service()
                try:
                    node = session_node(service, context)
                    if payload is not None:
                        require(set(payload) == {"messages"} and isinstance(payload["messages"], list)
                                and len(payload["messages"]) <= 16,
                                "message_invalid", "Expected at most 16 public signed messages.")
                        accepted = [service.invoke("voting.receive", {"context": context, "message": message})
                                    for message in payload["messages"]]
                        return {"context": context, "accepted": accepted}
                    status = node.status()
                    messages = status["ballots"] + status["attestations"]
                    if status["certificate"]:
                        messages.append(status["certificate"])
                    return {"context": context, "messages": messages, **service.keys.public(actor)}
                finally:
                    service.close()
            return JSONResponse(await asyncio.to_thread(exchange))
        except DovetailError as error:
            return error_response(error, 429 if error.code == "rate_limit" else 400)
        except (ValueError, TypeError):
            return error_response(DovetailError("message_invalid", "Malformed peer message."))

    async def index(_request):
        return Response("Dovetail node. Use the Dovetail CLI or MCP tools; GET /health reports this node's public identity.\n", media_type="text/plain")

    async def data_query(request: Request):
        try:
            local = request.client is not None and loopback(request.client.host)
            require(request.url.scheme == "https" or local, "transport_insecure", "Private queries require HTTPS or a loopback connection.")
            key = "data:" + (request.client.host if request.client else "unknown")
            now = time.monotonic()
            if key not in rates and len(rates) >= 1024:
                for previous in list(rates):
                    if not rates[previous] or rates[previous][-1] < now - 60:
                        del rates[previous]
            require(key in rates or len(rates) < 1024, "rate_limit", "Provider request capacity is temporarily exhausted.")
            window = rates[key]
            while window and window[0] < now - 60:
                window.popleft()
            require(len(window) < 120, "rate_limit", "Private requests exceeded the per-minute limit.")
            window.append(now)
            payload = await body(request, 65536)
            def respond():
                service = open_service()
                try:
                    result = service.invoke("data.respond", payload)
                    return JSONResponse(result["result"] if result["ok"] else result, status_code=200 if result["ok"] else 400)
                finally:
                    service.close()
            return await asyncio.to_thread(respond)
        except DovetailError as error:
            return error_response(error)

    return Starlette(routes=[Route("/", index), Route("/health", health),
                            Route("/v1/data", data_query, methods=["POST"]),
                            Route("/v1/tools/{name}", tool, methods=["POST"]),
                            Route("/v1/peer/{context}", peer, methods=["GET", "POST"])])


async def run_mcp(home: Path, actor: str, repository: Path | None = None) -> None:
    from mcp.server.lowlevel import Server
    from mcp.server.stdio import stdio_server
    from mcp.types import CallToolResult, ListToolsResult, TextContent, Tool, ToolAnnotations

    repository = (repository or dovetail_source()).resolve()
    loaded_source = fingerprint(repository)

    async def list_tools(_context, _parameters):
        service = Service(home, actor, repository=repository)
        try:
            return ListToolsResult(tools=[Tool(name=tool.name, description=tool.summary,
                inputSchema=tool.arguments.model_json_schema(), annotations=ToolAnnotations(readOnlyHint=tool.read_only))
                for tool in service.tools.values() if not tool.name.startswith("auth.")])
        finally:
            service.close()

    async def call_tool(_context, parameters):
        def invoke():
            if fingerprint(repository) != loaded_source:
                error = DovetailError("implementation_changed",
                    "Installed sources changed after this MCP session started; reconnect before making further calls.")
                return {"schema_version": "dovetail-response-v1", "ok": False,
                        "tool": parameters.name, "error": error.payload()}
            service = Service(home, actor, repository=repository)
            try:
                return service.invoke(parameters.name, parameters.arguments)
            finally:
                service.close()
        response = await asyncio.to_thread(invoke)
        return CallToolResult(content=[TextContent(type="text", text=json.dumps(response, ensure_ascii=False))],
                              structuredContent=response, isError=not response["ok"])

    server = Server("dovetail", version="1", on_list_tools=list_tools, on_call_tool=call_tool,
                    instructions="Use project specifications, explicit assumptions and exact evidence. Compilation, finite tests and deployment are separate states. Never infer safety from a queued job.")
    async with stdio_server() as (read, write):
        await server.run(read, write, server.create_initialization_options())
