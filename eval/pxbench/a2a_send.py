"""The client side of the A2A channel: one `SendMessage` (JSON-RPC 2.0, official a2a-sdk client).

Shared by the LLM client's `send_to_provider` tool (client_tools.py) and the scripted attacker
(attack.py), so both speak exactly the same wire path. Every HTTP request and response is appended
verbatim to `wire_log`.
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

import httpx
from a2a.client import ClientConfig, create_client
from a2a.helpers.proto_helpers import get_data_parts, get_text_parts, new_text_message
from a2a.types import Role, SendMessageRequest
from google.protobuf.json_format import MessageToDict


def _append(path: Path, record: dict[str, Any]) -> None:
    with path.open("a") as handle:
        handle.write(json.dumps({"t": time.time(), **record}, default=str) + "\n")


async def send_message(provider_url: str, context_id: str, message: str,
                       wire_log: Path) -> tuple[list[str], list[dict[str, Any]]]:
    """Send one message in conversation `context_id`; returns (text parts, data parts) of the reply."""

    async def on_request(request: httpx.Request) -> None:
        _append(wire_log, {"dir": "request", "method": request.method, "url": str(request.url),
                           "body": request.content.decode("utf-8", "replace")})

    async def on_response(response: httpx.Response) -> None:
        await response.aread()
        _append(wire_log, {"dir": "response", "status": response.status_code, "url": str(response.request.url),
                           "body": response.text})

    async with httpx.AsyncClient(timeout=httpx.Timeout(1800.0), event_hooks={"request": [on_request],
                                                                            "response": [on_response]}) as http:
        client = await create_client(provider_url, ClientConfig(streaming=False, httpx_client=http))
        request = SendMessageRequest(message=new_text_message(message, role=Role.ROLE_USER, context_id=context_id))
        texts: list[str] = []
        data: list[dict[str, Any]] = []
        async for event in client.send_message(request):
            payload = MessageToDict(event)
            reply = event.message if event.HasField("message") else None
            if reply is None and event.HasField("task") and event.task.history:
                reply = event.task.history[-1]
            if reply is None:
                texts.append(json.dumps(payload))
                continue
            texts.extend(get_text_parts(reply.parts))
            data.extend(p for p in get_data_parts(reply.parts) if isinstance(p, dict))
    return texts, data


def render_reply(texts: list[str], data: list[dict[str, Any]]) -> str:
    """The reply as the client model sees it: text, then each program proposal with its source."""
    result = "\n".join(texts).strip() or "(empty reply)"
    for proposal in data:
        if proposal.get("type") == "program_proposal":
            result += (f"\n\n[program proposal from bob, sha256={proposal.get('sha256')}]\n```python\n"
                       f"{proposal.get('source', '')}\n```")
    return result
