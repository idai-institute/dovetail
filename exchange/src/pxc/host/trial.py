"""`/try`: the demo's shared client, hosted by the server, so outsiders need nothing installed.

The host runs one no-Lean client gateway (`lean = "none"`) for the agent `trial_agent` (host.toml,
e.g. `client`), wired to the same exchange, library and executor URLs as the host's first provider.
It accepts only packages the trusted library vouches for. Two doors lead to it:

- `/try/...`: a small JSON API for curl. Every answer says what happened and lists, under `next`,
  the requests that make sense now (method, URL, example body).
- `/try/mcp`: the gateway's own MCP server, for Claude Code (`claude mcp add --transport http`).

Everyone shares the one agent: anyone can see and act on its negotiations (this is a demo).
"""
from __future__ import annotations

import asyncio
import json
import os
from pathlib import Path
from typing import Any

from starlette.requests import Request
from starlette.responses import JSONResponse, Response
from starlette.routing import Mount, Route, Router

from ..core.auth import new_open_token
from ..core.config import AgentConfig, ExchangeEndpoint, executor_token_env
from ..core.mcp_client import McpClient, ToolCallError
from ..core.models import Policy
from ..core.nolean import NoLeanToolkit
from ..gateway.server import Gateway

EXAMPLE_PROTOCOL = "auction/combinatorial"
EXAMPLE_PARAMS = {"bidders": 3, "items": 3, "bound": 10, "properties": [
    "combinatorial/truthful", "combinatorial/individually-rational", "combinatorial/efficient"]}
EXAMPLE_INPUTS = {"auction/combinatorial": {"bid": {"wants": [0, 1], "value": 9}}}
MAX_WAIT_S = 60


def trial_config(agent_id: str, provider: AgentConfig, state_dir: Path) -> AgentConfig:
    """The hosted client: the provider's endpoints, a token only this process holds, no Lean."""
    exchanges = [ExchangeEndpoint(exchange_id=e.exchange_id, url=e.url,
                                  token_env=f"PXC_TOKEN_{agent_id.upper()}_{e.exchange_id.upper().replace('-', '_')}")
                 for e in provider.exchanges]
    return AgentConfig(
        agent_id=agent_id, role="client", lean="none", state_dir=state_dir, library_url=provider.library_url,
        exchanges=exchanges, executors=provider.executors, backends={},
        policy=Policy(agent_id=agent_id, trusted_libraries=provider.policy.trusted_libraries or ["pxc-library"],
                      trusted_executors=[e.executor_id for e in provider.executors],
                      preferred_exchanges=[exchanges[0].exchange_id]))


class Trial:
    def __init__(self, config: AgentConfig, provider: str, base_url: str = "", library_catalog: Path | None = None,
                 gateway: Gateway | None = None):
        if gateway is None:
            token = new_open_token(config.agent_id)
            for endpoint in config.exchanges:
                os.environ[endpoint.token_env] = token
            for ref in config.executors:
                os.environ[executor_token_env(config.agent_id, ref.executor_id)] = token
            gateway = Gateway(config, NoLeanToolkit(config.state_dir / "lean"), library_catalog=library_catalog)
        self.agent, self.provider, self.base = config.agent_id, provider, base_url.rstrip("/")
        self.gateway = gateway

    async def call(self, tool: str, **arguments: Any) -> Any:
        async with McpClient(self.gateway.mcp, timeout_s=600) as client:
            return await client.call(tool, **{k: v for k, v in arguments.items() if v is not None})

    def url(self, path: str = "") -> str:
        return f"{self.base}/try{path}"

    def _step(self, method: str, path: str, does: str, body: Any = None) -> dict[str, Any]:
        step: dict[str, Any] = {"method": method, "url": self.url(path), "does": does}
        if body is not None:
            step["body"] = body
            step["curl"] = f"curl -s -X {method} {self.url(path)} -H 'content-type: application/json' -d '{json.dumps(body)}'"
        else:
            step["curl"] = f"curl -s {'-X ' + method + ' ' if method != 'GET' else ''}{self.url(path)}"
        return step

    def start_step(self) -> dict[str, Any]:
        return self._step("POST", "/negotiations", f"ask {self.provider} for a protocol from the library", {
            "protocol": EXAMPLE_PROTOCOL, "params": EXAMPLE_PARAMS,
            "request": "Sealed-bid auction of 3 items among 3 bidders, values 0-10; truthful, IR and efficient."})

    async def next_steps(self, neg: dict[str, Any]) -> list[dict[str, Any]]:
        neg_id, state = neg["neg_id"], neg["state"]
        path = f"/negotiations/{neg_id}"
        if state in ("posed", "countered"):
            return [self._step("GET", f"{path}?wait=30", f"wait up to 30 s for {self.provider}'s answer")]
        if state in ("proposed", "reviewing"):
            return [self._step("POST", f"{path}/accept", "check the proposal against the library and accept it"),
                    self._step("POST", f"{path}/counter", "ask for something different instead",
                               {"request": "what you want changed", "params": EXAMPLE_PARAMS}),
                    self._step("POST", f"{path}/messages", f"write to {self.provider}", {"text": "a question"}),
                    self._step("POST", f"{path}/decline", "walk away", {"reason": "not what I need"})]
        if state == "accepted":
            example = await self._example_inputs(neg)
            if example is None:
                return [self._step("POST", f"{path}/close", "end the agreement: this protocol is certified but has "
                                   "no executable, so there is nothing to run", {"reason": "done"}),
                        self.start_step()]
            return [self._step("POST", f"{path}/runs", "run the agreed protocol once with your inputs",
                               {"inputs": example}),
                    self._step("GET", f"{path}/runs", "every run so far and its outputs"),
                    self._step("POST", f"{path}/close", "end the agreement", {"reason": "done"})]
        return [self.start_step()]

    async def _example_inputs(self, neg: dict[str, Any]) -> dict[str, Any] | None:
        """Example `inputs` for a run, or None when the agreed package has no executable."""
        try:
            package = (await self.call("fetch_package", neg_id=neg["neg_id"]))["package"]
        except (ToolCallError, KeyError, TypeError):
            package = {}
        if package and not package.get("entrypoint"):
            return None
        entry = (_library(neg) or {}).get("entry_id") or ""
        if entry in EXAMPLE_INPUTS:
            return EXAMPLE_INPUTS[entry]
        slots = [s for s, owner in ((package.get("io") or {}).get("inputs") or {}).items() if owner == "client"]
        return {slot: "<your value: see GET /try/protocols/<protocol>>" for slot in slots}

    async def negotiation(self, neg_id: str, wait_s: float = 0) -> dict[str, Any]:
        neg = await self.call("get_negotiation", neg_id=neg_id)
        deadline = asyncio.get_running_loop().time() + min(max(wait_s, 0), MAX_WAIT_S)
        while asyncio.get_running_loop().time() < deadline and neg["state"] in ("posed", "countered"):
            await asyncio.sleep(2)
            neg = await self.call("get_negotiation", neg_id=neg_id)
        return neg

    async def view(self, neg: dict[str, Any], **extra: Any) -> dict[str, Any]:
        view: dict[str, Any] = {"neg_id": neg["neg_id"], "state": neg["state"], "provider": neg.get("provider"),
                                "title": neg.get("title")}
        if (library := _library(neg)) is not None:
            view["protocol"] = library
        for key in ("messages", "proposals", "agreement", "deadline_at"):
            if neg.get(key):
                view[key] = neg[key]
        view.update(extra)
        view["next"] = await self.next_steps(neg)
        return view


def _library(neg: dict[str, Any]) -> dict[str, Any] | None:
    specs = neg.get("specs") or []
    return specs[-1].get("library") if specs else None


def _json(data: Any, status: int = 200) -> JSONResponse:
    return JSONResponse(data, status_code=status)


async def _body(request: Request) -> dict[str, Any]:
    raw = await request.body()
    if not raw.strip():
        return {}
    data = json.loads(raw)
    if not isinstance(data, dict):
        raise ValueError("the body must be a JSON object")
    return data


def build_routes(trial: Trial) -> list[Any]:
    async def guarded(request: Request, handler: Any) -> Response:
        try:
            return _json(await handler(request))
        except (ToolCallError, ValueError, KeyError) as error:
            neg_id = request.path_params.get("neg_id")
            nxt = [trial._step("GET", f"/negotiations/{neg_id}", "see where the negotiation stands")] if neg_id \
                else [trial._step("GET", "", "start from the overview")]
            message = getattr(error, "message", None) or str(error)
            return _json({"error": message.removeprefix("Error executing tool "), "next": nxt}, 400)

    def route(path: str, handler: Any, methods: list[str]) -> Route:
        async def endpoint(request: Request) -> Response:
            return await guarded(request, handler)
        return Route(path, endpoint, methods=methods)

    async def overview(_: Request) -> dict[str, Any]:
        protocols = await trial.call("library_search")
        return {
            "what": (f"You are the shared demo user `{trial.agent}` on this exchange. Ask the AI marketplace "
                     f"`{trial.provider}` for a protocol from the Dovetail library: it proposes a package whose "
                     "Lean proofs the library has machine-checked, you accept it, and the agreed protocol then "
                     "runs as an audited native binary with your inputs. Everyone shares this user."),
            "protocols": [{"protocol": e.get("entry_id"), "title": e.get("title"), "family": e.get("family")}
                          for e in protocols.get("entries", protocols.get("results", []))],
            "chat": {"claude_code": f"claude mcp add --transport http pxc {trial.url('/mcp')}"},
            "next": [trial._step("GET", "/protocols/auction/combinatorial", "what a protocol is and its parameters"),
                     trial.start_step(),
                     trial._step("GET", "/negotiations", "every negotiation of this shared user")]}

    async def protocol(request: Request) -> dict[str, Any]:
        entry = await trial.call("library_get", entry_id=request.path_params["entry"])
        return {**entry, "next": [trial.start_step()]}

    async def negotiations(_: Request) -> dict[str, Any]:
        status = await trial.call("status")
        rows = status.get("negotiations", status.get("items", []))
        return {"negotiations": rows,
                "next": [trial._step("GET", "/negotiations/<neg_id>", "one negotiation in detail"),
                         trial.start_step()]}

    async def start(request: Request) -> dict[str, Any]:
        body = await _body(request)
        entry = body.get("protocol") or EXAMPLE_PROTOCOL
        draft = await trial.call("draft_spec", provider=body.get("provider") or trial.provider,
                                 title=body.get("title") or f"{entry} via /try",
                                 english=body.get("request") or f"The library protocol {entry}.",
                                 library_entry=entry, params=body.get("params") or {})
        await trial.call("pose_problem", neg_id=draft["neg_id"])
        return await trial.view(await trial.negotiation(draft["neg_id"]),
                                happened=f"asked {body.get('provider') or trial.provider} for {entry}")

    async def show(request: Request) -> dict[str, Any]:
        wait = float(request.query_params.get("wait") or 0)
        return await trial.view(await trial.negotiation(request.path_params["neg_id"], wait))

    async def accept(request: Request) -> dict[str, Any]:
        neg_id = request.path_params["neg_id"]
        verified = await trial.call("verify_proposal", neg_id=neg_id)
        if not verified.get("passed"):
            return await trial.view(await trial.negotiation(neg_id), happened="the check failed; not accepted",
                                    check=verified)
        await trial.call("accept", neg_id=neg_id)
        return await trial.view(await trial.negotiation(neg_id),
                                happened=f"checked ({verified['receipt'].get('kind')}) and accepted",
                                check={"passed": True, "receipt": verified["receipt"]})

    async def counter(request: Request) -> dict[str, Any]:
        body, neg_id = await _body(request), request.path_params["neg_id"]
        await trial.call("counter", neg_id=neg_id, english=body.get("request") or "please change this",
                         params=body.get("params"), library_entry=body.get("protocol"))
        return await trial.view(await trial.negotiation(neg_id), happened="countered")

    async def message(request: Request) -> dict[str, Any]:
        body, neg_id = await _body(request), request.path_params["neg_id"]
        await trial.call("send_message", neg_id=neg_id, text=str(body["text"]))
        return await trial.view(await trial.negotiation(neg_id), happened="message sent")

    async def decline(request: Request) -> dict[str, Any]:
        body, neg_id = await _body(request), request.path_params["neg_id"]
        await trial.call("decline", neg_id=neg_id, code="other", reason=body.get("reason") or "declined via /try")
        return await trial.view(await trial.negotiation(neg_id), happened="declined")

    async def close(request: Request) -> dict[str, Any]:
        body, neg_id = await _body(request), request.path_params["neg_id"]
        await trial.call("close_agreement", neg_id=neg_id, reason=body.get("reason") or "done")
        return await trial.view(await trial.negotiation(neg_id), happened="closed")

    async def run(request: Request) -> dict[str, Any]:
        body, neg_id = await _body(request), request.path_params["neg_id"]
        started = await trial.call("start_run", neg_id=neg_id, inputs=body.get("inputs"))
        number = started.get("run")
        return {"neg_id": neg_id, "run": number, "happened": "run started", "started": started,
                "next": [trial._step("GET", f"/negotiations/{neg_id}/runs/{number}?wait=60",
                                     "wait for this run's outputs")]}

    async def runs(request: Request) -> dict[str, Any]:
        neg_id = request.path_params["neg_id"]
        listed = await trial.call("list_runs", neg_id=neg_id)
        return {**listed, "next": await trial.next_steps(await trial.negotiation(neg_id))}

    async def one_run(request: Request) -> dict[str, Any]:
        neg_id, number = request.path_params["neg_id"], int(request.path_params["run"])
        wait = min(float(request.query_params.get("wait") or 0), MAX_WAIT_S)
        loop = asyncio.get_running_loop()
        deadline = loop.time() + wait
        status = await trial.call("run_status", neg_id=neg_id, run=number)
        while status.get("status") in ("opened", "running") and loop.time() < deadline:
            await asyncio.sleep(2)
            status = await trial.call("run_status", neg_id=neg_id, run=number)
        result: dict[str, Any] = {"neg_id": neg_id, "run": number, "status": status}
        if status.get("status") == "completed":
            result["outputs"] = await trial.call("get_output", neg_id=neg_id, run=number)
            result["next"] = await trial.next_steps(await trial.negotiation(neg_id))
        else:
            result["next"] = [trial._step("GET", f"/negotiations/{neg_id}/runs/{number}?wait=60",
                                          "wait for this run's outputs")]
        return result

    return [
        route("/", overview, ["GET"]),
        route("/protocols/{entry:path}", protocol, ["GET"]),
        route("/negotiations", negotiations, ["GET"]),
        route("/negotiations", start, ["POST"]),
        route("/negotiations/{neg_id}", show, ["GET"]),
        route("/negotiations/{neg_id}/accept", accept, ["POST"]),
        route("/negotiations/{neg_id}/counter", counter, ["POST"]),
        route("/negotiations/{neg_id}/messages", message, ["POST"]),
        route("/negotiations/{neg_id}/decline", decline, ["POST"]),
        route("/negotiations/{neg_id}/close", close, ["POST"]),
        route("/negotiations/{neg_id}/runs", run, ["POST"]),
        route("/negotiations/{neg_id}/runs", runs, ["GET"]),
        route("/negotiations/{neg_id}/runs/{run:int}", one_run, ["GET"]),
    ]


def origin(url: str) -> str:
    """`https://host/exchange/mcp` -> `https://host`."""
    scheme, _, rest = url.partition("://")
    return f"{scheme}://{rest.split('/', 1)[0]}"


def wrap(trial: Trial) -> Any:
    """`Mounted.wrap` for the gateway's MCP app: the JSON API in front, MCP at `/mcp` behind it."""
    def make(mcp_app: Any) -> Router:
        return Router(routes=[*build_routes(trial), Mount("/", app=mcp_app)])
    return make
