"""Coders: the models that rewrite an agent's rules, one tool-calling turn at a time.

A coder is separate from the agent's mind (the `llm` that decides and answers escalations): it is the `coder:` of
the agents file's `backends:`, and its edit tools are the ones its family was trained on (registry.py). The loop
lives in workbench.py; a coder only answers one turn: `turn(system, user, history, tools) -> Reply`, where history
holds the earlier turns with their tool calls and results, in a provider-neutral form.

- `FakeCoder`: scripted turns, for tests. `OfflineCoder`: declines (no edit), marked offline. `NoCoder`: stops the
  run if a revision is needed and no coder was chosen.
- `ResponsesCoder`: OpenAI's Responses API with function tools, stateless (store: false; the encrypted reasoning
  items are sent back each turn, so reasoning carries over and the whole request is in the body). OpenAI's models
  need it: gpt-6-luna refuses function tools with reasoning on Chat Completions.
- `ChatCoder`: Chat Completions with function tools, for OpenAI-compatible endpoints (DeepSeek, OpenRouter,
  Qwen/DashScope, Z.ai GLM, Moonshot Kimi, MiniMax): PROVIDERS gives each one's URL and key variable.
- `AnthropicCoder`: the Messages API, with the text editor declared natively. Minimal and not verified here.

An in-house loop rather than the OpenAI Agents SDK: every request is one plain HTTP body, so the append-only Cache
(keyed by that body; first answer wins) replays a whole tool loop exactly, CostTracker checks the budget before each
uncached request, failures raise RunAborted subclasses, and nothing is traced or uploaded.

A history entry {"user": text} is a later prompt, sent as a user message, so a resumed session (backend.py) replays
its earlier turns exactly and continues. `check_coder` holds make_coder's refusals so the backend can run them before
any key is looked up.
"""

from __future__ import annotations

import json
import os
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from .support import BackendFailure, Cache, CostTracker, RunAborted, _post, load_env_keys
from .registry import CoderSpec, coder_spec, require_verified
from .tools import ToolSpec

DEFAULT_CODER = "openai:gpt-6-luna"


@dataclass
class ToolCall:
    id: str
    name: str
    arguments: str  # the JSON text exactly as the model sent it


@dataclass
class Reply:
    text: str
    calls: list[ToolCall]
    native: Any = None  # the assistant message as the provider returned it, sent back as is on the next request
    cached: bool = False
    offline: bool = False
    usage: dict = field(default_factory=dict)


class Coder:
    """One turn of a coding model. `name` is the backend ("openai:gpt-6-luna"); `spec` its registry entry;
    `allow_unverified` marks a live coder chosen on purpose although its edit format is not verified yet."""

    allow_unverified = False

    def __init__(self, name: str, spec: CoderSpec | None = None):
        self.name = name
        self.spec = spec or coder_spec(name)

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        raise NotImplementedError


class FakeCoder(Coder):
    """Scripted turns, used in order. Each is a str (a final answer, no tool call), a list of (tool, arguments)
    pairs, or {"text": ..., "calls": [(tool, arguments), ...]}. The requests it got are kept in `requests`."""

    def __init__(self, script: list, model: str = "gpt-6-luna"):
        super().__init__(f"fake:{model}")
        self.script, self.requests = list(script), []

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        self.requests.append({"system": system, "user": user, "history": json.loads(json.dumps(_plain(history))),
                              "tools": [t.name for t in tools]})
        if not self.script:
            raise RuntimeError("FakeCoder has no turns left")
        step = self.script.pop(0)
        if isinstance(step, str):
            return Reply(step, [])
        text, calls = (step.get("text", ""), step.get("calls", [])) if isinstance(step, dict) else ("", step)
        n = len(self.requests)
        return Reply(text, [ToolCall(f"call_{n}_{i}", name, args if isinstance(args, str) else json.dumps(args))
                            for i, (name, args) in enumerate(calls)])


class OfflineCoder(Coder):
    """The stand-in when not live: edits nothing, so the revision is declined (and marked offline). Its format is
    the configured coder's, so previews and records show the prompt and tools that coder would get."""

    def __init__(self, model: str = DEFAULT_CODER):
        super().__init__("offline", coder_spec(model))

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        return Reply("", [], offline=True)


class NoCoder(Coder):
    def __init__(self):
        super().__init__("none", coder_spec(DEFAULT_CODER))

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        raise RunAborted("a coder was needed (a code revision) but this run has none: name one as `coder:` in the "
                         "agents file's backends, or pass Backends.offline() to accept marked stand-ins")


@dataclass(frozen=True)
class Provider:
    api: str  # "responses" (OpenAI Responses) | "chat" (Chat Completions) | "anthropic" (Messages)
    url: str
    key_env: str
    extra: dict = field(default_factory=dict)  # added to every request body


PROVIDERS = {
    "openai": Provider("responses", "https://api.openai.com/v1/responses", "OPENAI_API_KEY",
                       {"reasoning": {"effort": "low"}}),
    "anthropic": Provider("anthropic", "https://api.anthropic.com/v1/messages", "ANTHROPIC_API_KEY"),
    "deepseek": Provider("chat", "https://api.deepseek.com/chat/completions", "DEEPSEEK_API_KEY"),
    "openrouter": Provider("chat", "https://openrouter.ai/api/v1/chat/completions", "OPENROUTER_API_KEY"),
    "dashscope": Provider("chat", "https://dashscope-intl.aliyuncs.com/compatible-mode/v1/chat/completions",
                          "DASHSCOPE_API_KEY"),
    "zai": Provider("chat", "https://api.z.ai/api/paas/v4/chat/completions", "ZAI_API_KEY"),
    "moonshot": Provider("chat", "https://api.moonshot.ai/v1/chat/completions", "MOONSHOT_API_KEY"),
    "minimax": Provider("chat", "https://api.minimax.io/v1/chat/completions", "MINIMAX_API_KEY"),
    # A local AxonHub gateway (AXONHUB_BASE_URL, default http://localhost:8090/v1): OpenAI models over its
    # Responses API (Codex's freeform apply_patch), Claude models over its Anthropic Messages API (native editor).
    "axonhub": Provider("responses", os.environ.get("AXONHUB_BASE_URL", "http://localhost:8090/v1") + "/responses",
                        "AXONHUB_API_KEY", {"reasoning": {"effort": "high"}}),
    "axonhub-anthropic": Provider("anthropic",
                                  os.environ.get("AXONHUB_BASE_URL", "http://localhost:8090/v1") + "/messages",
                                  "AXONHUB_API_KEY", {"max_tokens": 32000}),  # thinking can fill 16k (X6 pilot)
}

Post = Callable[..., dict]


class _LiveCoder(Coder):
    def __init__(self, name: str, tracker: CostTracker, provider: Provider, *, key: str = "",
                 cache: Cache | None = None, post: Post = _post):
        super().__init__(name)
        self.tracker, self.provider, self.key, self.post = tracker, provider, key, post
        self.model = name.partition(":")[2]  # as the provider names it ("deepseek/deepseek-chat" on OpenRouter)
        self.cache = cache or Cache(f"coder-{name.partition(':')[0]}")

    def _ask(self, body: dict, headers: dict | None = None) -> tuple[dict, bool]:
        """The provider's answer to this exact body, from the cache if it was asked before (then free)."""
        key = Cache.key(body)
        hit = self.cache.get(key)
        if hit is not None:
            self.tracker.cached += 1
            return hit, True
        self.tracker.check()
        data = self.post(self.provider.url, body, self.key, getattr(self, "timeout_s", 300), self.name, headers=headers)
        value = self._keep(data)
        self.tracker.add_usage(self.spec.model, value["usage"])
        self.cache.put(key, value)
        return value, False

    def _keep(self, data: dict) -> dict:
        raise NotImplementedError


class ResponsesCoder(_LiveCoder):
    """OpenAI's Responses API, stateless: nothing is stored server-side; each turn sends the brief, every earlier
    output item (reasoning encrypted, messages, function calls) and the tool results."""

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        freeform = {t.name for t in tools if t.freeform and self.spec.format.delivery == "freeform"}
        items: list[dict] = [{"role": "user", "content": user}]
        for h in history:
            if "user" in h:  # a later prompt (a resumed session)
                items.append({"role": "user", "content": h["user"]})
                continue
            items += h.get("native") or _responses_items(h, freeform)
            items += [{"type": "custom_tool_call_output" if c["name"] in freeform else "function_call_output",
                       "call_id": c["id"], "output": c["output"]} for c in h["calls"]]
        body = {"model": self.model, **self.provider.extra, "instructions": system, "input": items,
                "tools": [_responses_tool(t, t.name in freeform) for t in tools],
                "store": False, "include": ["reasoning.encrypted_content"]}
        value, cached = self._ask(body)
        output = value["output"]
        text = "\n".join(c.get("text", "") for i in output if i.get("type") == "message" for c in i.get("content", [])
                         if c.get("type") == "output_text")
        calls = [ToolCall(i["call_id"], i["name"], i.get("arguments") or "{}") if i["type"] == "function_call"
                 else ToolCall(i["call_id"], i["name"], json.dumps({"input": i.get("input", "")}))  # freeform: raw text
                 for i in output if i.get("type") in ("function_call", "custom_tool_call")]
        return Reply(text, calls, output, cached, usage=value["usage"])

    def _keep(self, data: dict) -> dict:
        if not isinstance(data.get("output"), list):
            raise BackendFailure(f"{self.name} returned no output: {json.dumps(data)[:300]}")
        kept = []  # only what is sent back as input next turn
        for i in data["output"]:
            if i.get("type") == "reasoning":
                kept.append({k: i[k] for k in ("type", "id", "summary", "encrypted_content") if k in i})
            elif i.get("type") == "message":
                kept.append({"type": "message", "role": "assistant", "content": [
                    {"type": "output_text", "text": c.get("text", "")} for c in i.get("content", [])
                    if c.get("type") == "output_text"]})
            elif i.get("type") == "function_call":
                kept.append({k: i[k] for k in ("type", "call_id", "name", "arguments") if k in i})
            elif i.get("type") == "custom_tool_call":
                kept.append({k: i[k] for k in ("type", "call_id", "name", "input") if k in i})
        return {"output": kept, "usage": data.get("usage", {})}


class ChatCoder(_LiveCoder):
    """OpenAI Chat Completions (and compatible endpoints) with function tools."""

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        messages: list[dict] = [{"role": "system", "content": system}, {"role": "user", "content": user}]
        for h in history:
            if "user" in h:  # a later prompt (a resumed session)
                messages.append({"role": "user", "content": h["user"]})
                continue
            messages.append(h.get("native") or _chat_message(h))
            messages += [{"role": "tool", "tool_call_id": c["id"], "content": c["output"]} for c in h["calls"]]
        body = {"model": self.model, **self.provider.extra, "messages": messages, "tools": [t.openai() for t in tools]}
        value, cached = self._ask(body)
        msg = value["message"]
        calls = [ToolCall(c["id"], c["function"]["name"], c["function"].get("arguments") or "{}")
                 for c in msg.get("tool_calls") or []]
        return Reply(msg.get("content") or "", calls, msg, cached, usage=value["usage"])

    def _keep(self, data: dict) -> dict:
        try:
            msg = data["choices"][0]["message"]
        except (KeyError, IndexError, TypeError):
            raise BackendFailure(f"{self.name} returned no message: {json.dumps(data)[:300]}") from None
        kept = {"role": "assistant", "content": msg.get("content")}  # only what may be sent back (not reasoning)
        if msg.get("tool_calls"):
            kept["tool_calls"] = [{"id": c["id"], "type": "function", "function": {
                "name": c["function"]["name"], "arguments": c["function"].get("arguments") or "{}"}}
                for c in msg["tool_calls"]]
        return {"message": kept, "usage": data.get("usage", {})}


class AnthropicCoder(_LiveCoder):
    """Anthropic's Messages API, the text editor declared natively (schema-less). Not verified here."""

    def turn(self, system: str, user: str, history: list[dict], tools: list[ToolSpec]) -> Reply:
        messages: list[dict] = [{"role": "user", "content": user}]
        for h in history:
            if "user" in h:  # a later prompt (a resumed session), merged into a user message that ends the turn
                if messages[-1]["role"] == "user" and isinstance(messages[-1]["content"], list):  # tool results
                    messages[-1]["content"].append({"type": "text", "text": h["user"]})
                else:
                    messages.append({"role": "user", "content": [{"type": "text", "text": h["user"]}]})
                continue
            messages.append({"role": "assistant", "content": h.get("native") or _anthropic_content(h)})
            if h["calls"]:  # a final answer (no calls) is followed by the next prompt, not by empty results
                messages.append({"role": "user", "content": [
                    {"type": "tool_result", "tool_use_id": c["id"], "content": c["output"], "is_error": c["error"]}
                    for c in h["calls"]]})
        body = {"model": self.model, "max_tokens": 16000, **self.provider.extra, "system": system,
                "messages": messages, "tools": [t.anthropic() for t in tools]}
        value, cached = self._ask(body, {"x-api-key": self.key, "anthropic-version": "2023-06-01"})
        content = value["content"]
        text = "\n".join(b["text"] for b in content if b.get("type") == "text")
        calls = [ToolCall(b["id"], b["name"], json.dumps(b.get("input", {}))) for b in content if b.get("type") == "tool_use"]
        return Reply(text, calls, content, cached, usage=value["usage"])

    def _keep(self, data: dict) -> dict:
        if not isinstance(data.get("content"), list):
            raise BackendFailure(f"{self.name} returned no content: {json.dumps(data)[:300]}")
        return {"content": data["content"], "usage": data.get("usage", {}), "stop_reason": data.get("stop_reason")}


def _responses_tool(t: ToolSpec, freeform: bool) -> dict:
    """A tool as the Responses API declares it: freeform (custom, with its grammar) or a JSON-schema function."""
    if freeform and t.freeform:
        return {"type": "custom", "name": t.name, "description": t.freeform_description or t.description,
                "format": t.freeform}
    return {"type": "function", "name": t.name, "description": t.description, "parameters": t.parameters,
            "strict": False}


def _responses_items(h: dict, freeform: set[str] = frozenset()) -> list[dict]:  # type: ignore[assignment]
    items: list[dict] = ([{"type": "message", "role": "assistant", "content": [{"type": "output_text", "text": h["text"]}]}]
                         if h["text"] else [])
    for c in h["calls"]:
        if c["name"] in freeform:
            items.append({"type": "custom_tool_call", "call_id": c["id"], "name": c["name"],
                          "input": json.loads(c["arguments"]).get("input", "")})
        else:
            items.append({"type": "function_call", "call_id": c["id"], "name": c["name"], "arguments": c["arguments"]})
    return items


def _chat_message(h: dict) -> dict:
    msg: dict = {"role": "assistant", "content": h["text"] or None}
    if h["calls"]:
        msg["tool_calls"] = [{"id": c["id"], "type": "function", "function": {"name": c["name"],
                                                                              "arguments": c["arguments"]}}
                             for c in h["calls"]]
    return msg


def _anthropic_content(h: dict) -> list[dict]:
    blocks: list[dict] = [{"type": "text", "text": h["text"]}] if h["text"] else []
    for c in h["calls"]:
        try:
            args = json.loads(c["arguments"])
        except json.JSONDecodeError:
            args = {}
        blocks.append({"type": "tool_use", "id": c["id"], "name": c["name"], "input": args})
    return blocks


def _plain(history: list[dict]) -> list[dict]:
    return [{k: v for k, v in h.items() if k != "native"} for h in history]


def check_coder(name: str, *, allow_unverified: bool = False) -> tuple[CoderSpec, Provider]:
    """make_coder's refusals, split out so they run before any key is looked up: the registry must know the
    model and have verified its edit format (unless `allow_unverified`), the provider must be known, and Codex's
    freeform apply_patch needs the Responses API."""
    spec = coder_spec(name)
    if not allow_unverified:
        require_verified(spec)
    provider_name = name.partition(":")[0]
    provider = PROVIDERS.get(provider_name)
    if provider is None:
        raise ValueError(f"unknown coder provider {provider_name!r} in {name!r} (known: {sorted(PROVIDERS)})")
    if spec.format.delivery == "freeform" and provider.api != "responses":
        raise ValueError(f"coder {name!r}: its trained harness is Codex's freeform apply_patch, which is declared over "
                         f"the Responses API; provider {provider_name!r} speaks {provider.api}, so it is refused")
    return spec, provider


def make_coder(name: str, tracker: CostTracker, *, allow_unverified: bool = False,
               cache: Cache | None = None) -> Coder:
    """A live coder for "provider:model". Refused (before anything runs) if the registry does not know the model, or
    has not verified its edit format, unless `allow_unverified` (a run made to verify it). `cache` is where its
    answers are kept (default: Cache("coder-<provider>") under support.CACHE_DIR)."""
    spec, provider = check_coder(name, allow_unverified=allow_unverified)
    load_env_keys()
    key = os.environ.get(provider.key_env)
    if not key:
        raise RuntimeError(f"{provider.key_env} is not set (put it in the project's .env) for the coder {name!r}")
    cls = {"anthropic": AnthropicCoder, "responses": ResponsesCoder}.get(provider.api, ChatCoder)
    coder = cls(name, tracker, provider, key=key, cache=cache)
    coder.allow_unverified = allow_unverified
    return coder
