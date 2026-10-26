"""The parts of the thesis's `simlab/agency/backends.py` that the coder clients (clients.py) need.

Vendored from thesis lab/simlab/agency/backends.py (see VENDORED.md). Kept as in the thesis: `Price`, `PRICES`,
`usage_counts`, `RunAborted`, `SpendLimit`, `BackendFailure`, `CostTracker`, `Cache`. Adapted (marked `pxc:`):
- `_post` uses `httpx2` (the HTTP client this project depends on) instead of `httpx`;
- `CACHE_DIR` is under the project's `state/` instead of the thesis's `lab/runs/`;
- `load_env_keys` loads the project's `.env` through `pxc.core.config.load_env` (no python-dotenv), without
  overriding variables already set.

Live calls go through an append-only cache (first answer wins, so a run replays exactly) and a spending cap.

The bill uses what each response reports: how much input was new, read from the provider's prompt cache, or written
to it (`usage_counts` reads OpenAI Responses, Chat Completions, DeepSeek, Anthropic and Jev usage), and a provider's
own cost figure when it gives one (OpenRouter's `usage.cost`). Each call is priced when it is made. Prices, $ per
million tokens:
- gpt-5-mini: $0.25 input, $0.025 cached, $2.00 output (2026-10-01).
- gpt-6-luna: $0.10 input, $0.01 cached, $0.125 cache write, $0.50 output (2026-10-08, from third-party price
  trackers; OpenAI's page could not be read).
- Jev: $0.042 input.
- Claude Opus 5.5 $4 / $20, Sonnet 5.5 $2 / $10, Haiku 5.5 $0.10 / $0.50 input / output (Anthropic's list,
  2026-10-06). Cache reads are 0.1x the input price and 5-minute writes 1.25x, by Anthropic's rule.

When a cached or cache-write price is unknown, those tokens are charged as plain input, and a model not listed at
all is charged at $2 / $8. So the budget is reached early rather than late, never late.
"""

from __future__ import annotations

import hashlib
import json
import threading
from dataclasses import dataclass, field
from pathlib import Path

from pxc.core.config import PROJECT_ROOT, load_env

CACHE_DIR = PROJECT_ROOT / "state" / ".cache"  # pxc: was lab/runs/.cache


@dataclass(frozen=True)
class Price:
    """$ per million tokens. A cache price of None is not known: those tokens are charged as plain input."""

    input: float
    output: float
    cached_input: float | None = None
    cache_write: float | None = None

    def usd(self, counts: dict[str, int]) -> float:
        cached = self.input if self.cached_input is None else self.cached_input
        write = self.input if self.cache_write is None else self.cache_write
        return (counts["fresh"] * self.input + counts["cached_input"] * cached + counts["cache_write"] * write
                + counts["output"] * self.output) / 1e6


def _anthropic(i: float, o: float) -> Price:
    return Price(i, o, cached_input=round(i * 0.1, 6), cache_write=round(i * 1.25, 6))


PRICES = {"gpt-5-mini": Price(0.25, 2.0, cached_input=0.025),
          "gpt-6-luna": Price(0.10, 0.50, cached_input=0.01, cache_write=0.125),
          "jev-latest": Price(0.042, 0.0),
          "claude-opus-5-5": _anthropic(4.0, 20.0), "claude-sonnet-5-5": _anthropic(2.0, 10.0),
          "claude-haiku-5-5": _anthropic(0.10, 0.50)}
UNKNOWN_PRICE = Price(2.0, 8.0)


def usage_counts(usage: dict) -> dict[str, int]:
    """One response's token counts, whatever the provider's format: input that was new (`fresh`), read from the
    provider's prompt cache (`cached_input`) or written to it (`cache_write`), and `output`."""
    out = int(usage.get("output_tokens", usage.get("completion_tokens", 0)) or 0)
    if "cache_read_input_tokens" in usage or "cache_creation_input_tokens" in usage:  # Anthropic: input excludes them
        read, write = int(usage.get("cache_read_input_tokens") or 0), int(usage.get("cache_creation_input_tokens") or 0)
        return {"fresh": int(usage.get("input_tokens") or 0), "cached_input": read, "cache_write": write, "output": out}
    if "prompt_cache_hit_tokens" in usage:  # DeepSeek: hits and misses
        return {"fresh": int(usage.get("prompt_cache_miss_tokens") or 0),
                "cached_input": int(usage["prompt_cache_hit_tokens"] or 0), "cache_write": 0, "output": out}
    total = int(usage.get("input_tokens", usage.get("prompt_tokens", 0)) or 0)  # OpenAI: input includes the cache
    details = usage.get("input_tokens_details") or usage.get("prompt_tokens_details") or {}
    read, write = int(details.get("cached_tokens") or 0), int(details.get("cache_write_tokens") or 0)
    return {"fresh": max(0, total - read - write), "cached_input": read, "cache_write": write, "output": out}


class RunAborted(BaseException):
    """Stop the run now, at the last complete phase (see runner.Simulation.run). A BaseException on purpose: agent
    code and the agent layer catch ordinary exceptions, and must never swallow this and carry on with a default."""


class SpendLimit(RunAborted):
    """The run's API budget is used up. Resume with a larger budget: cached answers replay for free."""


class BackendFailure(RunAborted):
    """An LLM or judge API kept failing (after retries)."""


def _post(url: str, body: dict, key: str, timeout: float, who: str, attempts: int = 4, headers: dict | None = None):
    """POST with retries on rate limits, server errors and network errors; then give up with BackendFailure. The key
    goes in a bearer header unless `headers` are given (e.g. Anthropic's x-api-key)."""
    import time

    import httpx2 as httpx  # pxc: httpx2 is this project's HTTP client (the thesis imports httpx)

    last = ""
    for attempt in range(attempts):
        try:
            r = httpx.post(url, json=body, headers=headers or {"Authorization": f"Bearer {key}"}, timeout=timeout)
        except httpx.HTTPError as e:
            last = f"{type(e).__name__}: {e}"
        else:
            if r.status_code == 200:
                return r.json()
            last = f"HTTP {r.status_code}: {r.text[:300]}"
            if r.status_code not in (408, 409, 429) and r.status_code < 500:
                break  # a request error: retrying will not help
        time.sleep(min(30, 2 ** attempt))
    raise BackendFailure(f"{who} failed: {last}")


@dataclass
class CostTracker:
    """What the run has spent, call by call, from each response's own usage report (see usage_counts and Price)."""

    max_usd: float = 0.10
    tokens: dict[str, dict[str, int]] = field(default_factory=dict)  # model -> fresh, cached_input, cache_write, output
    spent: dict[str, float] = field(default_factory=dict)  # model -> $
    reported: dict[str, int] = field(default_factory=dict)  # model -> calls whose cost the provider stated itself
    calls: dict[str, int] = field(default_factory=dict)
    cached: int = 0  # answers replayed from our own cache (free)
    lock: threading.Lock = field(default_factory=threading.Lock, repr=False)

    def add_usage(self, model: str, usage: dict) -> float:
        """Count one call from its usage report; its cost is the provider's figure if it gave one, else our prices."""
        counts = usage_counts(usage)
        cost = usage.get("cost")
        reported = isinstance(cost, (int, float)) and not isinstance(cost, bool)
        usd = float(cost) if reported else PRICES.get(model, UNKNOWN_PRICE).usd(counts)  # type: ignore[arg-type]
        with self.lock:
            t = self.tokens.setdefault(model, {"fresh": 0, "cached_input": 0, "cache_write": 0, "output": 0})
            for k, v in counts.items():
                t[k] += v
            self.spent[model] = self.spent.get(model, 0.0) + usd
            self.reported[model] = self.reported.get(model, 0) + reported
            self.calls[model] = self.calls.get(model, 0) + 1
        return usd

    def add(self, model: str, inp: int, out: int) -> None:
        """A call whose usage says only input and output tokens (no cache information)."""
        self.add_usage(model, {"input_tokens": inp, "output_tokens": out})

    @property
    def usd(self) -> float:
        return sum(self.spent.values())

    def check(self) -> None:
        if self.usd >= self.max_usd:
            raise SpendLimit(f"API budget of ${self.max_usd:.2f} reached (spent ${self.usd:.4f})")

    def summary(self) -> dict:
        return {"usd": round(self.usd, 6), "max_usd": self.max_usd, "calls": dict(self.calls), "cached": self.cached,
                "by_model": {m: {"usd": round(self.spent.get(m, 0.0), 6), "provider_reported_calls": self.reported.get(m, 0)}
                             for m in self.calls},
                "tokens": {m: {"input": t["fresh"] + t["cached_input"] + t["cache_write"], **t}
                           for m, t in self.tokens.items()}}


class Cache:
    """Append-only JSONL cache; the first value written for a key wins (later duplicates are ignored on reload)."""

    def __init__(self, name: str, folder: Path = CACHE_DIR):
        folder.mkdir(parents=True, exist_ok=True)
        self.path = folder / f"{name}.jsonl"
        self.lock = threading.Lock()
        self.data: dict[str, dict] = {}
        if self.path.exists():
            for line in self.path.read_text().splitlines():
                if line.strip():
                    row = json.loads(line)
                    self.data.setdefault(row["key"], row["value"])

    @staticmethod
    def key(payload: dict) -> str:
        return hashlib.sha256(json.dumps(payload, sort_keys=True, ensure_ascii=False).encode()).hexdigest()

    def get(self, key: str) -> dict | None:
        return self.data.get(key)

    def put(self, key: str, value: dict) -> None:
        with self.lock:
            if key in self.data:
                return
            self.data[key] = value
            with open(self.path, "a") as f:
                f.write(json.dumps({"key": key, "value": value}, ensure_ascii=False) + "\n")


def load_env_keys() -> None:
    """Load API keys from the project's .env (never printed). pxc: through pxc.core.config.load_env, which does not
    override variables already set (the thesis's python-dotenv call did)."""
    load_env()
