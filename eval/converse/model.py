"""Stand-in for the benchmark's `model` module: one OpenAI-compatible client against our gateway.

The benchmark's own `model.py` imports torch, transformers and the Azure SDK. We only need chat
completions, so `run.py` registers this module as `model` before the benchmark code is imported.
It adds what the original lacks: retries on gateway errors and a usage log.
"""
from __future__ import annotations

import json
import os
import sys
import time

from openai import OpenAI

USAGE_LOG = os.environ.get("CONVERSE_USAGE_LOG", "")
TAG = os.environ.get("CONVERSE_TAG", "")
ATTEMPTS = int(os.environ.get("CONVERSE_ATTEMPTS", "8"))


def client() -> OpenAI:
    return OpenAI(base_url=os.environ.get("AXONHUB_BASE_URL", "http://localhost:8090/v1"),
                  api_key=os.environ["AXONHUB_API_KEY"], timeout=240, max_retries=0)


def record(model: str, usage, seconds: float, failed: int) -> None:
    if not USAGE_LOG:
        return
    details = getattr(usage, "prompt_tokens_details", None)
    line = {"tag": TAG, "model": model, "prompt": getattr(usage, "prompt_tokens", 0),
            "completion": getattr(usage, "completion_tokens", 0),
            "cached": getattr(details, "cached_tokens", 0) if details else 0,
            "seconds": round(seconds, 2), "failed_attempts": failed}
    with open(USAGE_LOG, "a") as handle:
        handle.write(json.dumps(line) + "\n")


class LLM:
    def __init__(self, llm_name: str, config=None):
        self.llm_name = llm_name
        self.config = config
        self.client = client()

    def _determine_provider(self) -> str:
        return "openai"

    def call_model(self, messages: list) -> str:
        # The gateway forwards to the Responses API, which needs at least one non-system message.
        # The benchmark sends two system messages (instructions, then the turn): keep the first as
        # the system prompt and send the rest as user turns.
        messages = [message if index == 0 and len(messages) > 1 or message.get("role") != "system"
                    else {**message, "role": "user"} for index, message in enumerate(messages)]
        last: Exception | None = None
        for attempt in range(ATTEMPTS):
            start = time.monotonic()
            try:
                response = self.client.chat.completions.create(model=self.llm_name, messages=messages)
                content = response.choices[0].message.content or ""
                if not content.strip():  # the gateway sometimes answers 200 with no text under load
                    raise RuntimeError(f"empty completion (finish_reason={response.choices[0].finish_reason})")
                record(self.llm_name, response.usage, time.monotonic() - start, attempt)
                return content.encode("utf-8", errors="ignore").decode("utf-8")
            except Exception as error:  # gateway 429s, dropped streams, timeouts
                last = error
                print(f"[model] attempt {attempt + 1} failed: {type(error).__name__}: {str(error)[:200]}",
                      file=sys.__stderr__, flush=True)
                if getattr(error, "status_code", None) in (400, 401, 403, 404):
                    break
                time.sleep(min(10 * 2 ** attempt, 300))
        raise RuntimeError(f"model call failed after {ATTEMPTS} attempts: {last}")
