from pxbench.agents import Brain

from pxc.core.backend import McpServerSpec, TurnResult


class Flaky:
    def __init__(self, errors):
        self.errors = list(errors)
        self.requests = []

    async def run_turn(self, request):
        self.requests.append(request)
        if self.errors:
            return TurnResult(ok=False, session_id="s1", final_text="", error=self.errors.pop(0),
                              usage={"input_tokens": 10})
        return TurnResult(ok=True, session_id="s1", final_text="done", usage={"input_tokens": 10})


def _brain(tmp_path, errors, **kw):
    brain = Brain("alice", "m", tmp_path, "sys", McpServerSpec(name="x", transport="stdio", command="true"),
                  upstream_backoff_s=0, **kw)
    brain.backend = Flaky(errors)
    return brain


async def test_upstream_failures_are_retried_resuming_the_session(tmp_path):
    brain = _brain(tmp_path, ["Reconnecting... 5/5 (stream disconnected before completion)", "429 Too Many Requests"])
    result = await brain.turn("hello", session_key="k")
    assert result.ok and len(brain.upstream_failures) == 2
    first, *retries = brain.backend.requests
    assert first.resume_session_id is None and all(r.resume_session_id == "s1" for r in retries)
    assert "model-provider error" in retries[0].prompt and retries[0].prompt.endswith("hello")
    assert brain.usage["input_tokens"] == 30  # every attempt is counted


async def test_other_failures_and_exhausted_budgets_are_returned(tmp_path):
    brain = _brain(tmp_path, ["codex exited with 1: bad prompt"])
    assert not (await brain.turn("hello", session_key="k")).ok and len(brain.backend.requests) == 1
    brain = _brain(tmp_path, ["503 Service Unavailable"] * 5, max_upstream_attempts=3)
    assert not (await brain.turn("hello", session_key="k")).ok and len(brain.backend.requests) == 3
