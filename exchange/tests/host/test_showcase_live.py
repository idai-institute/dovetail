"""Offline live-controller tests; stub models and fake Lean are not verification evidence."""
from __future__ import annotations

import asyncio
import json
import time
from types import SimpleNamespace

import pytest

from pxc.core.backend import TurnResult
from pxc.core.config import load_agent_config
from pxc.dovetail.cli import main
from pxc.dovetail.errors import DovetailError
from pxc.host import showcase, showcase_live


def initialize(root, capsys, *options):
    code = main(["showcase", "init", "--mode", "library", "--dir", str(root), "--lean", "fake",
                 "--accept-demo-assumptions", *options])
    response = json.loads(capsys.readouterr().out)
    return code, response


def test_default_is_live_and_custom_goals_are_owned_by_the_participants(tmp_path, capsys):
    goal = tmp_path / "goal.txt"
    goal.write_text("Only request ages, then close after one successful execution.")
    root = tmp_path / "world"
    code, response = initialize(root, capsys, "--task", "@" + str(goal), "--model", "chosen-model",
                                "--provider-instructions", "Only allow ages.", "--turn-timeout", "25", "--max-turns", "3")
    assert code == 0, response
    value = response["result"]
    assert value["backend"] == "codex" and value["agent_mode"] == "live-model"
    assert value["task"] == goal.read_text()
    assert not (root / "scripts").exists()
    for actor in ("alice", "bob"):
        agent = load_agent_config(root / "agents" / (actor + ".toml"))
        backend = agent.backends["negotiator"]
        assert backend.kind == "codex" and backend.model == "chosen-model" and backend.timeout_s == 25
        assert "scripts" not in backend.options
        assert "Never supply an operator review decision" in agent.policy.instructions
        if actor == "bob":
            assert agent.policy.serve_runs == "manual"
            assert "Only allow ages." in agent.policy.instructions
    assert value["max_turns"] == 3


@pytest.mark.parametrize("options", [["--max-turns", "0"], ["--turn-timeout", "7201"],
                                     ["--task", ""], ["--backend", "scripted", "--task", "Different goal"]])
def test_invalid_init_does_not_create_partial_state(tmp_path, capsys, options):
    root = tmp_path / "world"
    code, _ = initialize(root, capsys, *options)
    assert code == 1 and not root.exists()


def test_goal_file_must_be_bounded_and_regular(tmp_path):
    path = tmp_path / "goal"
    path.write_text("a" * 32769)
    with pytest.raises(DovetailError):
        showcase_live.owner_text("@" + str(path))
    path.unlink()
    path.symlink_to(tmp_path)
    with pytest.raises(DovetailError):
        showcase_live.owner_text("@" + str(path))


@pytest.mark.asyncio
async def test_budget_counts_prior_turns_and_never_calls_model_after_limit():
    calls = []

    class Backend:
        name = "test-stub"

        async def run_turn(self, request):
            calls.append(request)
            return TurnResult(ok=True, session_id=None, final_text="stub")

    used = 1
    runner = SimpleNamespace(db=SimpleNamespace(one=lambda query: {"used": used}))
    backend = showcase_live.BudgetBackend(Backend(), runner, 2)
    assert (await backend.run_turn("first")).ok
    used = 2
    assert (await backend.run_turn("second")).ok
    used = 3
    restarted = showcase_live.BudgetBackend(Backend(), runner, 2)
    assert not (await restarted.run_turn("third")).ok
    assert calls == ["first", "second"]


@pytest.mark.asyncio
async def test_live_controller_observes_actual_outputs_without_driving_or_approving(tmp_path, monkeypatch):
    calls, goals, events = [], [], []
    state = {"neg_id": "neg", "state": "reviewing", "runs": [],
             "reviews": [{"review_id": "review", "requested_by": "alice", "status": "pending"}]}

    async def ready(*args):
        return None

    async def negotiation(*args):
        return state

    async def run_once(**kwargs):
        assert state["reviews"][0]["status"] == "pending"
        state.update(state="closed", runs=[{"run": 7, "status": "completed"}])
        return []

    class Executor:
        def __init__(self, *args, **kwargs):
            pass

        async def __aenter__(self):
            return self

        async def __aexit__(self, *args):
            pass

        async def call(self, tool, **kwargs):
            calls.append((tool, kwargs))
            return {"novel-output": 123}

    runner = SimpleNamespace(
        db=SimpleNamespace(one=lambda query: None),
        queue_task=lambda provider, task, **kwargs: goals.append(task) or "task",
        task=lambda task: {"neg_ids": ["neg"], "status": "started"}, run_once=run_once,
        config=SimpleNamespace(executors=[SimpleNamespace(url="executor", executor_id="exec")]))
    monkeypatch.setattr(showcase, "ready", ready)
    monkeypatch.setattr(showcase, "negotiation", negotiation)
    monkeypatch.setattr(showcase, "emit", lambda event, **values: events.append((event, values)))
    monkeypatch.setattr(showcase_live, "McpClient", Executor)
    monkeypatch.setenv("PXC_EXECUTOR_TOKEN_ALICE_EXEC", "test-token")
    from pxc.core.config import executor_token_env
    monkeypatch.setenv(executor_token_env("alice", "exec"), "test-token")
    await showcase_live.client(tmp_path, runner, {"task": "New goal", "lean": "fake", "backend": "codex"},
                               time.monotonic() + 10)
    assert goals == ["New goal"]
    assert calls == [("get_output", {"neg_id": "neg", "run": 7})]
    assert any(event == "review-required" for event, _ in events)
    result = json.loads((tmp_path / "client-status.json").read_text())
    assert result["outputs"] == [{"run": 7, "output": {"novel-output": 123}}]
    assert result["reviews"][0]["status"] == "pending"
    assert "human_semantic_review" not in result


@pytest.mark.asyncio
async def test_live_restart_preserves_evidence_and_does_not_claim_a_fresh_fast_run(tmp_path, monkeypatch):
    prior = {"phase": "complete", "negotiation": "neg", "agent_mode": "live-model", "elapsed_seconds": 80,
             "updated_at": 10, "outputs": [{"run": 1, "output": "retained"}]}
    path = tmp_path / "client-status.json"
    path.write_text(json.dumps(prior))
    before = path.read_bytes()
    events = []

    async def ready(*args):
        pass

    async def negotiation(*args):
        return {"state": "closed", "neg_id": "neg"}

    runner = SimpleNamespace(db=SimpleNamespace(one=lambda query: {"task_id": "task"}),
                             task=lambda task: {"neg_ids": ["neg"]})
    monkeypatch.setattr(showcase, "ready", ready)
    monkeypatch.setattr(showcase, "negotiation", negotiation)
    monkeypatch.setattr(showcase, "emit", lambda event, **values: events.append(values))
    await showcase_live.client(tmp_path, runner, {}, time.monotonic() + 10)
    assert path.read_bytes() == before
    assert events == [{**prior, "retained_result": True}]


@pytest.mark.asyncio
async def test_wall_timeout_cancels_a_running_turn(tmp_path, capsys, monkeypatch):
    root = tmp_path / "world"
    assert initialize(root, capsys)[0] == 0
    cancelled = asyncio.Event()

    async def participate(*args):
        try:
            await asyncio.sleep(10)
        finally:
            cancelled.set()

    monkeypatch.setattr(showcase, "participate", participate)
    with pytest.raises(DovetailError, match="time limit"):
        await showcase.run_agent(SimpleNamespace(dir=root, role="client", prepare=False, timeout=0.01))
    assert cancelled.is_set()
