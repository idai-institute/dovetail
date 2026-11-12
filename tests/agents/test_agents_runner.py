import asyncio
import json
from pathlib import Path

import pytest

from pxc.agents.runner import AgentRunner, RunnerBusy, session_key_for
from pxc.core.mcp_client import McpClient

NEG_A = "ng_00000000000a"
NEG_B = "ng_00000000000b"


def _runner(make_config, exchange, fake_backend, clock, skills_root: Path, agent="bob", role="provider",
            options: str = "") -> AgentRunner:
    config, path = make_config(agent, role, options=options)
    return AgentRunner(config, path, backend_factory=lambda _cfg: fake_backend, clock=clock,
                       skills_root=skills_root, exchange_client=lambda _ep: McpClient(exchange.server))


async def test_events_become_one_turn_per_negotiation(make_config, exchange, fake_backend, clock, skills_root):
    exchange.negotiation(NEG_A, deadline_days=3)
    exchange.negotiation(NEG_B, state="countered", deadline_days=0.5)
    exchange.emit(NEG_A, "posed", "alice", spec_version=1, source_sha256="f" * 64)
    exchange.emit(NEG_A, "message", "alice", text="Please keep emails private.")
    exchange.emit(NEG_A, "message", "bob", text="ack")  # caused by us: no wake-up
    exchange.emit(NEG_B, "countered", "alice", spec_version=2)
    exchange.emit(NEG_B, "proposed", "bob", round=1)  # ours, and not a provider trigger anyway
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    records = await runner.run_once()
    assert [(r.neg_id, r.trigger, r.event_ids) for r in records] == [(NEG_A, "message", [1, 2]),
                                                                    (NEG_B, "countered", [4])]
    assert all(r.ok and r.resume_session_id is None for r in records)
    first = fake_backend.requests[0]
    assert first.session_key == f"bob:{NEG_A}:negotiator" and first.role == "negotiator"
    assert first.workspace == runner.paths.workspace and (first.workspace / "AGENTS.md").is_file()
    assert first.mcp_servers[0].args[-2:] == ["--config", str(runner.config_path)]
    assert first.extra["party_role"] == "provider" and first.extra["event_kinds"] == ["posed", "message"]
    assert first.extra["writable_dirs"] == [str(runner.paths.workspace.joinpath("mine").resolve())]
    assert "PROVIDER" in first.extra["system_prompt"]
    assert "alice: posed" in first.prompt and "Please keep emails private." in first.prompt
    assert "3d 0h 0m left" in first.prompt
    assert "12h 0m left" in fake_backend.requests[1].prompt
    assert runner.cursor("exchange-x") == 5
    assert runner.due_negotiations() == []


async def test_resume_ids_are_reused_and_cursor_persists(make_config, exchange, fake_backend, clock, skills_root):
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    [first] = await runner.run_once()
    assert first.session_id == "sess-1"
    assert runner.session(session_key_for("bob", NEG_A)) == "sess-1"

    # a new runner process: same state dir, nothing re-delivered, session resumed on new events
    again = _runner(make_config, exchange, fake_backend, clock, skills_root)
    assert await again.run_once() == []
    assert exchange.wait_calls[-1] == 1
    exchange.emit(NEG_A, "countered", "alice", spec_version=2)
    [second] = await again.run_once()
    assert second.resume_session_id == "sess-1" and fake_backend.requests[-1].resume_session_id == "sess-1"
    turns = again.db.all("SELECT trigger, resume_session_id FROM turns ORDER BY turn_id")
    assert [(t["trigger"], t["resume_session_id"]) for t in turns] == [("posed", None), ("countered", "sess-1")]


async def test_session_of_another_backend_kind_is_not_resumed(make_config, exchange, fake_backend, clock,
                                                              skills_root):
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    runner._set_session(session_key_for("bob", NEG_A), "codex", "th-old")
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")
    [record] = await runner.run_once()  # configured kind is "fake"
    assert record.resume_session_id is None and runner.session(session_key_for("bob", NEG_A), "fake") == "sess-1"


async def test_client_wakes_on_review_decision_by_its_human(make_config, exchange, fake_backend, clock,
                                                           skills_root):
    exchange.negotiation(NEG_A, state="reviewing")
    exchange.emit(NEG_A, "reviewing", "alice")
    exchange.emit(NEG_A, "review_decided", "human:alice", review_id="r1", decision="approved")
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root, agent="alice", role="client")
    [record] = await runner.run_once()
    assert record.trigger == "review_decided" and record.event_ids == [2]
    assert "human:alice: review_decided" in fake_backend.requests[0].prompt


async def test_failed_turns_retry_with_backoff_then_give_up(make_config, exchange, fake_backend, clock,
                                                            skills_root):
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root,
                     options='options = { max_attempts = 3, retry_backoff_s = 60 }')
    fake_backend.fail_next = 1
    [failed] = await runner.run_once()
    assert not failed.ok and runner.pending_events("exchange-x", NEG_A)[0]["attempts"] == 1
    assert await runner.run_once() == []  # not due yet
    clock.advance(seconds=61)
    [ok] = await runner.run_once()
    retry_prompt = fake_backend.requests[-1].prompt
    assert ok.ok and "retry 1" in retry_prompt and "tool crashed" in retry_prompt
    assert runner.pending_events("exchange-x", NEG_A) == []

    exchange.emit(NEG_A, "countered", "alice")
    fake_backend.fail_next = 5
    await runner.run_once()
    clock.advance(seconds=61)
    await runner.run_once()
    clock.advance(seconds=121)
    await runner.run_once()
    assert runner.pending_events("exchange-x", NEG_A) == []
    [gave_up] = runner.pending_events("exchange-x", NEG_A, status="failed")
    assert gave_up["attempts"] == 3 and gave_up["kind"] == "countered"
    clock.advance(days=1)
    assert await runner.run_once() == []


async def test_upstream_failures_have_their_own_budget_and_backoff(make_config, exchange, fake_backend, clock,
                                                                    skills_root):
    """A provider outage (AxonHub dropping streams, 429) must not use up the turn's own attempts."""
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root,
                     options='options = { max_attempts = 2, retry_backoff_s = 5, max_upstream_attempts = 4, '
                             'upstream_backoff_s = 30, upstream_backoff_max_s = 60 }')
    fake_backend.fail_error = ("Reconnecting... 5/5 (stream disconnected before completion: "
                               "stream closed before response.completed)")
    fake_backend.fail_next = 3
    for wait in (30, 60, 60):  # doubling, capped
        [failed] = await runner.run_once()
        assert not failed.ok
        clock.advance(seconds=wait - 1)
        assert await runner.run_once() == []
        clock.advance(seconds=1)
    [row] = runner.pending_events("exchange-x", NEG_A)
    assert (row["attempts"], row["upstream_attempts"]) == (0, 3)
    [ok] = await runner.run_once()
    assert ok.ok and "retry 3" in fake_backend.requests[-1].prompt
    assert runner.pending_events("exchange-x", NEG_A) == []

    exchange.emit(NEG_A, "countered", "alice")
    fake_backend.fail_error = "HTTP 429 Too Many Requests"
    fake_backend.fail_next = 10
    for _ in range(4):
        await runner.run_once()
        clock.advance(seconds=60)
    [gave_up] = runner.pending_events("exchange-x", NEG_A, status="failed")
    assert (gave_up["attempts"], gave_up["upstream_attempts"]) == (0, 4)


async def test_kickoff_retries_upstream_failures(make_config, exchange, fake_backend, clock, skills_root):
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root, agent="alice", role="client",
                     options='options = { max_attempts = 1, upstream_backoff_s = 30 }')
    task_id = runner.queue_task("bob", "a benchmark")
    fake_backend.fail_error = "unexpected status 503 Service Unavailable"
    fake_backend.fail_next = 2
    await runner.run_kickoffs()
    clock.advance(seconds=30)
    await runner.run_kickoffs()
    row = runner.db.one("SELECT * FROM tasks WHERE task_id = ?", (task_id,))
    assert (row["status"], row["attempts"], row["upstream_attempts"]) == ("queued", 0, 2)
    clock.advance(seconds=60)
    [ok] = await runner.run_kickoffs()
    assert ok.ok


def test_upstream_failure_classifier():
    from pxc.core.backend import upstream_failure
    assert upstream_failure("Reconnecting... 1/5 (stream disconnected before completion)")
    assert upstream_failure("unexpected status 429 Too Many Requests")
    assert upstream_failure("502 Bad Gateway")
    assert not upstream_failure(None) and not upstream_failure("")
    assert not upstream_failure("codex exited with 1: unknown declaration 'main'")
    assert not upstream_failure("salary 4290 rejected")


async def test_backend_exception_does_not_kill_the_runner(make_config, exchange, fake_backend, clock, skills_root):
    def boom(_request):
        raise RuntimeError("backend bug")
    fake_backend.on_turn = boom
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    [record] = await runner.run_once()
    assert not record.ok and "backend bug" in record.error


async def test_deadlines_in_prompts_follow_the_clock(make_config, exchange, fake_backend, clock, skills_root):
    exchange.negotiation(NEG_A, state="proposed", deadline_days=2,
                         proposals=[{"round": 1, "package_sha256": "c" * 64, "executor": {"executor_id": "exec-1"},
                                     "notes": "", "at": clock.now().isoformat()}], round=1)
    exchange.emit(NEG_A, "proposed", "bob", round=1, package_sha256="c" * 64)
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root, agent="alice", role="client")
    clock.advance(days=1, hours=6)
    await runner.run_once()
    prompt = fake_backend.requests[0].prompt
    assert "0d" not in prompt and "18h 0m left" in prompt
    exchange.emit(NEG_A, "message", "bob", text="any news?")
    clock.advance(days=2)
    await runner.run_once()
    assert "OVERDUE by 1d 6h 0m" in fake_backend.requests[1].prompt


async def test_kickoff_links_its_session_to_the_posed_negotiation(make_config, exchange, fake_backend, clock,
                                                                  skills_root):
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root, agent="alice", role="client")
    exchange.negotiation("ng_000000000999", provider="bob")  # an older negotiation that already has a session
    runner._set_session(session_key_for("alice", "ng_000000000999"), "fake", "sess-old")

    def pose(request):
        if request.extra.get("event_kind") == "kickoff":
            exchange.negotiation(NEG_A, provider="bob")
            exchange.emit(NEG_A, "posed", "alice")
    fake_backend.on_turn = pose
    task_id = runner.queue_task("bob", "Let me read only names and ages.", title="Names")
    [kick] = await runner.run_kickoffs()
    assert kick.trigger == "kickoff" and kick.session_key == f"alice:{task_id}:negotiator" and kick.neg_id is None
    request = fake_backend.requests[0]
    assert "draft_spec" in request.prompt and "Let me read only names and ages." in request.prompt
    assert request.extra["provider"] == "bob" and request.extra["task"].startswith("Let me")
    task = runner.task(task_id)
    assert task["status"] == "posed" and task["neg_ids"] == [NEG_A]
    assert runner.session(session_key_for("alice", NEG_A)) == kick.session_id
    assert runner.session(session_key_for("alice", "ng_000000000999")) == "sess-old"

    exchange.emit(NEG_A, "proposed", "bob", round=1)
    [turn] = await runner.run_once()  # own "posed" skipped; the proposal resumes the kickoff session
    assert turn.event_ids == [2] and turn.resume_session_id == kick.session_id


async def test_kickoff_that_did_not_pose(make_config, exchange, fake_backend, clock, skills_root):
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root, agent="alice", role="client")
    task_id = runner.queue_task("bob", "task")
    await runner.run_kickoffs()
    assert runner.task(task_id)["status"] == "unposed"
    assert await runner.run_kickoffs() == []


def test_lock_prevents_two_runners(make_config, exchange, fake_backend, clock, skills_root):
    first = _runner(make_config, exchange, fake_backend, clock, skills_root)
    second = _runner(make_config, exchange, fake_backend, clock, skills_root)
    with first.lock():
        with pytest.raises(RunnerBusy):
            with second.lock():
                pass
    with second.lock():
        pass


async def test_turns_never_overlap(make_config, exchange, fake_backend, clock, skills_root):
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    active, peak = 0, 0
    original = fake_backend.run_turn

    async def slow(request):
        nonlocal active, peak
        active += 1
        peak = max(peak, active)
        await asyncio.sleep(0.01)
        active -= 1
        return await original(request)
    fake_backend.run_turn = slow
    await asyncio.gather(*(runner.run_turn(exchange_id="exchange-x", neg_id=n, trigger="posed", event_ids=[],
                                           prompt="p") for n in (NEG_A, NEG_B)))
    assert peak == 1


async def test_run_forever_wakes_on_events_and_stops(make_config, exchange, fake_backend, clock, skills_root):
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")  # delivered only through run_forever's poller
    stop = asyncio.Event()
    task = asyncio.create_task(runner.run_forever(stop))
    for _ in range(500):
        if fake_backend.requests:
            break
        await asyncio.sleep(0.01)
    stop.set()
    await asyncio.wait_for(task, 10)
    assert [r.session_key for r in fake_backend.requests] == [f"bob:{NEG_A}:negotiator"]
    row = runner.db.one("SELECT ok, usage FROM turns")
    assert row["ok"] == 1 and json.loads(row["usage"]) == {}


async def test_demo_driver_sees_turns_waiting_for_a_retry(make_config, exchange, fake_backend, clock, skills_root):
    """The demo driver must not end a scenario while a failed turn (e.g. the reaction to a decline) awaits retry."""
    from pxc.host.demo import _retrying
    exchange.negotiation(NEG_A)
    exchange.emit(NEG_A, "posed", "alice")
    runner = _runner(make_config, exchange, fake_backend, clock, skills_root)
    fake_backend.fail_error = "stream disconnected before completion"
    fake_backend.fail_next = 1
    await runner.run_once()
    assert _retrying(runner)
    clock.advance(seconds=60)
    await runner.run_once()
    assert not _retrying(runner)
