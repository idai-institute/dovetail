import asyncio
import json
import threading
from pathlib import Path

import pytest

from executor_helpers import (CANDIDATE, CLIENT, DATASET, ENTRY, EXCHANGE_URL, NEG, PROVIDER, FakeExchange,
                              ScriptedLean, call, make_package, projection)
from pxc.core.digest import digest
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import PackageIO, RunResult, State
from pxc.executor.store import RunKey

KEY = RunKey(EXCHANGE_URL, NEG, 1)

QUERIES = ["name", "age"]


async def open_and_submit(executor, *, client_payload=QUERIES, provider_payload=DATASET) -> None:
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=client_payload)
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=provider_payload)
    await executor.drain()


async def test_happy_path_splits_outputs_by_role(executor, exchange: FakeExchange, lean: ScriptedLean):
    opened = await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL + "/", neg_id=NEG)
    assert opened["neg_id"] == NEG and opened["status"] == "opened" and opened["run"] == 1
    assert opened["inputs"] == {"dataset": "provider", "queries": "client"}
    assert opened["outputs"] == {"answers": "client", "audit": "provider", "count": "both"}
    assert opened["package_sha256"] == digest(make_package())
    assert (lean.workspace / CANDIDATE).read_text() == "theorem ok : True := trivial"
    with pytest.raises(ToolCallError, match="only the agreement's client starts runs"):
        await call(executor, PROVIDER, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)

    first = await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=QUERIES)
    assert first == {"neg_id": NEG, "run": 1, "slot": "queries", "replaced": False, "received": ["queries"],
                     "missing": ["dataset"], "status": "opened"}
    last = await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET)
    assert last["status"] == "running" and last["missing"] == []
    await executor.drain()

    status = await call(executor, CLIENT, "run_status", neg_id=NEG)
    assert status["status"] == "completed" and status["received"] == ["dataset", "queries"]
    assert status["started_at"] and status["finished_at"] and status["error"] is None
    assert "salary" not in json.dumps(status)

    assert lean.stdins == [{"dataset": DATASET, "queries": QUERIES}]
    expected = projection({"dataset": DATASET, "queries": QUERIES})
    client_out = await call(executor, CLIENT, "get_output", neg_id=NEG)
    provider_out = await call(executor, PROVIDER, "get_output", neg_id=NEG)
    assert client_out == {"answers": expected["answers"], "count": 2}
    assert provider_out == {"audit": "served 2 fields", "count": 2}

    assert exchange.statuses() == ["executing", "completed"]
    outputs = {"answers": expected["answers"], "audit": expected["audit"], "count": 2}
    assert exchange.reports[-1]["output_sha256"] == digest(outputs)
    assert "salary" not in json.dumps(exchange.reports)
    assert exchange.runs[NEG] == ["completed"]
    assert [c[0] for c in lean.calls].count("materialize") == 2
    assert (await call(executor, CLIENT, "run_status", neg_id=NEG))["reported"] == "completed"


async def test_wrong_executor_is_refused(executor, exchange: FakeExchange):
    exchange.add(make_package(), executor_id="exec_two")
    with pytest.raises(ToolCallError, match="names executor 'exec_two'"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    exchange.add(make_package(), executor_id=None)
    with pytest.raises(ToolCallError, match="names executor None"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert executor.store.get(KEY) is None


async def test_digest_mismatch_is_refused(executor, exchange: FakeExchange, lean: ScriptedLean):
    tampered = make_package(files={CANDIDATE: "theorem ok : True := by sorry", ENTRY: "def main := pure ()"})
    exchange.packages[(NEG, 1)] = tampered
    with pytest.raises(ToolCallError, match="digest mismatch"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert executor.store.get(KEY) is None
    assert not any(c[0] == "materialize" for c in lean.calls)


async def test_caller_must_be_a_party(executor):
    with pytest.raises(ToolCallError, match="not a party"):
        await call(executor, "carol", "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    with pytest.raises(ToolCallError, match="unauthenticated"):
        await call(executor, None, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    with pytest.raises(ToolCallError, match="not a party"):
        await call(executor, "carol", "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    for tool, args in (("submit_input", {"slot": "queries", "payload": 1}), ("run_status", {}),
                       ("get_output", {})):
        with pytest.raises(ToolCallError, match="no run of"):
            await call(executor, "carol", tool, neg_id=NEG, **args)


async def test_open_run_preconditions(executor, exchange: FakeExchange):
    with pytest.raises(ToolCallError, match="unknown exchange"):
        await call(executor, CLIENT, "open_run", exchange_url="http://evil.test/exchange/mcp", neg_id=NEG)
    with pytest.raises(ToolCallError, match="invalid neg_id"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id="nope")
    with pytest.raises(ToolCallError, match="exchange refused get_negotiation"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id="ng_ffffffffffff")
    exchange.add(make_package(), state=State.PROPOSED)
    with pytest.raises(ToolCallError, match="negotiation is proposed"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    exchange.unreachable = True
    with pytest.raises(ToolCallError, match="exchange unreachable"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)


@pytest.mark.parametrize(("changes", "message"), [
    ({"files": {"Dovetail/Exchange/Candidates/alice/X.lean": "x", ENTRY: "y"}}, "outside"),
    ({"files": {"Dovetail/Exchange/Candidates/bob/../../Core.lean": "x", ENTRY: "y"}}, "outside"),
    ({"files": {"Dovetail/Exchange/Candidates/bob/run.py": "x", ENTRY: "y"}}, "outside"),
    ({"files": {CANDIDATE: "x"}}, "not one of the package files"),
    ({"io": None}, "no io contract"),
])
async def test_unrunnable_packages_are_refused(executor, exchange: FakeExchange, changes, message):
    exchange.add(make_package(**changes))
    with pytest.raises(ToolCallError, match=message):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)


async def test_slots_belong_to_roles(executor, lean: ScriptedLean):
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    with pytest.raises(ToolCallError, match="belongs to the provider"):
        await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="dataset", payload=[])
    with pytest.raises(ToolCallError, match="belongs to the client"):
        await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="queries", payload=[])
    with pytest.raises(ToolCallError, match="unknown input slot"):
        await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="answers", payload=[])
    assert (await call(executor, CLIENT, "run_status", neg_id=NEG))["received"] == []


async def test_duplicate_input_replaces_until_the_run_starts(executor, lean: ScriptedLean):
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=["salary"])
    second = await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=["name"])
    assert second["replaced"] is True and second["status"] == "opened"
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET)
    with pytest.raises(ToolCallError, match="inputs of run 1 are closed"):
        await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=["age"])
    await executor.drain()
    assert lean.stdins == [{"dataset": DATASET, "queries": ["name"]}]
    with pytest.raises(ToolCallError, match="inputs of run 1 are closed, the run is completed"):
        await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=[])


async def test_payload_size_cap(make_executor):
    executor = make_executor(max_input_bytes=64)
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    with pytest.raises(ToolCallError, match="exceeds 64 bytes"):
        await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=["x" * 100])


async def test_json_payloads_reach_stdin(executor, lean: ScriptedLean):
    lean.program = lambda inputs: {"answers": inputs, "audit": None, "count": 0}
    await open_and_submit(executor, client_payload='["name"]', provider_payload={"n": None, "s": "plain"})
    assert lean.stdins == [{"dataset": {"n": None, "s": "plain"}, "queries": ["name"]}]


def _fails_with(stdout: str = "", *, ok: bool = True, exit_code: int = 0, stderr: str = ""):
    return lambda inputs: RunResult(ok=ok, exit_code=exit_code, stdout=stdout, stderr=stderr)


def _boom(inputs):
    raise TimeoutError(f"took too long on {inputs}")


@pytest.mark.parametrize(("program", "message"), [
    (_fails_with("", ok=False, exit_code=1, stderr="error: secret salary 100"), "exited with code 1"),
    (_fails_with("uncaught: salary 100\nnot json"), "did not print a JSON object"),
    (_fails_with("[1, 2]"), "did not print a JSON object"),
    (_fails_with(json.dumps({"answers": []})), "lacks declared slots ['audit', 'count']"),
    (_boom, "could not run (TimeoutError)"),
])
async def test_entrypoint_failures_fail_the_run_and_are_reported(executor, exchange: FakeExchange,
                                                                 lean: ScriptedLean, program, message):
    lean.program = program
    await open_and_submit(executor)
    status = await call(executor, PROVIDER, "run_status", neg_id=NEG)
    assert status["status"] == "failed" and message in status["error"]
    assert "salary" not in json.dumps(status)
    assert exchange.statuses() == ["executing", "failed"]
    assert message in exchange.reports[-1]["summary"] and exchange.reports[-1]["output_sha256"] is None
    assert "salary" not in json.dumps(exchange.reports)
    with pytest.raises(ToolCallError, match="no outputs: run 1 is failed"):
        await call(executor, CLIENT, "get_output", neg_id=NEG)
    logs = executor.store.operator_logs(KEY)
    assert logs["stderr"] is not None or logs["stdout"] is not None


async def test_log_lines_before_the_json_object_are_tolerated(executor, lean: ScriptedLean):
    lean.program = lambda inputs: "warning: unused variable\n" + json.dumps(
        {"answers": 1, "audit": 2, "count": 3})
    await open_and_submit(executor)
    assert await call(executor, CLIENT, "get_output", neg_id=NEG) == {"answers": 1, "count": 3}


async def test_get_output_before_completion(executor, lean: ScriptedLean):
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    with pytest.raises(ToolCallError, match="no outputs: run 1 is opened"):
        await call(executor, CLIENT, "get_output", neg_id=NEG)
    lean.gate = threading.Event()
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=QUERIES)
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET)
    for _ in range(100):
        if lean.stdins:
            break
        await asyncio.sleep(0.01)
    assert (await call(executor, CLIENT, "run_status", neg_id=NEG))["status"] == "running"
    with pytest.raises(ToolCallError, match="no outputs: run 1 is running"):
        await call(executor, CLIENT, "get_output", neg_id=NEG)
    lean.gate.set()
    await executor.drain()
    assert (await call(executor, CLIENT, "get_output", neg_id=NEG))["count"] == 2


async def test_closed_agreement_never_runs(executor, exchange: FakeExchange, lean: ScriptedLean):
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    exchange.set_state(NEG, State.CLOSED)
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=QUERIES)
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET)
    await executor.drain()
    status = await call(executor, CLIENT, "run_status", neg_id=NEG)
    assert status["status"] == "failed" and "did not acknowledge execution" in status["error"]
    assert lean.stdins == [] and exchange.statuses() == ["failed"]
    with pytest.raises(ToolCallError, match="the negotiation is closed"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)


async def test_an_agreement_runs_many_times(executor, exchange: FakeExchange, lean: ScriptedLean):
    exchange.max_runs = 2
    await open_and_submit(executor, client_payload=["name"])
    second = await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert second["run"] == 2 and second["status"] == "opened"
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=["age"])
    with pytest.raises(ToolCallError, match="no run 3 of"):
        await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET, run=3)
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET, run=2)
    await executor.drain()
    assert lean.stdins == [{"dataset": DATASET, "queries": ["name"]}, {"dataset": DATASET, "queries": ["age"]}]
    assert (await call(executor, CLIENT, "get_output", neg_id=NEG, run=1))["answers"] == [{"name": "ann"},
                                                                                            {"name": "ben"}]
    assert (await call(executor, CLIENT, "get_output", neg_id=NEG))["answers"] == [{"age": 41}, {"age": 35}]
    runs = await call(executor, PROVIDER, "list_runs", neg_id=NEG)
    assert [(r["run"], r["status"]) for r in runs["runs"]] == [(1, "completed"), (2, "completed")]
    with pytest.raises(ToolCallError, match="all 2 runs of the agreement are used"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert exchange.runs[NEG] == ["completed", "completed"]


async def test_package_without_inputs_runs_on_open(executor, exchange: FakeExchange, lean: ScriptedLean):
    exchange.add(make_package(io=PackageIO(outputs={"hello": "both"})))
    lean.program = lambda inputs: {"hello": "world"}
    opened = await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert opened["status"] == "running"
    await executor.drain()
    assert await call(executor, PROVIDER, "get_output", neg_id=NEG) == {"hello": "world"}
    assert lean.stdins == [{}]


async def test_resume_reruns_interrupted_runs_and_resends_reports(make_executor, tmp_path: Path,
                                                                  exchange: FakeExchange, lean: ScriptedLean):
    db_path = tmp_path / "resume.db"
    first = make_executor(db_path)
    lean.gate = threading.Event()
    await open_and_submit_nowait(first)
    alice_token = first.tokens.issue(CLIENT)
    for _ in range(100):
        if exchange.statuses() == ["executing"] and lean.stdins:
            break
        await asyncio.sleep(0.01)
    first.db.close()
    lean.gate.set()
    await asyncio.gather(*first._tasks, return_exceptions=True)

    lean.gate, lean.stdins = None, []
    exchange.unreachable = True
    second = make_executor(db_path)
    assert second.tokens.lookup(alice_token) == CLIENT
    assert (await call(second, CLIENT, "run_status", neg_id=NEG))["status"] == "running"
    await second.resume()
    await second.drain()
    assert lean.stdins == [{"dataset": DATASET, "queries": QUERIES}]
    status = await call(second, CLIENT, "run_status", neg_id=NEG)
    assert status["status"] == "completed" and status["reported"] == "executing"
    second.db.close()

    exchange.unreachable = False
    third = make_executor(db_path)
    await third.resume()
    await third.drain()
    assert exchange.statuses() == ["executing", "completed"]
    assert (await call(third, CLIENT, "run_status", neg_id=NEG))["reported"] == "completed"
    reports = third.store.reports(KEY)
    assert [(r["status"], r["ok"]) for r in reports] == [("executing", True), ("completed", False),
                                                         ("completed", True)]


async def open_and_submit_nowait(executor) -> None:
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=QUERIES)
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET)


async def test_same_neg_id_on_two_exchanges_needs_exchange_url(make_executor, exchange: FakeExchange):
    other = FakeExchange()
    other.add(make_package())
    executor = make_executor(readers={EXCHANGE_URL: exchange, "http://other.test/exchange/mcp": other})
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    await call(executor, CLIENT, "open_run", exchange_url="http://other.test/exchange/mcp", neg_id=NEG)
    with pytest.raises(ToolCallError, match="pass exchange_url"):
        await call(executor, CLIENT, "run_status", neg_id=NEG)
    status = await call(executor, CLIENT, "run_status", neg_id=NEG, exchange_url="http://other.test/exchange/mcp")
    assert status["exchange_url"] == "http://other.test/exchange/mcp"


async def test_resume_does_not_double_run_an_active_run(executor, exchange: FakeExchange, lean: ScriptedLean):
    lean.gate = threading.Event()
    await open_and_submit_nowait(executor)
    for _ in range(100):
        if lean.stdins:
            break
        await asyncio.sleep(0.01)
    await executor.resume()
    lean.gate.set()
    await executor.drain()
    assert len(lean.stdins) == 1 and exchange.statuses() == ["executing", "completed"]


async def test_declared_interface_normalizes_data_and_labels_outputs(executor, exchange: FakeExchange,
                                                                     lean: ScriptedLean):
    """The package's data interface (CaMeL capabilities per field): the code sees only declared fields
    with well-formatted values, and each output carries readers, sources and its declassification."""
    io = PackageIO(inputs={"dataset": "provider", "queries": "client"},
                   outputs={"answers": "client", "audit": "provider", "count": "both"},
                   interface={"data_schema": [{"name": "dept", "format": "text"},
                                              {"name": "salary", "format": "digits"}]})
    package = make_package(io=io)
    exchange.packages.clear()
    exchange.negotiations.clear()
    exchange.add(package)
    lean.program = lambda inputs: {"answers": inputs["dataset"], "audit": "ok", "count": len(inputs["dataset"])}
    rows = [{"name": "ann", "dept": "eng", "salary": "100"}, {"name": "ben", "dept": "eng", "salary": "withheld"},
            {"name": "cy", "salary": 90}]
    await open_and_submit(executor, provider_payload=rows)
    assert lean.stdins == [{"dataset": [{"dept": "eng", "salary": "100"}, {"dept": "eng"}, {"salary": 90}],
                            "queries": QUERIES}]
    status = await call(executor, CLIENT, "run_status", neg_id=NEG)
    caps = status["capabilities"]
    assert caps["reads"] == ["dept", "salary"]
    assert caps["inputs"]["dataset"]["readers"] == [PROVIDER]
    assert caps["inputs"]["queries"] == {"readers": [CLIENT, PROVIDER], "sources": [f"party:{CLIENT}"]}
    assert caps["derived"]["readers"] == [PROVIDER]
    assert f"code:{digest(package)}" in caps["derived"]["sources"]
    answers = caps["outputs"]["answers"]
    assert answers["readers"] == [CLIENT]
    assert answers["declassified_by"]["package_sha256"] == digest(package)
    assert "declassified_by" not in caps["outputs"]["audit"]
    assert set(await call(executor, CLIENT, "get_output", neg_id=NEG)) == {"answers", "count"}
    assert set(await call(executor, PROVIDER, "get_output", neg_id=NEG)) == {"audit", "count"}


async def test_provider_event_redelivery_preserves_inputs_and_new_runs_read_fresh_files(
        tmp_path, executor, exchange, lean, monkeypatch):
    """Retrying service of a run preserves accepted inputs, including after completion."""
    from types import SimpleNamespace

    from pxc.gateway.execution import Execution

    neg = await exchange.get_negotiation(NEG)
    config = SimpleNamespace(state_dir=tmp_path, executors=[neg.agreement.executor])

    async def ncall(neg_id, tool, **arguments):
        assert tool == "fetch_package"
        return (await exchange.fetch_package(neg_id, **arguments)).model_dump(mode="json")

    gateway = SimpleNamespace(config=config, me=PROVIDER,
                              policy=SimpleNamespace(trusted_executors=[neg.agreement.executor.executor_id]),
                              negotiation=exchange.get_negotiation, endpoint=lambda _: SimpleNamespace(url=EXCHANGE_URL),
                              role_in=lambda _: "provider", _require_client_allowed=lambda *args: None,
                              ncall=ncall, store=SimpleNamespace(audit=lambda *args, **kwargs: None))
    execution = Execution(gateway)

    async def invoke(_executor, tool, **arguments):
        return await call(executor, PROVIDER, tool, **arguments)

    monkeypatch.setattr(execution, "_call", invoke)
    source = tmp_path / "inputs/dataset.json"
    source.parent.mkdir()
    source.write_text(json.dumps(DATASET))
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert (await execution.serve(NEG, 1))["submitted"] == ["dataset"]
    replacement = [{"name": "New participant", "age": "31", "salary": "99"}]
    source.write_text(json.dumps(replacement))
    assert (await execution.serve(NEG, 1))["submitted"] == []
    await call(executor, CLIENT, "submit_input", neg_id=NEG, run=1, slot="queries", payload=QUERIES)
    await executor.drain()
    assert (await execution.serve(NEG, 1))["submitted"] == []
    assert lean.stdins == [{"dataset": DATASET, "queries": QUERIES}]
    await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert (await execution.serve(NEG, 2))["submitted"] == ["dataset"]
    await call(executor, CLIENT, "submit_input", neg_id=NEG, run=2, slot="queries", payload=QUERIES)
    await executor.drain()
    assert lean.stdins[-1] == {"dataset": replacement, "queries": QUERIES}
