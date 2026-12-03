"""The executor builds each agreed package once into an audited native executable and runs only that."""
import pytest

from executor_helpers import CANDIDATE, CLIENT, DATASET, ENTRY, EXCHANGE_URL, NEG, PROVIDER, FakeExchange, \
    ScriptedLean, call, make_package
from pxc.core.digest import sha256_text
from pxc.core.mcp_client import ToolCallError

QUERIES = ["name"]


async def run_once(executor) -> dict:
    opened = await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)
    await call(executor, CLIENT, "submit_input", neg_id=NEG, slot="queries", payload=QUERIES, run=opened["run"])
    await call(executor, PROVIDER, "submit_input", neg_id=NEG, slot="dataset", payload=DATASET, run=opened["run"])
    await executor.drain()
    return await call(executor, CLIENT, "run_status", neg_id=NEG, run=opened["run"])


async def test_prepare_builds_once_and_every_run_uses_the_audited_binary(executor, exchange: FakeExchange,
                                                                         lean: ScriptedLean):
    binary = sha256_text(make_package().files[ENTRY])
    prepared = await call(executor, PROVIDER, "prepare", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert prepared["ok"] and prepared["error"] is None
    assert prepared["executable"]["sha256"] == binary and prepared["executable"]["audit"]["status"] == "verified"

    for _ in range(2):
        status = await run_once(executor)
        assert status["status"] == "completed" and status["executable_sha256"] == binary

    kinds = [c[0] for c in lean.calls]
    assert kinds.count("build_executable") == 1 and kinds.count("run_executable") == 2
    assert all(binary in r["summary"] for r in exchange.reports if r["status"] == "completed")


async def test_a_package_failing_the_audit_never_runs(executor, exchange: FakeExchange, lean: ScriptedLean):
    exchange.add(make_package(files={CANDIDATE: "theorem ok : True := trivial", ENTRY: "-- FAKE_AUDIT_FAILURE"}))
    prepared = await call(executor, CLIENT, "prepare", exchange_url=EXCHANGE_URL, neg_id=NEG)
    assert not prepared["ok"] and prepared["executable"] is None

    status = await run_once(executor)
    assert status["status"] == "failed" and "compiled-code audit" in status["error"]
    assert status["executable_sha256"] is None and lean.stdins == []
    assert exchange.statuses()[-1] == "failed"


async def test_prepare_is_for_the_parties_only(executor):
    assert (await call(executor, CLIENT, "prepare", exchange_url=EXCHANGE_URL, neg_id=NEG))["ok"]
    with pytest.raises(ToolCallError, match="not a party"):
        await call(executor, "carol", "prepare", exchange_url=EXCHANGE_URL, neg_id=NEG)


async def test_cached_executable_cannot_reopen_a_closed_agreement(executor, exchange):
    from pxc.core.models import State

    assert (await call(executor, CLIENT, "prepare", exchange_url=EXCHANGE_URL, neg_id=NEG))["ok"]
    exchange.set_state(NEG, State.CLOSED)
    with pytest.raises(ToolCallError, match="closed"):
        await call(executor, CLIENT, "open_run", exchange_url=EXCHANGE_URL, neg_id=NEG)


async def test_prepared_persistent_evidence_is_revalidated_once_per_run(executor, lean):
    lean.persistent_native_cache = True
    assert (await call(executor, CLIENT, "prepare", exchange_url=EXCHANGE_URL, neg_id=NEG))["ok"]
    for _ in range(2):
        assert (await run_once(executor))["status"] == "completed"
    assert sum(value[0] == "build_executable" for value in lean.calls) == 3
