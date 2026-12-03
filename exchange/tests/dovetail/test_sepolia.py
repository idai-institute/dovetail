"""Strict Sepolia gates reject substituted chains, stale heads and unproved upgrades."""
from types import SimpleNamespace

import httpx2
import pytest

from pxc.dovetail import ethereum_strict, sepolia
from pxc.dovetail.encoding import canonical, digest
from pxc.dovetail.errors import DovetailError

NOW = 1796000000


@pytest.fixture
def schedule():
    return {"chainId": 11155111, **sepolia.ACTIVATIONS, **sepolia.HISTORICAL_BLOCKS}


@pytest.fixture
def rpc(monkeypatch, schedule):
    monkeypatch.setattr(sepolia.time, "time", lambda: NOW)
    monkeypatch.setattr(sepolia, "current_schedule", lambda: schedule)
    return SimpleNamespace(chain_id=11155111, check_chain=lambda: None, genesis=lambda: sepolia.GENESIS,
                           call=lambda method, args: {"timestamp": hex(NOW - 12)})


def test_current_sepolia_binds_chain_fork_and_schedule(rpc, schedule):
    result = ethereum_strict.check_fork(rpc, "amsterdam")
    assert result == {"chain_id": 11155111, "fork": "amsterdam", "genesis_hash": sepolia.GENESIS,
                      "schedule_digest": digest(schedule), "schedule_url": sepolia.SCHEDULE_URL}
    with pytest.raises(DovetailError, match="differs"):
        ethereum_strict.check_fork(rpc, "prague")
    rpc.genesis = lambda: "0x" + "0" * 64
    with pytest.raises(DovetailError, match="genesis"):
        ethereum_strict.check_fork(rpc, "amsterdam")


@pytest.mark.parametrize("timestamp", [NOW - 901, NOW + 61, "garbage", None])
def test_unusable_head_fails_closed(rpc, timestamp):
    rpc.call = lambda *_args: {"timestamp": hex(timestamp) if isinstance(timestamp, int) else timestamp}
    with pytest.raises(DovetailError):
        sepolia.check(rpc, "amsterdam")


def test_unknown_upgrade_is_rejected_even_when_rpc_lags(rpc, schedule):
    schedule["bogotaTime"] = NOW + 1
    assert sepolia.check(rpc, "amsterdam")["fork"] == "amsterdam"
    schedule["bogotaTime"] = NOW - 1
    with pytest.raises(DovetailError, match="outside"):
        sepolia.check(rpc, "amsterdam")


@pytest.mark.parametrize("mutation", [{"amsterdamTime": NOW}, {"amsterdamTime": None},
                                        {"chainId": 1}, {"futureTime": True}, {"futureTime": -1},
                                        {"bogotaBlock": 0}, {"londonBlock": 1}])
def test_changed_or_malformed_schedule_fails_closed(schedule, mutation):
    with pytest.raises(DovetailError):
        sepolia.active_fork({**schedule, **mutation}, NOW)


def test_head_cannot_remain_before_an_active_upgrade(rpc, monkeypatch):
    activation = sepolia.ACTIVATIONS["amsterdamTime"]
    monkeypatch.setattr(sepolia.time, "time", lambda: activation + 1)
    rpc.call = lambda *_args: {"timestamp": hex(activation - 1)}
    with pytest.raises(DovetailError, match="predates"):
        sepolia.check(rpc, "amsterdam")


@pytest.mark.parametrize("status,body", [(302, b""), (503, b""), (200, b"x" * 65537),
                                        (200, b"{bad"), (200, b'{"chainId":1}')])
def test_schedule_transport_is_bounded_and_fail_closed(monkeypatch, status, body):
    client_type = httpx2.Client
    def handler(request):
        assert str(request.url) == sepolia.SCHEDULE_URL
        assert request.headers["Cache-Control"] == "no-cache"
        return httpx2.Response(status, content=body)
    def client(**kwargs):
        assert kwargs == {"timeout": 15, "follow_redirects": False, "trust_env": False}
        return client_type(**kwargs, transport=httpx2.MockTransport(handler))
    monkeypatch.setattr(sepolia.httpx2, "Client", client)
    with pytest.raises(DovetailError):
        sepolia.current_schedule()


def test_schedule_transport_reads_official_json(monkeypatch, schedule):
    client_type = httpx2.Client
    monkeypatch.setattr(sepolia.httpx2, "Client", lambda **kwargs:
        client_type(**kwargs, transport=httpx2.MockTransport(lambda _request: httpx2.Response(200, content=canonical(schedule)))))
    assert sepolia.current_schedule() == schedule


def test_amsterdam_gas_budget_covers_intrinsic_execution_and_calldata_floor():
    assert ethereum_strict.attestation_gas("0x" + "00" * 68, "amsterdam") == 1015272
    assert ethereum_strict.attestation_gas("0x" + "ff" * 68, "amsterdam") == 1016088
    for byte in ("00", "ff"):
        assert ethereum_strict.attestation_gas("0x" + byte * 100000, "amsterdam") == 6415000
    with pytest.raises(DovetailError):
        ethereum_strict.attestation_gas("0x00", "bogota")


def test_chain_probe_exposes_the_strict_gate_through_dovetail(rpc, monkeypatch, tmp_path):
    from pxc.dovetail import ethereum_tools
    from pxc.dovetail.service import Service

    rpc.probe = lambda: {"chain_id": 11155111, "block_number": 1}
    monkeypatch.setattr(ethereum_tools, "RPC", lambda *_args: rpc)
    service = Service(tmp_path / "node")
    try:
        result = service.invoke("chain.probe", {"fork": "amsterdam"})
        assert result["ok"] and result["result"]["fork_check"]["fork"] == "amsterdam", result
        rpc.genesis = lambda: "0x" + "0" * 64
        result = service.invoke("chain.probe", {"fork": "amsterdam"})
        assert not result["ok"] and result["error"]["code"] == "chain_mismatch", result
    finally:
        service.close()


def test_deployment_block_must_use_the_approved_rules(rpc):
    sepolia.check_block({"timestamp": hex(NOW)}, "amsterdam")
    with pytest.raises(DovetailError, match="different rules"):
        sepolia.check_block({"timestamp": hex(sepolia.ACTIVATIONS["amsterdamTime"] - 1)}, "amsterdam")
    for block in ({}, {"timestamp": "bad timestamp"}, {"timestamp": None}):
        with pytest.raises(DovetailError):
            sepolia.check_block(block, "amsterdam")
