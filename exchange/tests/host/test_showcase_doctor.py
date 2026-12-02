"""Readiness checks use real local transports with explicitly fake Lean and no model calls."""
from __future__ import annotations

import json
import gc
import hashlib

import pytest

from pxc.core.config import load_agent_config
from pxc.dovetail.cli import main
from pxc.dovetail.errors import DovetailError
from pxc.host.app import build_executor_app, build_host
from pxc.host.demo import serving
from pxc.host.showcase_doctor import backend_checks, diagnose
from pxc.host.world import load_executor, load_host


def initialize(root, capsys, backend="scripted"):
    assert main(["showcase", "init", "--mode", "library", "--dir", str(root), "--lean", "fake",
                 "--backend", backend, "--accept-demo-assumptions"]) == 0
    capsys.readouterr()


def test_offline_preflight_has_no_model_or_network_side_effects(tmp_path, capsys):
    root = tmp_path / "world"
    initialize(root, capsys)
    gc.collect()
    before = {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in root.rglob("*") if path.is_file()}
    assert main(["showcase", "doctor", "--dir", str(root)]) == 0
    result = json.loads(capsys.readouterr().out)["result"]
    assert result["ready"] and not result["online"]
    assert result["lean"] == "fake" and result["agent_mode"] == "scripted-rehearsal"
    assert before == {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in root.rglob("*") if path.is_file()}


def test_missing_credentials_produce_actionable_failure_without_secrets(tmp_path, capsys, monkeypatch):
    root = tmp_path / "world"
    initialize(root, capsys, "codex")
    monkeypatch.delenv("OPENAI_API_KEY", raising=False)
    monkeypatch.setenv("PXC_CODEX_BIN", "/nonexistent/codex")
    assert main(["showcase", "doctor", "--dir", str(root)]) == 1
    text = capsys.readouterr().out
    assert "showcase_not_ready" in text and "PXC_CODEX_BIN" in text
    for path in (root / "secrets").iterdir():
        for line in path.read_text().splitlines():
            assert line.split("=", 1)[1] not in text
    monkeypatch.setenv("OPENAI_API_KEY", "private-model-key")
    checks = backend_checks(load_agent_config(root / "agents/alice.toml"))
    assert next(ok for name, ok, _ in checks if name == "model_credentials")
    assert "private-model-key" not in str(checks)


@pytest.mark.asyncio
async def test_online_preflight_checks_live_services_and_rejects_bad_tokens(tmp_path, capsys):
    root = tmp_path / "world"
    initialize(root, capsys)
    host = load_host(root / "host.toml")
    config = load_executor(root / "executor.toml")
    app, executor = build_executor_app(config, workspace=host.dovetail_workspace)
    async with serving(build_host(host, run_providers=False).app, host.port), serving(app, config.port):
        result = await diagnose(root, online=True)
        assert result["ready"] and result["online"]
        assert len([item for item in result["checks"] if item["check"] in {"exchange", "executor"}]) == 4
        path = root / "secrets/alice.env"
        path.write_text("\n".join(line.split("=", 1)[0] + "=invalid-test-token" for line in path.read_text().splitlines()))
        with pytest.raises(DovetailError) as failure:
            await diagnose(root, online=True)
        assert failure.value.code == "showcase_not_ready"
        assert not any(item["ok"] for item in failure.value.details["checks"]
                       if item["role"] == "client" and item["check"] in {"exchange", "executor"})
        await executor.drain()
    with pytest.raises(DovetailError):
        await diagnose(root, online=True)


def test_status_is_explicitly_historical(tmp_path, capsys):
    root = tmp_path / "world"
    initialize(root, capsys)
    (root / "provider-status.json").write_text('{"phase":"serving","updated_at":1}')
    assert main(["showcase", "status", "--dir", str(root)]) == 0
    assert json.loads(capsys.readouterr().out)["result"]["status_kind"] == "recorded"
