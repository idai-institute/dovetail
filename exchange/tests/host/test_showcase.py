"""Independent CLI participants over real HTTP, with explicitly fake Lean for transport tests."""
from __future__ import annotations

import json
import asyncio
import os
import subprocess
import sys
import time
from types import SimpleNamespace
from pathlib import Path

import pytest

from pxc.dovetail.cli import main
from pxc.dovetail.errors import DovetailError
from pxc.core.config import executor_token_env
from pxc.core.mcp_client import McpClient
from pxc.host.world import CLIENT, EXECUTOR, load_executor, load_host


def command(*args):
    return [sys.executable, "-m", "pxc.dovetail.cli", "showcase", *map(str, args)]


def invoke(*args):
    result = subprocess.run(command(*args), capture_output=True, text=True, timeout=100)
    diagnostic = ""
    if result.returncode and "--dir" in args:
        path = Path(args[args.index("--dir") + 1]) / "showcase-error.log"
        if path.is_file():
            diagnostic = path.read_text()
    assert result.returncode == 0, result.stdout + result.stderr + diagnostic
    return result


def status(root, role="client"):
    return json.loads((root / (role + "-status.json")).read_text())


def start(root, env=None):
    handle = (root / "provider-test.log").open("a")
    process = subprocess.Popen(command("agent", "provider", "--dir", root, "--timeout", "120"),
                               stdout=handle, stderr=handle, env=dict(os.environ) if env is None else env)
    process.output_handle = handle
    return process


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=5)
    process.output_handle.close()


async def open_partial_run(root, identity):
    host = load_host(root / "host.toml")
    executor = load_executor(root / "executor.toml")
    secrets = dict(line.split("=", 1) for line in (root / "secrets/alice.env").read_text().splitlines() if "=" in line)
    token = secrets[executor_token_env(CLIENT, EXECUTOR)]
    async with McpClient(f"http://127.0.0.1:{executor.port}/executor/mcp", token=token) as client:
        opened = await client.call("open_run", neg_id=identity, exchange_url=f"http://127.0.0.1:{host.port}/exchange/mcp")
    assert opened["run"] == 1
    (root / "client-batch.json").write_text(json.dumps({"negotiation": identity, "baseline": 0,
                                                      "outputs": [], "complete": False}))


def test_init_refuses_overwrite_and_requires_explicit_assumptions(tmp_path, capsys):
    root = tmp_path / "demo"
    args = ["showcase", "init", "--dir", str(root), "--mode", "library", "--lean", "fake", "--backend", "scripted"]
    assert main(args) == 1 and not root.exists()
    assert "showcase_approval_required" in capsys.readouterr().out
    assert main([*args, "--accept-demo-assumptions"]) == 0
    capsys.readouterr()
    before = (root / "secrets/alice.env").read_bytes()
    assert main([*args, "--accept-demo-assumptions"]) == 1
    assert "showcase_exists" in capsys.readouterr().out
    assert (root / "secrets/alice.env").read_bytes() == before
    assert root.stat().st_mode & 0o077 == 0


def test_help_does_not_require_scenario_assets():
    program = ("import sys\nfrom pxc.dovetail.cli import main\n"
               "try: main(['showcase', '--help'])\nexcept SystemExit as error: assert error.code == 0\n"
               "assert 'pxc.host.demo' not in sys.modules\n")
    result = subprocess.run([sys.executable, "-c", program], capture_output=True, text=True, timeout=20)
    assert result.returncode == 0, result.stderr


def test_failed_scripted_turn_stops_with_an_actionable_error():
    from pxc.host.showcase import turns

    with pytest.raises(DovetailError, match="agent turn failed") as failure:
        turns([SimpleNamespace(trigger="posed", neg_id="n", ok=False, final_text="", error="proof rejected")])
    assert failure.value.code == "showcase_agent_failed"
    assert failure.value.details["error"] == "proof rejected"


@pytest.mark.parametrize("pending", [None, {"status": "failed"}])
def test_exhausted_serving_retry_stops(pending):
    from pxc.host.showcase import turns

    runner = SimpleNamespace(config=SimpleNamespace(role="provider", policy=SimpleNamespace(serve_runs="auto")),
                             db=SimpleNamespace(one=lambda *args: pending))
    record = SimpleNamespace(trigger="run_opened", neg_id="n", ok=False, final_text="", error="unavailable",
                             exchange_id="ex", event_ids=[1])
    with pytest.raises(DovetailError, match="agent turn failed"):
        turns([record], runner)


def test_provider_retries_when_executor_has_not_observed_run(tmp_path):
    root = tmp_path / "demo"
    invoke("init", "--dir", root, "--mode", "library", "--lean", "fake", "--backend", "scripted", "--accept-demo-assumptions")
    hooks = tmp_path / "hooks"
    hooks.mkdir()
    (hooks / "sitecustomize.py").write_text(
        "from pxc.executor.server import ExecutorServer, ToolError\n"
        "original = ExecutorServer.run_status\n"
        "pending = True\n"
        "def status(self, caller, *args, **kwargs):\n"
        "    global pending\n"
        "    if caller == 'bob' and pending:\n"
        "        pending = False\n"
        "        raise ToolError('executor has not observed the opened run yet')\n"
        "    return original(self, caller, *args, **kwargs)\n"
        "ExecutorServer.run_status = status\n")
    environment = dict(os.environ)
    environment["PYTHONPATH"] = str(hooks) + os.pathsep + environment.get("PYTHONPATH", "")
    provider = start(root, environment)
    try:
        invoke("agent", "client", "--dir", root, "--timeout", 90)
        assert status(root)["phase"] == "complete"
        assert len(status(root)["outputs"]) == 2
        assert '"event": "retry"' in (root / "provider-test.log").read_text()
    finally:
        stop(provider)


def test_setup_selects_only_showcase_modules_and_handles_interrupts(tmp_path, monkeypatch, capsys):
    from pxc.host.showcase import MODULES
    from pxc.lean import workspace

    def interrupted(**kwargs):
        assert kwargs["exchange_targets"] == MODULES
        assert not any("Auction" in value for value in kwargs["exchange_targets"])
        raise KeyboardInterrupt

    monkeypatch.setattr(workspace, "setup", interrupted)
    assert main(["showcase", "setup", "--workspace", str(tmp_path)]) == 0
    assert json.loads(capsys.readouterr().out)["result"]["state"] == "stopped"


@pytest.mark.parametrize("mode", ["library", "authored"])
def test_two_cli_processes_complete_and_library_agreement_survives_restart(tmp_path, mode):
    root = tmp_path / mode
    invoke("init", "--dir", root, "--mode", mode, "--lean", "fake", "--backend", "scripted", "--accept-demo-assumptions")
    provider = start(root)
    try:
        if mode == "library":
            invoke("agent", "client", "--dir", root, "--prepare", "--timeout", 90)
            prepared = status(root)
            assert prepared["phase"] == "prepared" and prepared["inputs_executed"] is False
            asyncio.run(open_partial_run(root, prepared["negotiation"]))
            stop(provider)
            provider = start(root)
        invoke("agent", "client", "--dir", root, "--timeout", 90)
        completed = status(root)
        assert completed["phase"] == "complete" and completed["lean"] == "fake"
        assert len(completed["outputs"]) == 2
        if mode == "library":
            assert completed["negotiation"] == prepared["negotiation"]
            assert [value["run"] for value in completed["outputs"]] == [1, 2]
            invoke("agent", "client", "--dir", root, "--timeout", 90)
            assert [value["run"] for value in status(root)["outputs"]] == [3, 4]
            assert status(root)["agreement_retained"]
        else:
            assert completed["human_semantic_review"] is False
            repeated = invoke("agent", "client", "--dir", root, "--timeout", 90)
            assert '"retained_result": true' in repeated.stdout
            assert status(root)["elapsed_seconds"] == completed["elapsed_seconds"]
    finally:
        stop(provider)


def test_client_can_start_before_provider(tmp_path):
    root = tmp_path / "demo"
    invoke("init", "--dir", root, "--mode", "library", "--lean", "fake", "--backend", "scripted", "--accept-demo-assumptions")
    with (root / "client-test.log").open("w") as handle:
        client = subprocess.Popen(command("agent", "client", "--dir", root, "--prepare", "--timeout", 90),
                                  stdout=handle, stderr=handle)
        time.sleep(2)
        provider = start(root)
        try:
            assert client.wait(timeout=90) == 0, (root / "client-test.log").read_text()
            assert status(root)["phase"] == "prepared"
        finally:
            if client.poll() is None:
                client.kill()
                client.wait(timeout=5)
            stop(provider)
