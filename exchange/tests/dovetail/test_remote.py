"""SSH relays preserve CLI errors, host authentication and immutable pilot placement."""
import shlex
import sys
from pathlib import Path

import pytest
from pydantic import ValidationError

from pxc.dovetail import remote
from pxc.dovetail.demo import call
from pxc.dovetail.encoding import canonical, decode
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.service import Service

REPO = Path(__file__).resolve().parents[3]


def target(tmp_path, ssh=None):
    return remote.Target(ssh=ssh, repository=str(REPO), python=sys.executable, home=str(tmp_path))


@pytest.mark.parametrize("ssh", ["-oProxyCommand=bad", "host;bad", "host\nother", "$(bad)"])
def test_target_rejects_ssh_option_or_shell_injection(tmp_path, ssh):
    with pytest.raises(ValidationError):
        target(tmp_path, ssh)


@pytest.mark.parametrize("path", ["relative", "/safe/../other", "/bad\npath", "/bad\0path"])
def test_target_requires_explicit_safe_paths(tmp_path, path):
    with pytest.raises((DovetailError, ValidationError)):
        remote.Target(repository=path, python=sys.executable, home=str(tmp_path))


def test_local_cli_transport_uses_selected_sources_and_returns_tool_errors(tmp_path):
    node = remote.RemoteNode(target(tmp_path), str(tmp_path / "participant"), "alice")
    result = call(node, "implementation.show")
    with_service = Service(tmp_path / "controller", repository=REPO)
    try:
        assert result["source_digest"] == call(with_service, "implementation.show")["source_digest"]
    finally:
        with_service.close()
    assert node.invoke("identity.show", {"identity": "alice"})["error"]["code"] == "identity_missing"


@pytest.mark.parametrize("returncode,ok,valid", [(0, True, True), (1, False, True), (255, True, False)])
def test_ssh_requires_host_keys_and_successful_exit(tmp_path, monkeypatch, returncode, ok, valid):
    seen = []

    def run(command, **kwargs):
        seen.append((command, kwargs))
        return {"stdout": canonical({"schema_version": "dovetail-response-v1", "tool": "tools.list", "ok": ok,
                                    "result": {}, "error": {"code": "test_failure", "message": "Expected failure."}}).decode(),
                "returncode": returncode}

    monkeypatch.setattr(remote, "run", run)
    destination = target(tmp_path, "participant-host").model_copy(update={"home": str(tmp_path / "safe ' $() space")})
    node = remote.RemoteNode(destination, destination.home, "alice")
    result = node.invoke("tools.list", {"literal": "$(never-execute)"})
    assert (result.get("error", {}).get("code") != "participant_unavailable") == valid
    command, kwargs = seen[0]
    assert "StrictHostKeyChecking=yes" in command and "BatchMode=yes" in command
    assert command[-2] == "participant-host"
    assert shlex.split(command[-1])[7] == destination.home
    assert decode(kwargs["input_data"]) == {"literal": "$(never-execute)"}


@pytest.mark.parametrize("failure", ["same-host", "different-source", "not-ready", "simulation", None])
def test_remote_preflight_fails_closed_before_any_proof_job(tmp_path, monkeypatch, failure):
    service = Service(tmp_path / "controller", repository=REPO)
    actual = Service.invoke
    calls = []

    def invoke(node, tool, arguments=None):
        calls.append(tool)
        local = Service(Path(node.home), node.actor, repository=REPO)
        try:
            if tool == "system.doctor":
                return {"ok": True, "result": {"ready_to_attempt_proof_jobs": failure != "not-ready",
                    "platform": "Linux", "architecture": "test", "host": {"name": node.actor,
                        "boot_identity": "same" if failure in {"same-host", "simulation"} else node.actor}}}
            if tool == "implementation.show" and failure == "different-source":
                return {"ok": True, "result": {"source_digest": "0" * 64}}
            return actual(local, tool, arguments)
        finally:
            local.close()

    monkeypatch.setattr(remote.RemoteNode, "invoke", invoke)
    targets = {name: target(tmp_path / name).model_dump() for name in ("alice", "bob", "carol")}
    try:
        simulated = failure == "simulation"
        state = call(service, "demo.create", demo="pilot", targets=None if simulated else targets,
                     simulate_network=simulated, accept_demo_assumptions=True)
        assert "targets" not in state and "instance" not in state
        result = service.invoke("demo.advance", {"demo": "pilot"})
        if failure and not simulated:
            assert result["error"]["code"] == {"same-host": "demo_hosts_not_distinct", "different-source": "demo_source_mismatch",
                                              "not-ready": "demo_host_not_ready"}[failure]
        else:
            assert result["result"]["phase"] == "building"
            assert len(result["result"]["hosts"]) == 3
            if simulated:
                assert result["result"]["simulation"] and "Single-machine simulation" in result["result"]["boundary"]
        assert "jobs.start" not in calls and "candidate.build" not in calls
        changed = dict(targets)
        changed["alice"] = target(tmp_path / "different").model_dump()
        assert service.invoke("demo.create", {"demo": "pilot", "targets": changed, "accept_demo_assumptions": True})["error"]["code"] == "demo_conflict"
    finally:
        service.close()
