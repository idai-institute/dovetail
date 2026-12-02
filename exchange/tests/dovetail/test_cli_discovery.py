"""Public CLI discovery and the boundary around private node state."""
import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO

import pytest

from pxc.dovetail import cli
from pxc.dovetail.service import Service


def run_cli(*args, terminal=False, expected=0):
    output = StringIO()
    output.isatty = lambda: terminal
    with redirect_stdout(output):
        assert cli.main(list(args)) == expected
    return output.getvalue()


@pytest.mark.parametrize("kind", ["missing", "shared", "symlink"])
def test_discovery_works_without_opening_home(tmp_path, monkeypatch, kind):
    home = tmp_path / "node"
    shared = tmp_path / "shared"
    shared.mkdir()
    if kind == "shared":
        home.mkdir()
        home.chmod(0o755)
    elif kind == "symlink":
        home.symlink_to(shared)
    monkeypatch.chdir(shared)
    monkeypatch.setenv("DOVETAIL_HOME", str(home))
    for argv in (["tools"], ["tools", "list"], ["call", "tools.list"]):
        listed = json.loads(run_cli(*argv))
        assert listed["tool"] == "tools.list"
        assert any(t["name"] == "project.create" for t in listed["result"]["tools"])
    described = json.loads(run_cli("tools", "describe", "project.create"))
    assert described["result"] in listed["result"]["tools"]
    found = json.loads(run_cli("tools", "search", "voting"))["result"]["tools"]
    assert 0 < len(found) < len(listed["result"]["tools"])
    assert all("voting" in (t["name"] + " " + t["description"]).lower() for t in found)
    assert not list(shared.iterdir())
    if kind == "missing":
        assert not home.exists()
    else:
        error = json.loads(run_cli("call", "identity.create", "--json", '{"identity":"alice"}', expected=1))
        assert error["error"]["code"] == "unsafe_home"
        assert not list(home.iterdir())


def test_terminal_discovery_and_explicit_machine_output(tmp_path, monkeypatch):
    monkeypatch.setenv("DOVETAIL_HOME", str(tmp_path / "missing"))
    assert "Getting started" in run_cli(terminal=True)
    assert "dovetail tools search" in run_cli("tools", terminal=True)
    details = run_cli("tools", "describe", "project.create", terminal=True)
    assert "Required arguments: project, goal, profile, participants" in details
    for args in (["--pretty", "tools", "describe", "project.create"], ["tools", "describe", "project.create", "--format", "json"]):
        assert json.loads(run_cli(*args, terminal=True))["result"]["name"] == "project.create"
    assert "No tools matched" in run_cli("tools", "search", "absent-keyword", "--format", "text")
    errors = StringIO()
    with redirect_stderr(errors):
        run_cli("tools", "describe", "missing-tool", terminal=True, expected=1)
    assert "dovetail tools search" in errors.getvalue()
    assert not (tmp_path / "missing").exists()


def test_discovery_catalog_matches_node_and_can_only_describe_tools(tmp_path):
    unused = tmp_path / "missing"
    discovery = Service(unused, discovery_only=True)
    node = Service(tmp_path / "node")
    try:
        assert discovery.invoke("tools.list")["result"] == node.invoke("tools.list")["result"]
        assert discovery.invoke("identity.create", {"identity": "alice"})["error"]["code"] == "state_required"
        assert not unused.exists()
    finally:
        discovery.close()
        node.close()
