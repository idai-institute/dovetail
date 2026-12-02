"""Open registration: a self-made `<agent_id>.<secret>` token registers its id on first use, up to a cap."""
import json
import os
from pathlib import Path

import pytest

from pxc.cli import main
from pxc.core.auth import TokenStore, new_open_token
from pxc.core.db import Database


@pytest.fixture
def store(tmp_path: Path) -> TokenStore:
    return TokenStore(Database(tmp_path / "x.db"))


def test_closed_by_default(store: TokenStore):
    assert store.lookup(new_open_token("carol")) is None


def test_first_use_registers_and_binds_the_id(store: TokenStore):
    store.open_registration = 10
    token = new_open_token("carol")
    assert store.lookup(token) == "carol" and store.lookup(token) == "carol"
    assert store.lookup(new_open_token("carol")) is None


def test_issued_ids_cannot_be_claimed(store: TokenStore):
    store.issue("bob")
    store.open_registration = 10
    assert store.lookup(new_open_token("bob")) is None


def test_malformed_tokens_register_nothing(store: TokenStore):
    store.open_registration = 10
    for token in ("carol", "carol.short", "Carol." + "a" * 40, "def." + "a" * 40, "carol." + "a" * 40 + "!"):
        assert store.lookup(token) is None


def test_cap_and_kill_switch(store: TokenStore):
    store.open_registration = 2
    first, second = new_open_token("a1"), new_open_token("a2")
    assert store.lookup(first) == "a1" and store.lookup(second) == "a2"
    assert store.lookup(new_open_token("a3")) is None
    store.open_registration = 0
    assert store.lookup(first) == "a1" and store.lookup(new_open_token("a4")) is None


def test_agent_token_writes_one_token_for_every_server(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    config = tmp_path / "carol.toml"
    config.write_text('agent_id = "carol"\nrole = "client"\n'
                      '[[exchanges]]\nexchange_id = "exchange-x"\nurl = "http://x"\ntoken_env = "PXC_TOKEN_CAROL_X"\n'
                      '[[executors]]\nexecutor_id = "exec1"\nurl = "http://e"\n'
                      '[policy]\nagent_id = "carol"\n[backends.negotiator]\nkind = "claude"\n')
    assert main(["agent", "token", "--config", str(config)]) == 0
    out = json.loads(capsys.readouterr().out)
    env = Path(out["env_file"])
    assert env == tmp_path / "carol.env" and oct(os.stat(env).st_mode & 0o777) == "0o600"
    values = dict(line.split("=", 1) for line in env.read_text().splitlines())
    assert sorted(values) == ["PXC_EXECUTOR_TOKEN_CAROL_EXEC1", "PXC_TOKEN_CAROL_X"]
    token = next(iter(values.values()))
    assert set(values.values()) == {token} and token.startswith("carol.")
    store = TokenStore(Database(tmp_path / "x.db"), open_registration=1)
    assert store.lookup(token) == "carol"
    assert main(["agent", "token", "--config", str(config)]) == 2


def test_host_toml_opens_both_servers(tmp_path: Path):
    from pxc.host.app import build_executor_app, build_host
    from pxc.host.world import init_world, load_executor, load_host
    from pxc.core.config import PROJECT_ROOT
    scripts = PROJECT_ROOT / "demo" / "scenarios" / "library"
    host_toml = init_world(tmp_path / "world", lean="fake", scripts=scripts)
    assert "open_registration = 0\n" in host_toml.read_text()
    host_toml.write_text(host_toml.read_text().replace("open_registration = 0\n", "open_registration = 5\n"))
    host = load_host(host_toml)
    assert host.open_registration == 5
    served = build_host(host, run_providers=False)
    assert {x.tokens.open_registration for x in served.exchanges.values()} == {5}
    _, executor = build_executor_app(load_executor(host_toml.parent / "executor.toml"),
                                     workspace=host.dovetail_workspace, open_registration=host.open_registration)
    assert executor.tokens.open_registration == 5
    assert load_host(init_world(tmp_path / "closed", lean="fake", scripts=scripts)).open_registration == 0


def test_join_writes_a_no_lean_client_for_the_host(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                   capsys: pytest.CaptureFixture[str]):
    from pxc.agents.backends.claude import ClaudeBackend
    from pxc.agents.cli import _load
    assert main(["agent", "join", "https://demo.example/", "--dir", str(tmp_path)]) == 0
    printed = capsys.readouterr().out
    assert "agent call --config" in printed and "claude mcp add pxc --" in printed
    monkeypatch.setattr(os, "environ", {k: v for k, v in os.environ.items() if "CLIENT" not in k})
    config = _load(str(tmp_path / "client.toml"))
    assert config.agent_id == "client" and config.lean == "none" and config.role == "client"
    assert config.exchanges[0].url == "https://demo.example/exchange/mcp"
    assert config.executors[0].url == "https://demo.example/executor/mcp"
    assert config.library_url == "https://demo.example/library/mcp"
    assert config.backends["negotiator"].kind == "claude"
    assert os.environ["PXC_TOKEN_CLIENT_EXCHANGE_X"].startswith("client.")
    assert os.environ["PXC_EXECUTOR_TOKEN_CLIENT_EXEC1"] == os.environ["PXC_TOKEN_CLIENT_EXCHANGE_X"]
    rules = ClaudeBackend.private_path_rules(config.state_dir, tmp_path / "client.toml")
    assert f"Read(/{(tmp_path / 'client.env').resolve()})" in rules
    assert main(["agent", "join", "https://demo.example", "--dir", str(tmp_path)]) == 2
    assert main(["agent", "join", "https://demo.example", "--name", "Bad-Name", "--dir", str(tmp_path)]) == 2


def test_call_lists_and_calls_gateway_tools(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                            capsys: pytest.CaptureFixture[str]):
    monkeypatch.setattr(os, "environ", {k: v for k, v in os.environ.items() if "CLIENT" not in k})
    assert main(["agent", "join", "https://demo.example", "--dir", str(tmp_path)]) == 0
    capsys.readouterr()
    config = str(tmp_path / "client.toml")
    assert main(["agent", "call", "--config", config]) == 0
    listed = capsys.readouterr().out
    assert all(f"{tool}\n" in listed for tool in ("draft_spec", "verify_proposal", "accept", "start_run"))
    assert main(["agent", "call", "--config", config, "my_policy"]) == 0
    assert json.loads(capsys.readouterr().out)["policy"]["trusted_libraries"] == ["pxc-library"]
    assert main(["agent", "call", "--config", config, "draft_spec", "provider=bob", "title=T", "english=x",
                 "lean_text=theorem t : True := trivial"]) == 1
    assert "runs without Lean" in capsys.readouterr().err


def test_shared_ids_take_any_token_outside_the_cap(store: TokenStore):
    store.issue("bob")
    store.shared = frozenset({"client"})
    first, second = new_open_token("client"), new_open_token("client")
    assert store.lookup(first) == "client" and store.lookup(second) == "client" and store.lookup(first) == "client"
    assert store.lookup(new_open_token("carol")) is None
    store.open_registration = 1
    assert store.lookup(new_open_token("carol")) == "carol" and store.lookup(new_open_token("dave")) is None
    assert store.lookup(new_open_token("bob")) is None
    store.shared = frozenset()
    assert store.lookup(first) == "client" and store.lookup(new_open_token("client")) is None
