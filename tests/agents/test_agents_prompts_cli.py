import argparse
import json
import os
import sys
from datetime import UTC, datetime, timedelta
from pathlib import Path

from pxc.agents import cli, prompts
from pxc.core.models import Event

NOW = datetime(2026, 3, 2, 9, 0, tzinfo=UTC)


def _event(event_id: int, kind: str, actor: str, **data) -> Event:
    return Event(event_id=event_id, exchange_id="exchange-x", neg_id="ng_00000000000a", kind=kind, actor=actor,
                 data=data, at=NOW - timedelta(hours=1))


def test_system_prompts_are_role_specific():
    client, provider = prompts.system_prompt("client", "alice"), prompts.system_prompt("provider", "bob")
    assert "alice" in client and "CLIENT" in client and "verify_proposal" in client
    assert "bob" in provider and "PROVIDER" in provider and "self_check" in provider
    for text in (client, provider):
        assert "cooperation-protocol" in text and "dovetail-lean-author" in text


def test_turn_prompt_sections():
    neg = {"neg_id": "ng_00000000000a", "exchange_id": "exchange-x", "client": "alice", "provider": "bob",
           "title": "Names only", "state": "countered", "round": 1, "spec_version": 2,
           "deadline_at": (NOW + timedelta(days=1, hours=2, minutes=5)).isoformat(),
           "specs": [{"version": 2, "source": {"module": "Dovetail.Exchange.Requests.alice.N00000000000aV2"},
                      "source_sha256": "a" * 64}],
           "proposals": [], "messages": [{"sender": "alice", "text": "Drop the email field.",
                                          "at": NOW.isoformat()}],
           "reviews": [], "decline": None, "agreement": None}
    text = prompts.turn_prompt(agent_id="bob", role="provider", exchange_id="exchange-x",
                               neg_id="ng_00000000000a", now=NOW,
                               events=[_event(7, "countered", "alice", spec_version=2, source_sha256="a" * 64)],
                               negotiation=neg)
    assert "# Wake-up: negotiation `ng_00000000000a`" in text
    assert "#7  alice: countered (spec_version=2, source_sha256=aaaaaaaaaaaa...)" in text
    assert "State: **countered**" in text and "1d 2h 5m left" in text
    assert "Drop the email field." in text and "N00000000000aV2" in text
    assert prompts.EXPECTED["provider"]["countered"] in text


def test_turn_prompt_message_and_missing_negotiation():
    text = prompts.turn_prompt(agent_id="alice", role="client", exchange_id="x", neg_id="ng_00000000000a", now=NOW,
                               events=[_event(1, "message", "bob", text="hello")], negotiation=None)
    assert "> hello" in text and "get_negotiation" in text


def test_kickoff_prompt():
    text = prompts.kickoff_prompt(agent_id="alice", provider="bob", task="Only names.", exchange_id=None,
                                  now=NOW, respond_days=2, title="Names")
    assert "Only names." in text and 'draft_spec(provider="bob"' in text
    assert "pose_problem(neg_id, respond_days=2)" in text and "gateway picks an exchange" in text


def test_remaining_time_formatting():
    assert prompts.fmt_remaining(NOW + timedelta(minutes=5), NOW) == "5m left"
    assert prompts.fmt_remaining(NOW - timedelta(days=2, minutes=1), NOW) == "OVERDUE by 2d 0h 1m"
    assert prompts.fmt_remaining(None, NOW) == "no deadline"


# --- CLI ---------------------------------------------------------------------------------------

def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="pxc")
    cli.register(parser.add_subparsers(dest="command", required=True))
    return parser


def _run(*argv: str) -> int:
    args = _parser().parse_args(list(argv))
    return args.func(args)


def test_cli_parses_every_command():
    parser = _parser()
    assert parser.parse_args(["agent", "run", "--config", "a.toml", "--once"]).once
    ask = parser.parse_args(["agent", "ask", "--config", "a.toml", "--provider", "bob", "--task", "English"])
    assert ask.provider == "bob" and ask.task == "English"
    assert parser.parse_args(["agent", "codex-login", "--config", "a.toml", "--auth-json", "x"]).auth_json == "x"
    assert parser.parse_args(["agent", "backends"]).func is cli.cmd_backends


def test_cli_backends_and_workspace(make_config, capsys):
    assert _run("agent", "backends") == 0
    names = capsys.readouterr().out.split()
    assert {"codex", "claude", "scripted"} <= set(names)
    _, path = make_config("bob", "provider")
    assert _run("agent", "workspace", "--config", str(path)) == 0
    out = json.loads(capsys.readouterr().out)
    assert Path(out["agents_md"]).is_file()


def test_cli_codex_login_copies_auth_json(make_config, tmp_path: Path, capsys):
    _, path = make_config("bob", "provider", kind="codex")
    auth = tmp_path / "auth.json"
    auth.write_text('{"OPENAI_API_KEY": "sk-x"}')
    assert _run("agent", "codex-login", "--config", str(path), "--auth-json", str(auth)) == 0
    home = tmp_path / "agents" / "state" / "bob" / "codex"
    assert (home / "auth.json").read_text() == auth.read_text()
    assert os.stat(home / "auth.json").st_mode & 0o777 == 0o600
    assert 'cli_auth_credentials_store = "file"' in (home / "config.toml").read_text()


def test_cli_codex_login_with_api_key(make_config, tmp_path: Path, monkeypatch, capsys):
    fake = tmp_path / "fake-codex"
    log = tmp_path / "login.json"
    fake.write_text(f"#!{sys.executable}\nimport json, os, sys\n"
                    f"json.dump({{'argv': sys.argv[1:], 'home': os.environ['CODEX_HOME'], "
                    f"'stdin': sys.stdin.read()}}, open({str(log)!r}, 'w'))\n")
    fake.chmod(0o755)
    monkeypatch.setenv("PXC_CODEX_BIN", str(fake))
    monkeypatch.setenv("PXC_TEST_KEY", "sk-from-env")
    _, path = make_config("bob", "provider", kind="codex")
    assert _run("agent", "codex-login", "--config", str(path), "--api-key-env", "PXC_TEST_KEY") == 0
    got = json.loads(log.read_text())
    assert got["argv"] == ["login", "--with-api-key"] and got["stdin"].strip() == "sk-from-env"
    assert got["home"].endswith("state/bob/codex")
    monkeypatch.delenv("PXC_TEST_KEY")
    assert _run("agent", "codex-login", "--config", str(path), "--api-key-env", "PXC_TEST_KEY") == 2
