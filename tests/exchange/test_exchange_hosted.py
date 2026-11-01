import argparse
from pathlib import Path


from pxc.core.auth import TokenStore
from pxc.core.db import Database
from pxc.exchange import cli


def test_cli_add_agent(tmp_path: Path, capsys):
    parser = argparse.ArgumentParser(prog="pxc")
    cli.register(parser.add_subparsers(dest="command", required=True))
    db = tmp_path / "ex.db"
    args = parser.parse_args(["exchange", "add-agent", "--db", str(db), "--agent-id", "alice"])
    assert args.func(args) == 0
    token = capsys.readouterr().out.strip()
    args = parser.parse_args(["exchange", "add-agent", "--db", str(db), "--agent-id", "bob",
                              "--token", "pxc_fixed"])
    args.func(args)
    assert capsys.readouterr().out.strip() == "pxc_fixed"
    store = TokenStore(Database(db))
    assert store.lookup(token) == "alice" and store.lookup("pxc_fixed") == "bob"
