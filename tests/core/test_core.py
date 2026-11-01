import os
from pathlib import Path

import pytest

from pxc.core.config import load_env
from pxc.core.db import Database
from pxc.core.digest import digest
from pxc.core.models import AgentCard, Package


def test_digest_is_canonical_and_model_aware():
    a = {"b": 1, "a": [1, {"y": 2, "x": "é"}]}
    b = {"a": [1, {"x": "é", "y": 2}], "b": 1}
    assert digest(a) == digest(b)
    package = Package(files={"Dovetail/X.lean": "def x := 1"}, manifest={"module": "Dovetail.X"})
    assert digest(package) == digest(package.model_dump(mode="json"))


def test_models_validate_agent_ids():
    AgentCard(agent_id="alice_1")
    for bad in ("Alice", "def", "end"):  # ids become Lean module names
        with pytest.raises(ValueError):
            AgentCard(agent_id=bad)


def test_database_migrations_are_incremental(tmp_path: Path):
    path = tmp_path / "x.db"
    db = Database(path, ["CREATE TABLE a (x INTEGER)"])
    db.execute("INSERT INTO a VALUES (1)")
    db.close()
    db = Database(path, ["CREATE TABLE a (x INTEGER)", "CREATE TABLE b (y TEXT); CREATE INDEX bi ON b(y)"])
    assert db.one("SELECT x FROM a")["x"] == 1
    assert db.one("PRAGMA user_version")[0] == 2
    with pytest.raises(RuntimeError):
        with db.transaction() as conn:
            conn.execute("INSERT INTO a VALUES (2)")
            raise RuntimeError
    assert len(db.all("SELECT * FROM a")) == 1


def test_load_env_does_not_override_and_can_be_disabled(tmp_path: Path, monkeypatch):
    env = tmp_path / ".env"
    env.write_text("PXC_T1=a\nexport PXC_T2='b'\n# c\n")
    monkeypatch.setenv("PXC_T1", "keep")
    monkeypatch.delenv("PXC_T2", raising=False)
    load_env(env)
    assert os.environ["PXC_T1"] == "keep" and os.environ["PXC_T2"] == "b"
    env.write_text("PXC_T3=secret\n")
    monkeypatch.delenv("PXC_T3", raising=False)
    monkeypatch.setenv("PXC_NO_DOTENV", "1")
    assert load_env(env) == {} and "PXC_T3" not in os.environ
