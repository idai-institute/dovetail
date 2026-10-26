import os
from pathlib import Path

import pytest

from pxc.agents.workspace import SYNC_MARKER, prepare_workspace, render_agents_md


def test_provider_workspace_layout(make_config, skills_root: Path, dovetail_tree: Path):
    config, _ = make_config("bob", "provider")
    ws = prepare_workspace(config, skills_root)
    assert ws == config.state_dir / "workspace"
    agents_md = (ws / "AGENTS.md").read_text()
    assert "**bob**" in agents_md and "provider" in agents_md
    assert "`pxc-library`" in agents_md and "`exec-1`" in agents_md and "`mallory`" in agents_md
    assert "Dovetail.Exchange.Candidates.bob.N0123456789abR1" in agents_md
    assert (ws / "CLAUDE.md").is_symlink() and os.readlink(ws / "CLAUDE.md") == "AGENTS.md"
    assert (ws / "CLAUDE.md").read_text() == agents_md
    skills = ws / ".agents" / "skills"
    assert sorted(p.name for p in skills.iterdir()) == ["cooperation-protocol", "dovetail-lean-author"]
    assert (skills / "dovetail-lean-author" / "references" / "notes.md").is_file()
    assert not (skills / "cooperation-protocol").is_symlink()  # copied, not linked
    for tool in (".claude", ".codex"):
        link = ws / tool / "skills"
        assert link.is_symlink() and link.resolve() == skills.resolve()
        assert (link / "cooperation-protocol" / "SKILL.md").is_file()
    assert (ws / "dovetail").resolve() == dovetail_tree.resolve()
    target = dovetail_tree / "Dovetail" / "Exchange" / "Candidates" / "bob"
    assert target.is_dir() and (ws / "mine").resolve() == target.resolve()


def test_client_mine_points_at_requests(make_config, skills_root: Path, dovetail_tree: Path):
    config, _ = make_config("alice", "client")
    ws = prepare_workspace(config, skills_root)
    assert (ws / "mine").resolve() == (dovetail_tree / "Dovetail/Exchange/Requests/alice").resolve()
    md = (ws / "AGENTS.md").read_text()
    assert "Dovetail.Exchange.Requests.alice.N0123456789abV1" in md and "draft_spec" in md
    assert "Clients served" not in md  # provider-only line


def test_prepare_is_idempotent_and_resyncs(make_config, skills_root: Path):
    config, _ = make_config("bob", "provider")
    ws = prepare_workspace(config, skills_root)
    before = (ws / "AGENTS.md").stat().st_mtime_ns
    prepare_workspace(config, skills_root)
    assert (ws / "AGENTS.md").stat().st_mtime_ns == before  # unchanged content is not rewritten
    (skills_root / "cooperation-protocol" / "SKILL.md").write_text("---\nname: cooperation-protocol\n---\nv2\n")
    import shutil
    shutil.rmtree(skills_root / "dovetail-lean-author")
    (ws / ".agents" / "skills" / "mine-only").mkdir()  # not ours: must survive the sync
    prepare_workspace(config, skills_root)
    skills = ws / ".agents" / "skills"
    assert (skills / "cooperation-protocol" / "SKILL.md").read_text().endswith("v2\n")
    assert (skills / "cooperation-protocol" / SYNC_MARKER).is_file()
    assert not (skills / "dovetail-lean-author").exists()
    assert (skills / "mine-only").is_dir()


def test_missing_dovetail_tree_is_not_created(make_config, skills_root: Path, tmp_path: Path, monkeypatch):
    config, _ = make_config("bob", "provider")
    missing = tmp_path / "nowhere" / "dovetail"
    monkeypatch.setenv("PXC_DOVETAIL_WORKSPACE", str(missing))
    ws = prepare_workspace(config, skills_root)
    assert (ws / "mine").is_symlink() and not missing.exists()  # dangling until setup-dovetail runs


def test_refuses_to_replace_real_directory(make_config, skills_root: Path):
    config, _ = make_config("bob", "provider")
    ws = config.state_dir / "workspace"
    (ws / "mine").mkdir(parents=True)
    with pytest.raises(FileExistsError):
        prepare_workspace(config, skills_root)


def test_agents_md_mentions_golden_rules(make_config):
    config, _ = make_config("bob", "provider")
    md = render_agents_md(config)
    assert "Never run `lake`" in md and "wait_for_update" in md and "build_package" in md
