"""The `pxc coder` commands print the brief and the registry without calling any model."""

import argparse

from pxc.coding.cli import register

from .conftest import SPEC_MODULE, TARGET


def run(*argv: str) -> int:
    parser = argparse.ArgumentParser(prog="pxc")
    register(parser.add_subparsers(dest="command", required=True))
    args = parser.parse_args(list(argv))
    return args.func(args)


def test_coder_prompt_prints_the_brief_without_writing(layout, capsys):
    assert run("coder", "models") == 0
    assert run("coder", "prompt", "--model", "openai:gpt-6-luna", "--workspace", str(layout.workspace),
               "--task", "Write the package.", "--target", TARGET, "--spec-module", SPEC_MODULE, "--json") == 0
    assert "Task: Write the package." in capsys.readouterr().out
    assert not any(p.exists() for p in layout.mine.iterdir())
    assert run("coder", "prompt", "--model", "openai:llama-4", "--workspace", str(layout.workspace)) == 1
    assert run("coder", "prompt", "--workspace", str(layout.state)) == 1
    assert "error:" in capsys.readouterr().err


def test_codex_models_without_an_installed_codex_fails_cleanly(monkeypatch, capsys):
    from pxc.coding import codex

    monkeypatch.setattr(codex, "codex_source", lambda: None)
    assert run("coder", "codex-models") == 1
    assert "no installed Codex source" in capsys.readouterr().err


def _codex_checkout(root, slugs, grammar_in_assets):
    """A minimal codex-rs/: the bundled models list and the freeform apply_patch spec and grammar."""
    import json
    rs = root / "codex-rs"
    (rs / "models-manager").mkdir(parents=True)
    (rs / "models-manager" / "models.json").write_text(json.dumps(
        {"models": [{"slug": s, "apply_patch_tool_type": "freeform"} for s in slugs]}))
    handlers = rs / "core" / "src" / "tools" / "handlers"
    handlers.mkdir(parents=True)
    include = 'include_str!("../../../assets/tools/apply_patch.lark")' if grammar_in_assets else '""'
    (handlers / "apply_patch_spec.rs").write_text(
        f'const G: &str = {include};\ndescription: "Edit files.".to_string(),\n')
    lark = rs / "core" / "assets" / "tools" if grammar_in_assets else handlers
    lark.mkdir(parents=True, exist_ok=True)
    (lark / "apply_patch.lark").write_text("start: patch\n")
    return rs


def test_codex_models_reads_a_checkout_keeps_dropped_models_and_finds_the_moved_grammar(tmp_path, monkeypatch):
    from pxc.coding import codex

    previous = {"models": {"gpt-old": {"apply_patch_tool_type": "function", "from": "bundled models.json"},
                           "gpt-kept": {"apply_patch_tool_type": "freeform", "from": "bundled models.json"}}}
    for in_assets in (True, False):
        rs = _codex_checkout(tmp_path / f"rust-v9.{int(in_assets)}", ["gpt-new", "gpt-kept"], in_assets)
        snap = codex.scrape(rs, cache=None, previous=previous)
        assert snap["apply_patch_freeform"] == {"description": "Edit files.", "grammar": "start: patch\n"}
        assert snap["sources"]["codex_rs"] == f"rust-v9.{int(in_assets)}/codex-rs"
        assert snap["sources"]["kept_from_earlier_snapshot"] == ["gpt-old"]
        assert snap["models"]["gpt-old"] == {"apply_patch_tool_type": "function",
                                             "from": "earlier snapshot (bundled models.json)"}
        assert snap["models"]["gpt-kept"]["from"] == "bundled models.json"
    again = codex.scrape(rs, cache=None, previous=snap)
    assert again["models"]["gpt-old"]["from"] == "earlier snapshot (bundled models.json)"

    written = []
    monkeypatch.setattr(codex, "snapshot_data", lambda: previous)
    monkeypatch.setattr(codex, "write", written.append)
    assert run("coder", "codex-models", "--source", str(rs), "--write") == 0
    assert written[0]["models"]["gpt-new"]["apply_patch_tool_type"] == "freeform"
    assert written[0]["models"]["gpt-old"]["apply_patch_tool_type"] == "function"
