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
    assert not any(p.exists() for p in layout.mine.iterdir())  # nothing written
    assert run("coder", "prompt", "--model", "openai:llama-4", "--workspace", str(layout.workspace)) == 1
    assert run("coder", "prompt", "--workspace", str(layout.state)) == 1  # no mine/ there
    assert "error:" in capsys.readouterr().err


def test_codex_models_without_an_installed_codex_fails_cleanly(monkeypatch, capsys):
    from pxc.coding import codex

    monkeypatch.setattr(codex, "codex_source", lambda: None)
    assert run("coder", "codex-models") == 1
    assert "no installed Codex source" in capsys.readouterr().err
