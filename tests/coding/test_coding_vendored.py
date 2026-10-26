"""The files copied byte for byte from the thesis still are (hashes in VENDORED.md), and the `pxc coder` commands
print the brief and the registry without calling any model."""

import argparse
import hashlib
import json
import re
from pathlib import Path

import pxc.coding
from pxc.coding.cli import register

from .conftest import SPEC_MODULE, TARGET

PACKAGE_DIR = Path(pxc.coding.__file__).parent


def test_the_verbatim_files_match_the_thesis():
    table = re.findall(r"^\| `([\w.]+)` \| `[\w.]+` \| `([0-9a-f]{64})` \|$", (PACKAGE_DIR / "VENDORED.md").read_text(),
                       re.M)
    assert {name for name, _ in table} == {"registry.py", "codex.py", "codex_models.json", "patch.py", "edits.py"}
    for name, digest in table:
        assert hashlib.sha256((PACKAGE_DIR / name).read_bytes()).hexdigest() == digest, name


def run(*argv: str) -> int:
    parser = argparse.ArgumentParser(prog="pxc")
    register(parser.add_subparsers(dest="command", required=True))
    args = parser.parse_args(list(argv))
    return args.func(args)


def test_coder_models_lists_formats_and_verified_flags(capsys):
    assert run("coder", "models") == 0
    out = capsys.readouterr().out
    rows = {line.split()[0]: line for line in out.splitlines() if line and not line.startswith(("-", " "))}
    assert rows["openai:gpt-6-luna"].rstrip().endswith("yes") and rows["openai:gpt-5.4"].rstrip().endswith("no")
    assert "text_editor_20250728" in rows["claude-(opus|sonnet|haiku|fable|mythos)-[45](-[0-9]+)*"]
    assert "Edit, Write" in rows["deepseek-[a-z0-9.-]+"] and "- gpt-6-luna: 2026-10-08" in out


def test_coder_prompt_prints_the_brief_and_the_tools(layout, capsys):
    assert run("coder", "prompt", "--model", "openai:gpt-6-luna", "--workspace", str(layout.workspace),
               "--task", "Write the package.", "--target", TARGET, "--spec-module", SPEC_MODULE, "--json") == 0
    out = capsys.readouterr().out
    assert out.startswith("===== system (") and "===== user (" in out and "Task: Write the package." in out
    assert "- apply_patch: Use the `apply_patch` tool to edit files." in out and "; verified) =====" in out
    declared = json.loads(out.split("===== tools as declared (responses) =====\n")[1])
    assert declared[-1]["type"] == "custom" and declared[-1]["format"]["syntax"] == "lark"
    assert not any(p.exists() for p in layout.mine.iterdir())  # nothing written

    assert run("coder", "prompt", "--model", "zai:glm-4.6", "--workspace", str(layout.workspace)) == 0
    out = capsys.readouterr().out
    assert "- Edit: Performs exact string replacements in files." in out and "NOT verified" in out
    assert run("coder", "prompt", "--model", "openai:llama-4", "--workspace", str(layout.workspace)) == 1
    assert run("coder", "prompt", "--workspace", str(layout.state)) == 1  # no mine/ there
    assert "error:" in capsys.readouterr().err
