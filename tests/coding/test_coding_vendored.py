"""The files copied byte for byte from the thesis still are (hashes in VENDORED.md), and the `pxc coder` commands
print the brief and the registry without calling any model."""

import argparse
import hashlib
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


def test_coder_prompt_prints_the_brief_without_writing(layout, capsys):
    assert run("coder", "models") == 0
    assert run("coder", "prompt", "--model", "openai:gpt-6-luna", "--workspace", str(layout.workspace),
               "--task", "Write the package.", "--target", TARGET, "--spec-module", SPEC_MODULE, "--json") == 0
    assert "Task: Write the package." in capsys.readouterr().out
    assert not any(p.exists() for p in layout.mine.iterdir())  # nothing written
    assert run("coder", "prompt", "--model", "openai:llama-4", "--workspace", str(layout.workspace)) == 1
    assert run("coder", "prompt", "--workspace", str(layout.state)) == 1  # no mine/ there
    assert "error:" in capsys.readouterr().err
