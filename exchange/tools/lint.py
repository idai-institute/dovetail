"""Project lint. Mandatory on the core (`[tool.pxc.lint] core`, the code the README presents); warnings elsewhere.

Mandatory on the core:
- ruff with the rules in `[tool.ruff.lint]` of pyproject.toml (bugs: pyflakes, syntax, pylint errors, bugbear);
- comments: none, except tool directives (`noqa`, `type: ignore`, `pragma`, `fmt:`, ...), an owned
  `TODO(name): ...`, or a load-bearing comment marked `# keep: ...` (a block of own-line comments needs the
  marker on its first line only).

Warnings: the same two checks on `[tool.pxc.lint] other`, and ruff with the `advisory` rules everywhere.

    .venv/bin/python tools/lint.py                 # exit 1 if a mandatory check fails
    .venv/bin/python tools/lint.py --fix-comments  # delete every comment the rule refuses, everywhere
"""
from __future__ import annotations

import argparse
import ast
import io
import re
import subprocess
import sys
import tokenize
import tomllib
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONFIG = tomllib.loads((ROOT / "pyproject.toml").read_text())["tool"]["pxc"]["lint"]
CORE: list[str] = CONFIG["core"]
OTHER: list[str] = CONFIG["other"]

ALLOWED = re.compile(r"#\s*(keep:|noqa\b|type:|pyright:|pragma\b|fmt:|ruff:|TODO\(\w+\))")
KEEP = re.compile(r"#\s*keep:")


@dataclass(frozen=True)
class Comment:
    path: Path
    line: int
    col: int
    own_line: bool
    text: str

    def __str__(self) -> str:
        return f"{self.path.relative_to(ROOT)}:{self.line}:{self.col + 1}: {self.text}"


def python_files(tops: list[str]) -> list[Path]:
    excluded = [ROOT / e for e in CONFIG["comment-exclude"]]
    files = []
    for top in tops:
        for path in sorted((ROOT / top).rglob("*.py")):
            if not any(path.is_relative_to(e) for e in excluded) and "__pycache__" not in path.parts:
                files.append(path)
    return files


def refused_comments(path: Path, source: str | None = None) -> list[Comment]:
    source = path.read_text() if source is None else source
    refused: list[Comment] = []
    kept_block_line = None
    for tok in tokenize.generate_tokens(io.StringIO(source).readline):
        if tok.type != tokenize.COMMENT:
            continue
        line, col = tok.start
        own_line = tok.line[:col].strip() == ""
        text = tok.string
        if line == 1 and text.startswith("#!") or line <= 2 and "-*- coding" in text:
            continue
        if own_line and (KEEP.match(text) or kept_block_line == line - 1):
            kept_block_line = line
            continue
        kept_block_line = None
        if not ALLOWED.match(text):
            refused.append(Comment(path, line, col, own_line, text))
    return refused


def strip_comments(path: Path) -> int:
    """Delete the refused comments of one file; the syntax tree must not change."""
    source = path.read_text()
    refused = refused_comments(path, source)
    if not refused:
        return 0
    lines = source.splitlines(keepends=True)
    whole = {c.line for c in refused if c.own_line}
    inline = {c.line: c.col for c in refused if not c.own_line}
    kept: list[str] = []
    gaps: list[int] = []
    for number, line in enumerate(lines, 1):
        if number in whole:
            if not gaps or gaps[-1] != len(kept):
                gaps.append(len(kept))
            continue
        if number in inline:
            ending = line[len(line.rstrip("\r\n")):]
            line = line[:inline[number]].rstrip() + ending
        kept.append(line)
    drop: set[int] = set()
    for gap in gaps:
        start, end = gap, gap
        while start > 0 and not kept[start - 1].strip():
            start -= 1
        while end < len(kept) and not kept[end].strip():
            end += 1
        nxt = kept[end] if end < len(kept) else ""
        limit = 0 if start == 0 or end == len(kept) else (1 if nxt[:1] in (" ", "\t") else 2)
        drop.update(range(start + limit, end))
    result = "".join(line for i, line in enumerate(kept) if i not in drop)
    if ast.dump(ast.parse(source)) != ast.dump(ast.parse(result)):
        raise RuntimeError(f"{path}: stripping comments would change the code")
    path.write_text(result)
    return len(refused)


def ruff(tops: list[str], *args: str) -> list[str]:
    done = subprocess.run(
        [sys.executable, "-m", "ruff", "check", "--output-format", "concise", "--exit-zero", *args,
         *(str(ROOT / top) for top in tops)],
        cwd=ROOT, capture_output=True, text=True)
    if done.returncode != 0:
        raise RuntimeError(f"ruff failed to run:\n{done.stderr}")
    return [line for line in done.stdout.splitlines() if re.match(r".+:\d+:\d+: ", line)]


def ruff_rules(tops: list[str]) -> list[str]:
    """Findings of the pyproject ruff rules."""
    return ruff(tops)


def advisory() -> list[str]:
    """Findings of the advisory ruff rules, everywhere."""
    return ruff(CORE + OTHER, "--select", ",".join(CONFIG["advisory"]))


def comments(tops: list[str]) -> list[Comment]:
    return [c for path in python_files(tops) for c in refused_comments(path)]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--fix-comments", action="store_true", help="delete every refused comment")
    args = parser.parse_args()
    if args.fix_comments:
        removed = sum(strip_comments(path) for path in python_files(CORE + OTHER))
        print(f"removed {removed} comments")
    errors = ruff_rules(CORE) + list(map(str, comments(CORE)))
    warnings = ruff_rules(OTHER) + list(map(str, comments(OTHER))) + advisory()
    if errors:
        print(f"mandatory ({', '.join(CORE)}), {len(errors)} errors:\n" + "\n".join(errors))
    if warnings:
        print(f"warnings, {len(warnings)}:\n" + "\n".join(warnings))
    print("lint: FAILED" if errors else f"lint: mandatory checks pass ({len(warnings)} warnings)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
