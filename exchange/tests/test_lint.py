"""The repository lint (`scripts/lint.py` at the repository root) on the exchange, and its comment rule."""
from __future__ import annotations

import importlib.util
import subprocess
import sys

from pxc.core.config import PROJECT_ROOT

REPOSITORY = PROJECT_ROOT.parent
_spec = importlib.util.spec_from_file_location("repo_lint", REPOSITORY / "scripts" / "lint.py")
assert _spec is not None and _spec.loader is not None
lint = importlib.util.module_from_spec(_spec)
sys.modules["repo_lint"] = lint
_spec.loader.exec_module(lint)


def test_exchange_has_no_refused_comments():
    refused = [c for path in lint.tracked() if path.is_relative_to(PROJECT_ROOT) for c in lint.refused(path)]
    assert not refused, "delete these comments, or mark design notes `keep:`\n" + "\n".join(map(str, refused))


def test_exchange_ruff_rules():
    done = subprocess.run([sys.executable, "-m", "ruff", "check", "--output-format", "concise", "."],
                          cwd=PROJECT_ROOT, capture_output=True, text=True)
    assert done.returncode == 0, done.stdout + done.stderr


def test_comment_rule(tmp_path, monkeypatch):
    source = (
        "#!/usr/bin/env python\n"
        "x = 1  # noqa: F401\n"
        "# keep: a load-bearing block\n"
        "# continues here\n"
        "y = 2  # narration\n"
        "\n"
        "# a stray note\n"
        "z = '# not a comment'  # TODO(ANG): owned\n"
    )
    monkeypatch.setattr(lint, "ROOT", tmp_path)
    path = tmp_path / "m.py"
    path.write_text(source)
    assert [(c.line, c.body.strip()) for c in lint.refused(path)] == [(5, "narration"), (7, "a stray note")]
    assert lint.strip(path) == 2
    text = path.read_text()
    assert "narration" not in text and "stray" not in text
    assert "# keep: a load-bearing block\n# continues here\n" in text


def test_comment_rule_lean_keeps_docstrings(tmp_path, monkeypatch):
    source = (
        "/-- The docstring stays. -/\n"
        "theorem t : True := by\n"
        "  -- narration\n"
        "  trivial -- keep: why this step\n"
        "/- a block note -/\n"
        "def s : String := \"-- not a comment\"\n"
    )
    monkeypatch.setattr(lint, "ROOT", tmp_path)
    path = tmp_path / "M.lean"
    path.write_text(source)
    assert [c.line for c in lint.refused(path)] == [3, 5]
    assert lint.strip(path) == 2
    assert path.read_text() == (
        "/-- The docstring stays. -/\n"
        "theorem t : True := by\n"
        "  trivial -- keep: why this step\n"
        "def s : String := \"-- not a comment\"\n"
    )
