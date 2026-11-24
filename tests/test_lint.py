"""The project lint (tools/lint.py): mandatory on the core, warnings elsewhere."""
from __future__ import annotations

import importlib.util
import sys
import warnings
from collections import Counter

from pxc.core.config import PROJECT_ROOT

_spec = importlib.util.spec_from_file_location("pxc_lint", PROJECT_ROOT / "tools" / "lint.py")
assert _spec is not None and _spec.loader is not None
lint = importlib.util.module_from_spec(_spec)
sys.modules["pxc_lint"] = lint
_spec.loader.exec_module(lint)


def test_core_ruff_rules():
    findings = lint.ruff_rules(lint.CORE)
    assert not findings, "\n".join(findings)


def test_core_has_no_comments_except_load_bearing():
    refused = lint.comments(lint.CORE)
    assert not refused, "delete these comments, or mark load-bearing ones `# keep:`\n" + "\n".join(map(str, refused))


def test_everything_else_warns():
    findings = lint.ruff_rules(lint.OTHER) + lint.advisory()
    rules = Counter(line.split(": ", 1)[1].split()[0] for line in findings)
    rules["comment"] = len(lint.comments(lint.OTHER))
    if total := rules.total():
        top = ", ".join(f"{rule} {n}" for rule, n in rules.most_common(8) if n)
        warnings.warn(f"{total} lint warnings ({top}); run tools/lint.py for the list", stacklevel=1)


def test_comment_rule(tmp_path):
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
    path = tmp_path / "m.py"
    path.write_text(source)
    assert [(c.line, c.text) for c in lint.refused_comments(path)] == [(5, "# narration"), (7, "# a stray note")]
    assert lint.strip_comments(path) == 2
    text = path.read_text()
    assert "narration" not in text and "stray" not in text
    assert "# keep: a load-bearing block\n# continues here\n" in text
