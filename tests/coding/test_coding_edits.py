"""Ported from the thesis (lab/tests/test_coding_edits.py, imports changed to pxc.coding). The edit formats coding models
were trained on: OpenAI's V4A patches, Claude Code's str_replace, Anthropic's text
editor (pure functions over in-memory files; no model involved)."""

import re

import pytest

from pxc.coding.edits import EditError, numbered, str_replace, text_editor
from pxc.coding.patch import PatchError, apply_patch, parse_patch

CODE = """def decide(obs, tools):
    acts = []
    price = tools.belief("price:bread", 0.0)
    qty = int(obs["me"]["cash"] // price)
    if qty >= 1:
        acts.append(tools.act("buy", qty=qty))
    return acts
"""

ROUTINE = """def walk(tools, place):
    return tools.act("walk_to", place=place)


def stay(tools):
    return []
"""


def patch(*body: str) -> str:
    return "\n".join(["*** Begin Patch", *body, "*** End Patch"])


# ----------------------------------------------------------------------------------------------------------------------
# V4A (apply_patch)
# ----------------------------------------------------------------------------------------------------------------------


def test_update_with_context_and_scope():
    p = patch("*** Update File: me.py", "@@ def decide(obs, tools):", '     price = tools.belief("price:bread", 0.0)',
              '-    qty = int(obs["me"]["cash"] // price)', '+    qty = int(obs["me"]["cash"] // price) if price else 0',
              "     if qty >= 1:")
    out, changed = apply_patch(p, {"me.py": CODE})
    assert changed == ["M me.py"]
    assert 'if price else 0\n    if qty >= 1:' in out["me.py"] and "// price)\n" not in out["me.py"]


def test_add_delete_move_and_several_files_in_one_patch():
    p = patch("*** Add File: helpers.py", "+def half(x):", "+    return x / 2",
              "*** Update File: routine.py", "*** Move to: moves.py", "@@ def stay(tools):", "-    return []",
              "+    return [tools.act('wait')]",
              "*** Delete File: old.py")
    out, changed = apply_patch(p, {"me.py": CODE, "routine.py": ROUTINE, "old.py": "x = 1\n"})
    assert changed == ["A helpers.py", "M routine.py -> moves.py", "D old.py"]
    assert out["helpers.py"] == "def half(x):\n    return x / 2\n"
    assert "routine.py" not in out and "old.py" not in out and "act('wait')" in out["moves.py"]
    assert out["me.py"] == CODE


def test_multiple_hunks_in_one_file_apply_in_order():
    p = patch("*** Update File: me.py", "@@", "     acts = []", "+    # no price known: buy nothing", "@@",
              "-    return acts", "+    return acts[:1]")
    out, _ = apply_patch(p, {"me.py": CODE})
    assert out["me.py"].splitlines()[2] == "    # no price known: buy nothing"
    assert out["me.py"].endswith("    return acts[:1]\n")


def test_end_of_file_anchors_the_hunk_at_the_end():
    text = "x = 1\ny = 2\nx = 1\n"
    out, _ = apply_patch(patch("*** Update File: c.py", "@@", "-x = 1", "+x = 3", "*** End of File"), {"c.py": text})
    assert out["c.py"] == "x = 1\ny = 2\nx = 3\n"


def test_whitespace_is_matched_leniently_as_codex_does():
    p = patch("*** Update File: me.py", "@@", "     acts = []   ", "-  return acts", "+    return list(acts)")
    out, _ = apply_patch(p, {"me.py": "def decide(obs, tools):\n    acts = []\n    return acts\n"})
    assert out["me.py"].endswith("    return list(acts)\n")


def test_a_heredoc_wrapper_and_a_missing_first_at_at_are_accepted():
    p = "<<'EOF'\n" + patch("*** Update File: me.py", "-    return acts", "+    return []") + "\nEOF"
    out, _ = apply_patch(p, {"me.py": CODE})
    assert out["me.py"].endswith("    return []\n")


def test_several_scopes_narrow_down_step_by_step():
    text = "def a():\n    return 1\n\n\ndef b():\n    x = 1\n    return 1\n"
    p = patch("*** Update File: c.py", "@@ def b():", "@@     x = 1", "-    return 1", "+    return 2")
    out, _ = apply_patch(p, {"c.py": text})
    assert out["c.py"] == "def a():\n    return 1\n\n\ndef b():\n    x = 1\n    return 2\n"


@pytest.mark.parametrize("body, files, error", [
    (["*** Update File: me.py", "@@", "-    return nothing", "+    return acts"], {"me.py": CODE}, "not in the file"),
    (["*** Update File: c.py", "@@", "-    return 1", "+    return 2"],
     {"c.py": "def a():\n    return 1\n\ndef b():\n    return 1\n"}, "occur 2 times"),
    (["*** Update File: c.py", "@@ def nowhere():", "-x", "+y"], {"c.py": "x\n"}, "no line matching '@@ def nowhere"),
    (["*** Update File: gone.py", "@@", "-x", "+y"], {}, "no such file"),
    (["*** Add File: a.py", "def f(): pass"], {}, "must start with '+'"),
    (["*** Update File: c.py", "@@", "x"], {"c.py": "x\n"}, "must start with ' '"),
    (["*** Change File: c.py"], {"c.py": "x\n"}, "expected '*** Add File: '"),
    (["*** Update File: /etc/c.py", "@@", "-x"], {}, "must be relative"),
    (["*** Update File: c.py"], {"c.py": "x\n"}, "has no hunks"),
])
def test_bad_patches_fail_clearly_and_change_nothing(body, files, error):
    before = dict(files)
    with pytest.raises(PatchError, match=re.escape(error)):
        apply_patch(patch(*body), files)
    assert files == before


def test_a_patch_without_its_envelope_is_refused():
    with pytest.raises(PatchError, match="must start with"):
        parse_patch("*** Update File: c.py\n@@\n-x\n+y\n")
    with pytest.raises(PatchError, match="must end with"):
        parse_patch("*** Begin Patch\n*** Delete File: c.py\n")


def test_a_failing_second_file_leaves_the_first_unchanged():
    files = {"me.py": CODE, "routine.py": ROUTINE}
    p = patch("*** Update File: me.py", "@@", "-    return acts", "+    return []",
              "*** Update File: routine.py", "@@", "-    nothing here", "+    x")
    with pytest.raises(PatchError):
        apply_patch(p, files)
    assert files["me.py"] == CODE


# ----------------------------------------------------------------------------------------------------------------------
# str_replace (Claude Code's Edit)
# ----------------------------------------------------------------------------------------------------------------------


def test_str_replace_needs_a_unique_exact_match():
    out = str_replace({"r.py": ROUTINE}, "r.py", "    return []\n", "    return [1]\n")
    assert out["r.py"].endswith("    return [1]\n")
    with pytest.raises(EditError, match="not found"):
        str_replace({"r.py": ROUTINE}, "r.py", "return  []", "x")
    with pytest.raises(EditError, match="occurs 3 times"):
        str_replace({"r.py": ROUTINE}, "r.py", "tools", "t")
    with pytest.raises(EditError, match="the same"):
        str_replace({"r.py": ROUTINE}, "r.py", "tools", "tools")
    with pytest.raises(EditError, match="does not exist"):
        str_replace({}, "r.py", "a", "b")


def test_str_replace_all_and_create():
    out = str_replace({"r.py": ROUTINE}, "r.py", "tools", "t", replace_all=True)
    assert "tools" not in out["r.py"] and out["r.py"].count("(t") == 2
    out = str_replace({}, "new.py", "", "x = 1\n")
    assert out == {"new.py": "x = 1\n"}


def test_trailing_newlines_are_matched_exactly():
    text = "a = 1\nb = 2"  # no newline at the end of the file
    with pytest.raises(EditError, match="not found"):
        str_replace({"t.py": text}, "t.py", "b = 2\n", "b = 3\n")
    with pytest.raises(EditError, match="No match"):
        text_editor({"t.py": text}, {"command": "str_replace", "path": "t.py", "old_str": "b = 2\n", "new_str": ""})


# ----------------------------------------------------------------------------------------------------------------------
# Anthropic's text editor
# ----------------------------------------------------------------------------------------------------------------------


def test_text_editor_view_with_ranges():
    _, out = text_editor({"r.py": ROUTINE}, {"command": "view", "path": "r.py", "view_range": [5, -1]})
    assert out == "     5\tdef stay(tools):\n     6\t    return []"
    _, out = text_editor({"r.py": ROUTINE}, {"command": "view", "path": "r.py", "view_range": [1, 2]})
    assert out.splitlines()[1] == '     2\t    return tools.act("walk_to", place=place)'
    _, listing = text_editor({"r.py": ROUTINE, "a.py": ""}, {"command": "view", "path": "."})
    assert listing == "a.py\nr.py"
    with pytest.raises(EditError, match="invalid view_range"):
        text_editor({"r.py": ROUTINE}, {"command": "view", "path": "r.py", "view_range": [3, 2]})
    assert numbered("x\ny\n", 2) == "     2\ty"


def test_text_editor_str_replace_create_insert():
    files, msg = text_editor({"r.py": ROUTINE}, {"command": "str_replace", "path": "r.py", "old_str": "return []",
                                                 "new_str": "return [1]"})
    assert "exactly one" in msg and files["r.py"].endswith("return [1]\n")
    with pytest.raises(EditError, match="Found 3 matches"):
        text_editor({"r.py": ROUTINE}, {"command": "str_replace", "path": "r.py", "old_str": "tools", "new_str": "t"})
    files, _ = text_editor({}, {"command": "create", "path": "n.py", "file_text": "x = 1\n"})
    assert files == {"n.py": "x = 1\n"}
    files, _ = text_editor({"n.py": "a\nc\n"}, {"command": "insert", "path": "n.py", "insert_line": 1, "insert_text": "b\n"})
    assert files["n.py"] == "a\nb\nc\n"
    files, _ = text_editor({"n.py": "b\n"}, {"command": "insert", "path": "n.py", "insert_line": 0, "insert_text": "a"})
    assert files["n.py"] == "a\nb\n"
    with pytest.raises(EditError, match="between 0 and 1"):
        text_editor({"n.py": "b\n"}, {"command": "insert", "path": "n.py", "insert_line": 5, "insert_text": "a"})
    with pytest.raises(EditError, match="unknown command 'undo_edit'"):
        text_editor({"n.py": "b\n"}, {"command": "undo_edit", "path": "n.py"})


def test_older_text_editor_versions_can_undo():
    undo: dict = {}
    files, _ = text_editor({"n.py": "a\n"}, {"command": "str_replace", "path": "n.py", "old_str": "a", "new_str": "b"},
                           undo=undo)
    files, _ = text_editor(files, {"command": "undo_edit", "path": "n.py"}, undo=undo)
    assert files == {"n.py": "a\n"}
