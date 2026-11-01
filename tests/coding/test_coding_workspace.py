"""The disk-backed workspace: mine/ is the only writable folder (.lean files, never leading outside it), dovetail/ and
context/ are read-only, and every edit format applies to the real files."""

import os

import pytest

from pxc.coding.registry import coder_spec
from pxc.coding.tools import READ_BYTES, Workspace, WorkspaceError

from .conftest import PACKAGE, SPEC, TARGET, TARGET_PATH

PATCH_FMT = coder_spec("openai:gpt-6-luna").format
EDIT_FMT = coder_spec("deepseek:deepseek-chat").format
EDITOR_FMT = coder_spec("anthropic:claude-opus-5-5").format


def workspace(layout, fmt=EDIT_FMT, **kw):
    return Workspace(layout.workspace, fmt, lambda modules: f"ok: {modules}", **kw)


def test_the_layout_names_the_party_and_its_modules(layout):
    ws = workspace(layout, context={"problem.md": "Write the package.\n"})
    assert (ws.agent_id, ws.area, ws.tree) == ("bob", "Candidates", layout.tree.resolve())
    assert ws.module(TARGET_PATH) == TARGET and ws.path_of(TARGET) == TARGET_PATH
    assert ws.path_of("Dovetail.Exchange.Requests.alice.N0123456789abV1") is None
    listing = ws.listing()
    assert "mine/" in listing and "context/problem.md" in listing and "dovetail/" in listing
    with pytest.raises(WorkspaceError, match="not to 'carol'"):
        workspace(layout, agent_id="carol")
    with pytest.raises(WorkspaceError, match="not in Requests"):
        workspace(layout, area="Requests")
    with pytest.raises(WorkspaceError, match="not in"):
        workspace(layout, dovetail_root=layout.state)


def test_a_workspace_without_its_own_folder_is_refused(layout, tmp_path):
    bare = tmp_path / "bare"
    (bare / "mine").mkdir(parents=True)  # a plain folder is not a party's folder in the Dovetail tree
    with pytest.raises(WorkspaceError, match="not a party's own folder"):
        Workspace(bare, EDIT_FMT, lambda m: "")


def test_writes_go_to_the_real_file_under_mine(layout):
    ws = workspace(layout)
    out, error = ws.call("Write", {"file_path": TARGET_PATH, "content": PACKAGE})
    assert not error and "created" in out
    assert (layout.mine / "N0123456789abR1.lean").read_text() == PACKAGE
    assert ws.changed == [TARGET] and ws.dirty
    out, error = ws.call("Edit", {"file_path": f"{layout.workspace}/{TARGET_PATH}", "old_string": "n + 0",
                                  "new_string": "n"})  # the workspace's absolute path is accepted too
    assert not error and "def answer (n : Nat) : Nat := n\n" in (layout.mine / "N0123456789abR1.lean").read_text()
    out, error = ws.call("Write", {"file_path": "/workspace/mine/Helpers/Arith.lean", "content": "def x := 1\n"})
    assert not error and (layout.mine / "Helpers" / "Arith.lean").is_file()
    assert ws.changed == [TARGET, TARGET.rpartition(".")[0] + ".Helpers.Arith"]


@pytest.mark.parametrize("path, error", [
    ("mine/../../Requests/alice/N0123456789abV1.lean", "may not contain '..'"),
    ("mine/notes.md", "only .lean files"),
    ("mine/bad-name.lean", "Lean identifier"),
    ("dovetail/Dovetail/Core.lean", "read-only (dovetail/ is the Dovetail library)"),
    ("dovetail/Dovetail/Exchange/Candidates/bob/X.lean", "read-only (dovetail/"),
    ("context/problem.md", "read-only (context/ is for reading)"),
    ("AGENTS.md", "only under mine/"),
])
def test_nothing_outside_mine_or_other_than_lean_can_be_written(layout, path, error):
    ws = workspace(layout, context={"problem.md": "x\n"})
    before = {p: p.read_bytes() for p in layout.tree.rglob("*") if p.is_file()}
    out, is_error = ws.call("Write", {"file_path": path, "content": "def x := 1\n"})
    assert is_error and error in out
    assert {p: p.read_bytes() for p in layout.tree.rglob("*") if p.is_file()} == before
    assert ws.context["context/problem.md"] == "x\n" and not ws.changed


def test_a_symlink_inside_mine_cannot_lead_outside_it(layout):
    (layout.mine / "Escape.lean").symlink_to(layout.tree / "Dovetail" / "Core.lean")
    (layout.mine / "Out").symlink_to(layout.tree / "Dovetail", target_is_directory=True)
    ws = workspace(layout)
    out, error = ws.call("Edit", {"file_path": "mine/Escape.lean", "old_string": "Dovetail", "new_string": "X"})
    assert error and "outside mine/" in out
    out, error = ws.call("Write", {"file_path": "mine/Out/Core.lean", "content": "-- gone\n"})
    assert error and "outside mine/" in out
    assert "structure Specification" in (layout.tree / "Dovetail" / "Core.lean").read_text()
    assert "Escape" not in ws.listing()  # it is not one of the party's files


def test_editing_context_or_the_library_is_refused_as_read_only(layout):
    ws = workspace(layout, context={"problem.md": "Write the package.\n"})
    out, error = ws.call("Edit", {"file_path": "context/problem.md", "old_string": "Write", "new_string": "Skip"})
    assert error and "read-only" in out
    out, error = ws.call("Edit", {"file_path": "dovetail/Dovetail/Core.lean", "old_string": "holds", "new_string": "x"})
    assert error and "read-only" in out and "holds" in (layout.tree / "Dovetail" / "Core.lean").read_text()


def test_a_patch_touching_a_read_only_file_writes_nothing(layout):
    ws = workspace(layout, PATCH_FMT)
    patch = ("*** Begin Patch\n*** Add File: mine/N0123456789abR1.lean\n+def answer (n : Nat) : Nat := n\n"
             "*** Update File: dovetail/Dovetail/Core.lean\n@@\n-  holds : Prop\n+  holds : True\n*** End Patch")
    out, error = ws.call("apply_patch", {"input": patch})
    assert error and "read-only" in out
    assert not (layout.mine / "N0123456789abR1.lean").exists() and not ws.changed
    out, error = ws.call("apply_patch", {"input": patch.split("*** Update")[0] + "*** End Patch"})
    assert not error and out == "Success. Updated the following files:\nA mine/N0123456789abR1.lean"
    (layout.mine / "Other.lean").write_text("def other := 1\n")
    failing = ("*** Begin Patch\n*** Update File: mine/N0123456789abR1.lean\n@@\n-def answer (n : Nat) : Nat := n\n"
               "+def answer (n : Nat) : Nat := 0\n*** Update File: mine/Other.lean\n@@\n-not there\n+x\n*** End Patch")
    out, error = ws.call("apply_patch", {"input": failing})  # all or nothing on disk: the first file is untouched
    assert error and (layout.mine / "N0123456789abR1.lean").read_text() == "def answer (n : Nat) : Nat := n\n"
    (layout.mine / "Other.lean").unlink()
    patch = ("*** Begin Patch\n*** Update File: mine/N0123456789abR1.lean\n*** Move to: mine/Answer.lean\n@@\n"
             "-def answer (n : Nat) : Nat := n\n+def answer (n : Nat) : Nat := n + 0\n*** End Patch")
    out, error = ws.call("apply_patch", {"input": patch})
    assert not error and sorted(p.name for p in layout.mine.iterdir()) == ["Answer.lean"]
    assert ws.changed == [TARGET.rpartition(".")[0] + ".Answer"] and ws.deleted == [TARGET]


def test_the_text_editor_views_and_edits_on_disk(layout):
    (layout.mine / "N0123456789abR1.lean").write_text(PACKAGE)
    ws = workspace(layout, EDITOR_FMT)
    tool = "str_replace_based_edit_tool"
    out, error = ws.call(tool, {"command": "view", "path": "dovetail/Dovetail/Core.lean", "view_range": [3, 4]})
    assert not error and out == "     3\tstructure Specification where\n     4\t  holds : Prop"
    out, error = ws.call(tool, {"command": "view", "path": "."})
    assert not error and TARGET_PATH in out
    out, error = ws.call(tool, {"command": "view", "path": "dovetail/docs"})
    assert not error and "dovetail/docs/DSL_REFERENCE.md" in out
    out, error = ws.call(tool, {"command": "str_replace", "path": TARGET_PATH, "old_str": "n + 0", "new_str": "n"})
    assert not error and "n + 0" not in (layout.mine / "N0123456789abR1.lean").read_text()
    out, error = ws.call(tool, {"command": "create", "path": "dovetail/New.lean", "file_text": "x"})
    assert error and "read-only" in out and not (layout.tree / "New.lean").exists()


def test_reading_and_searching_the_library_with_limits(layout):
    ws = workspace(layout, context={"problem.md": "Write the package.\n"})
    out, error = ws.call("read_file", {"path": "dovetail/Dovetail/Exchange/Requests/alice/N0123456789abV1.lean",
                                       "start_line": 8, "end_line": 8})
    assert not error and out.startswith("     8\tdef specification")
    out, error = ws.call("search", {"pattern": r"structure Specification"})
    assert not error and out == "dovetail/Dovetail/Core.lean:3: structure Specification where"  # .lake is skipped
    out, _ = ws.call("search", {"pattern": "Specification", "path": "dovetail/docs"})
    assert out == "dovetail/docs/DSL_REFERENCE.md:3: A `Specification` says what a package guarantees."
    out, error = ws.call("list_files", {"path": "dovetail/Dovetail"})
    assert not error and "dovetail/Dovetail/Core.lean" in out and ".lake" not in out
    for path in ("../state/bob/workspace/AGENTS.md", "dovetail/../../../etc/passwd", "/etc/passwd", "AGENTS.md"):
        out, error = ws.call("read_file", {"path": path})
        assert error, path
    (layout.tree / "docs" / "huge.md").write_text("x" * (READ_BYTES + 1))
    out, error = ws.call("read_file", {"path": "dovetail/docs/huge.md"})
    assert error and "too large" in out
    os.symlink("/etc/hostname", layout.tree / "docs" / "outside.md")
    out, error = ws.call("read_file", {"path": "dovetail/docs/outside.md"})
    assert error and "leads outside dovetail/" in out


def test_mine_files_are_searched_once_and_context_from_disk_is_read_only(layout):
    (layout.mine / "N0123456789abR1.lean").write_text(PACKAGE)
    (layout.workspace / "context").mkdir()
    (layout.workspace / "context" / "spec.lean").write_text(SPEC)
    ws = workspace(layout)
    out, _ = ws.call("search", {"pattern": "^def answer"})
    assert out == f"{TARGET_PATH}:7: def answer (n : Nat) : Nat := n + 0"
    assert ws.context["context/spec.lean"] == SPEC
    out, error = ws.call("Write", {"file_path": "context/spec.lean", "content": ""})
    assert error and (layout.workspace / "context" / "spec.lean").read_text() == SPEC
