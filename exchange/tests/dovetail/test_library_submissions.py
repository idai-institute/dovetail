"""Library proposals cannot grant trust, overwrite sources or publish implicitly."""
from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from pxc.dovetail.demo import call
from pxc.dovetail.service import Service

REPO = Path(__file__).resolve().parents[3]


@pytest.fixture
def service(tmp_path):
    repository = tmp_path / "repository"
    repository.mkdir()
    for directory in ("scripts", "docs", "tests", "Dovetail", "library/entries/proofs"):
        (repository / directory).mkdir(parents=True, exist_ok=True)
    shutil.copy(REPO / "scripts/library.py", repository / "scripts/library.py")
    (repository / "docs/LIBRARY.md").write_text("fixture\n")
    (repository / "tests/LibraryReferences.lean").write_text("import Dovetail\n")
    (repository / "Dovetail.lean").write_text("import Dovetail.Existing\n")
    (repository / "Dovetail/Existing.lean").write_text("namespace Dovetail.Existing\nend Dovetail.Existing\n")
    for arguments in (("init", "-q"), ("config", "user.name", "Test"), ("config", "user.email", "test@example.invalid"),
                      ("add", "."), ("commit", "-qm", "test fixture")):
        subprocess.run(["git", *arguments], cwd=repository, check=True)
    value = Service(tmp_path / "home", "alice", repository=repository)
    call(value, "identity.create", identity="alice")
    yield value
    value.close()


def proposal():
    return {"entry": {"id": "new-protocol", "kind": "proof", "title": "New protocol",
        "meaning": "A minimal submission fixture.", "boundary": "This fixture establishes no deployed behavior.",
        "lean": [{"name": "Dovetail.NewProtocol", "module": "Dovetail/NewProtocol.lean", "kind": "module"}]},
        "files": {"Dovetail/NewProtocol.lean": "namespace Dovetail.NewProtocol\nend Dovetail.NewProtocol\n"},
        "rationale": "Exercise the complete proposal preparation path."}


def test_prepare_is_reproducible_local_and_does_not_run_contributed_code(service):
    args = proposal()
    args["files"]["tests/test_new_protocol.py"] = "raise RuntimeError('submitted code must not execute during preparation')\n"
    args["files"]["Dovetail/NewProtocol.lean"] += '#eval IO.println "NOT EXECUTED"\n'
    before = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=service.repository)
    first = call(service, "library.submit", **args)
    assert call(service, "library.submit", **args)["submission"] == first["submission"]
    prepared = call(service, "library.prepare", submission=first["submission"])
    assert prepared["state"] == "prepared" and "url" not in prepared
    assert prepared["entry"]["check"]["status"] == "unchecked"
    assert prepared["entry"]["review"] == {"human_reviewed": False, "reviewers": []}
    assert call(service, "library.prepare", submission=first["submission"])["commit"] == prepared["commit"]
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=service.repository) == before
    tree = Path(prepared["worktree"])
    assert "import Dovetail.NewProtocol" in (tree / "Dovetail.lean").read_text()
    subprocess.run(["python3", "scripts/library.py", "--check"], cwd=tree, check=True)
    assert "new-protocol" in (tree / "docs/LIBRARY.md").read_text()
    assert "tests/test_new_protocol.py" in (tree / "source-manifest.sha256").read_text()
    assert Path(prepared["patch"]).read_text().startswith("From ")
    assert call(service, "library.export", submission=first["submission"], artifact="patch", limit=12)["content"] == Path(prepared["patch"]).read_text()[:12]
    assert call(service, "library.search", source="local")["total"] == 0
    assert len(call(service, "library.submissions")["submissions"]) == 1


@pytest.mark.parametrize("path", ["../outside", ".github/workflows/steal.yml", "remote_server.keys", "Dovetail.lean",
                                  "Dovetail/Existing.lean", "scripts/library.py", "Dovetail/../Other.lean"])
def test_proposals_cannot_overwrite_or_escape_allowed_new_paths(service, path):
    args = proposal()
    args["files"][path] = "untrusted input"
    assert service.invoke("library.submit", args)["error"]["code"] == "submission_path_invalid"


@pytest.mark.parametrize("field,value", [("review", {"human_reviewed": True, "reviewers": ["alice"]}),
                                       ("check", {"status": "machine-checked"})])
def test_proposals_cannot_assign_themselves_trust(service, field, value):
    args = proposal()
    args["entry"][field] = value
    assert service.invoke("library.submit", args)["error"]["code"] == "submission_invalid"


def test_remote_sessions_and_other_identities_cannot_manage_proposals(service):
    identity = call(service, "library.submit", **proposal())["submission"]
    service.local_control = False
    for tool, args in (("library.submit", proposal()), ("library.submission", {"submission": identity})):
        assert service.invoke(tool, args)["error"]["code"] == "local_control_required"
    service.local_control = True
    service.actor = "bob"
    call(service, "identity.create", identity="bob")
    assert service.invoke("library.submission", {"submission": identity})["error"]["code"] == "forbidden"


def test_publish_checks_destination_and_uses_only_prepared_branch(service, monkeypatch):
    from pxc.dovetail import library_submission

    identity = call(service, "library.submit", **proposal())["submission"]
    assert service.invoke("library.publish", {"submission": identity, "expected_repository": "example/library", "expected_commit": "0" * 40})["error"]["code"] == "submission_not_prepared"
    prepared = call(service, "library.prepare", submission=identity)
    assert service.invoke("library.publish", {"submission": identity, "expected_repository": "example/library", "expected_commit": "0" * 40})["error"]["code"] == "submission_changed"
    subprocess.run(["git", "remote", "add", "origin", "git@github.com:example/library.git"], cwd=service.repository, check=True)
    assert service.invoke("library.publish", {"submission": identity, "expected_repository": "other/repo", "expected_commit": prepared["commit"]})["error"]["code"] == "repository_mismatch"
    actual, actions = library_submission.command, []

    def fake_command(cwd, *args):
        if args[0] == "gh" or args[:2] == ("git", "push"):
            actions.append(args)
            return "[]" if args[:3] == ("gh", "pr", "list") else "https://github.com/example/library/pull/1"
        return actual(cwd, *args)

    monkeypatch.setattr(library_submission, "command", fake_command)
    result = call(service, "library.publish", submission=identity, expected_repository="example/library", expected_commit=prepared["commit"])
    assert result["state"] == "published"
    assert ("git", "push", "origin", prepared["commit"] + ":refs/heads/" + prepared["branch"]) in actions
    assert any(args[:3] == ("gh", "pr", "create") and "--draft" in args and "--body-file" in args for args in actions)
    body = Path(prepared["patch"]).with_name("pr-body.md").read_text()
    assert "Validation has not run" in body
    assert json.loads((Path(prepared["worktree"]) / "library/entries/proofs/new-protocol.json").read_text())["review"]["human_reviewed"] is False


def test_publish_rejects_multiple_push_destinations_before_network_actions(service, monkeypatch):
    from pxc.dovetail import library_submission

    identity = call(service, "library.submit", **proposal())["submission"]
    prepared = call(service, "library.prepare", submission=identity)
    subprocess.run(["git", "remote", "add", "origin", "https://github.com/example/library.git"],
                   cwd=service.repository, check=True)
    for url in ("https://github.com/example/library.git", "https://github.com/other/repo.git"):
        subprocess.run(["git", "remote", "set-url", "--add", "--push", "origin", url],
                       cwd=service.repository, check=True)
    actual = library_submission.command

    def local_only(cwd, *args):
        assert args[0] != "gh" and args[:2] != ("git", "push")
        return actual(cwd, *args)

    monkeypatch.setattr(library_submission, "command", local_only)
    result = service.invoke("library.publish", {"submission": identity, "expected_repository": "example/library",
                                                "expected_commit": prepared["commit"]})
    assert result["error"]["code"] == "repository_mismatch"
    assert call(service, "library.submission", submission=identity)["state"] == "prepared"
