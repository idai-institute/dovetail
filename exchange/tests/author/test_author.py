"""The author without Lean or a model: a fake Lean that mimics the library's checks, scripted coders, a fake library."""
import time
from datetime import UTC, datetime
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from pxc.author.checks import Checks
from pxc.author.rest import build_app
from pxc.author.service import Author
from pxc.author.session import AuthorError, new_session
from pxc.coding.clients import FakeCoder

from .fakes import NS, PROOF, SPEC, FakeLean, FakeLibrary, Result, make, named, write


def test_english_request_is_negotiated_then_proved_and_committed(tmp_path, tree):
    vague = SPEC.replace("def Statement", "def Unused : Prop := True\n\ndef Other")
    library = FakeLibrary()
    author = make(tmp_path, tree, [
        [write(vague), [("run_check", {})], "Here is a draft; what should the claim be?"],
        [write(SPEC), [("run_check", {})], "Releasing the escrow keeps the total."],
        [write(PROOF), [("run_check", {})], "By unfolding and omega."],
    ], library)
    s = author.start_english("Prove that releasing an escrow conserves money.", "mini-escrow", "Escrow release")
    assert s.state == "thinking"
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "drafting" and not s.spec_ok and "is not a Prop" in s.spec_check
    with pytest.raises(AuthorError, match="does not pass the check"):
        author.agree(s.session_id)
    author.say(s.session_id, "The claim is that release keeps buyer + held + seller.")
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "drafting" and s.spec_ok and s.messages[-1].text == "Releasing the escrow keeps the total."
    assert author.agree(s.session_id).state == "agreed"
    author.implement(s.session_id)
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "submitted" and s.impl_check.startswith("ok")
    entry, text = library.submitted[0]
    assert text == PROOF and entry["kind"] == "proof"
    assert [d["name"] for d in entry["lean"]] == [f"{NS}.Statement", f"{NS}.holds"]
    assert author.refresh(s.session_id).state == "committed"


def test_a_lean_statement_is_accepted_or_rejected_as_incompatible(tmp_path, tree):
    author = make(tmp_path, tree, [])
    ok = author.start_lean(SPEC, "mini-escrow", "Escrow release")
    evals = author.start_lean(named(SPEC + "\n#eval 1\n", "Two"), "mini-escrow-two", "Escrow two")
    missing = author.start_lean(named(SPEC.replace("Dovetail.Properties.Trace", "Dovetail.Nope"), "Three"),
                                "mini-escrow-three", "t")
    broken = author.start_lean(named(SPEC.replace("seller :", "seller : BAD"), "Four"), "mini-escrow-four", "t")
    proved = author.start_lean(named(PROOF, "Five"), "mini-escrow-five", "t")
    elsewhere = author.start_lean(SPEC, "mini-escrow-six", "t")
    author.drain()
    assert author.get(ok.session_id).state == "agreed"
    for sid, said in ((evals.session_id, "#eval"), (missing.session_id, "no such module"),
                      (broken.session_id, "does not compile against the current library (Lean leanprover/lean4"),
                      (proved.session_id, "must not prove anything yet"),
                      (elsewhere.session_id, "namespace Dovetail.Library.MiniEscrowSix")):
        got = author.get(sid)
        assert got.state == "rejected" and said in got.error, (said, got.error)


def test_the_proof_must_keep_the_agreed_statement(tmp_path, tree):
    cheat = PROOF.replace("total (release s) = total s", "True").replace("intro s\n  simp [total, release]; omega",
                                                                          "trivial")
    author = make(tmp_path, tree, [[write(cheat), [("run_check", {})], "Done."]], FakeLibrary())
    s = author.start_lean(SPEC, "mini-escrow", "Escrow release")
    author.drain()
    author.implement(s.session_id)
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "agreed" and "the agreed statement was changed" in s.error
    assert author.store.get(s.session_id).module_text == cheat


def test_one_open_session_per_entry_and_none_for_existing_entries(tmp_path, tree):
    author = make(tmp_path, tree, [], FakeLibrary())
    author.start_lean(SPEC, "mini-escrow", "Escrow release")
    with pytest.raises(AuthorError, match="already authoring"):
        author.start_lean(SPEC, "mini-escrow", "again")
    with pytest.raises(AuthorError, match="already has an entry"):
        author.start_english("x", "taken", "t")
    with pytest.raises(AuthorError, match="statement must be"):
        author.start_english("x", "fresh", "t", statement="holds")


def test_rest_api_round_trip(tmp_path, tree):
    author = make(tmp_path, tree, [], FakeLibrary())
    with TestClient(build_app(author, {"coder": "fake"}), base_url="http://t/author/api") as http:
        assert http.get("/info").json()["lean"].startswith("Lean leanprover/lean4:v4.99.0")
        assert http.post("/sessions", json={"entry_id": "x", "title": "t", "requester": "Bad Name"}).status_code == 422
        started = http.post("/sessions", json={"entry_id": "mini-escrow", "title": "Escrow", "lean_text": SPEC})
        assert started.status_code == 202
        sid = started.json()["session_id"]
        deadline = time.monotonic() + 10
        while (got := http.get(f"/sessions/{sid}").json())["state"] == "thinking":
            assert time.monotonic() < deadline
            time.sleep(0.05)
        assert got["state"] == "agreed" and got["namespace"] == NS
        assert http.post(f"/sessions/{sid}/messages", json={"text": "hi"}).status_code == 422
        assert http.get("/sessions/au_nope").status_code == 404
        assert http.get("/sessions").json()["sessions"][0]["session_id"] == sid


def test_checks_run_the_library_rules_before_lean(tree, tmp_path):
    lean = FakeLean(tree)
    author = make(tmp_path, tree, [])
    s = author.start_lean(SPEC.replace("import Dovetail.Properties.Trace", "import Lean"), "mini-escrow", "t")
    verdict = Checks(lean).check_statement(author.get(s.session_id), author.get(s.session_id).spec_text)
    assert not verdict.ok and "import Lean" in verdict.report and lean.runs == []


@pytest.mark.parametrize("when", ["before_rules", "after_rules", "broken_symlink"])
def test_checks_preserve_existing_library_modules(tree, when):
    session = new_session("lean", "mini-escrow", "Escrow", datetime.now(UTC))
    lean = FakeLean(tree)
    checks = Checks(lean)
    path = tree / session.library_path
    path.parent.mkdir(parents=True)
    if when == "after_rules":
        assert checks._rules(session, SPEC) is None
    if when == "broken_symlink":
        path.symlink_to("missing.lean")
    else:
        path.write_text("existing library module\n")
    if when == "after_rules":
        ok, _ = checks._run(session, SPEC, "", "test")
    else:
        ok = checks.check_statement(session, SPEC).ok
    assert not ok and lean.runs == [] and lean.removed == []
    if when == "broken_symlink":
        assert path.is_symlink() and path.readlink() == Path("missing.lean")
    else:
        assert path.read_text() == "existing library module\n"


@pytest.mark.parametrize("outcome", ["success", "failure", "exception"])
def test_checks_remove_only_their_temporary_module(tree, outcome):
    class WritingLean(FakeLean):
        def run_lean_text(self, text, *, files=None, **kwargs):
            for rel, body in files.items():
                path = self.workspace / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body)
            if outcome == "exception":
                raise RuntimeError("interrupted")
            return Result(outcome == "success", "")

        def remove_library_files(self, rels):
            for rel in rels:
                (self.workspace / rel).unlink(missing_ok=True)

    session = new_session("lean", "mini-escrow", "Escrow", datetime.now(UTC))
    checks = Checks(WritingLean(tree))
    if outcome == "exception":
        with pytest.raises(RuntimeError, match="interrupted"):
            checks.check_statement(session, SPEC)
    else:
        assert checks.check_statement(session, SPEC).ok == (outcome == "success")
    assert not (tree / session.library_path).exists()


def test_a_model_failure_is_reported_not_hidden(tmp_path, tree):
    from pxc.coding.support import BackendFailure

    class Broken(FakeCoder):
        def turn(self, *args):
            raise BackendFailure("axonhub:gpt-6-luna failed: HTTP 401: invalid key")

    author = Author(tmp_path / "state", FakeLean(tree), lambda tracker: Broken([], model="deepseek-chat"))
    s = author.start_lean(SPEC, "mini-escrow", "Escrow release")
    author.drain()
    author.implement(s.session_id)
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "agreed" and s.error.startswith("the model stopped: ") and "HTTP 401" in s.error
    english = author.start_english("Prove it.", "other-entry", "t")
    author.drain()
    got = author.get(english.session_id)
    assert got.state == "drafting" and "HTTP 401" in got.messages[-1].text


def test_a_missing_key_leaves_the_session_retryable(tmp_path, tree):
    def no_key(tracker):
        raise RuntimeError("AXONHUB_API_KEY is not set")

    author = Author(tmp_path / "state", FakeLean(tree), no_key)
    s = author.start_lean(SPEC, "mini-escrow", "Escrow release")
    author.drain()
    author.implement(s.session_id)
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "agreed" and "AXONHUB_API_KEY is not set" in s.error


def test_a_failed_submission_can_be_retried(tmp_path, tree):
    import httpx2

    class Down(FakeLibrary):
        def __init__(self):
            super().__init__()
            self.down = True

        def submit(self, entry, lean_text):
            if self.down:
                raise httpx2.ConnectError("connection refused")
            return super().submit(entry, lean_text)

    library = Down()
    author = make(tmp_path, tree, [[write(PROOF), [("run_check", {})], "Done."]], library)
    s = author.start_lean(SPEC, "mini-escrow", "Escrow release")
    author.drain()
    author.implement(s.session_id)
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "implemented" and "retry with submit" in s.error
    library.down = False
    author.submit(s.session_id)
    author.drain()
    assert author.get(s.session_id).state == "submitted" and author.refresh(s.session_id).state == "committed"
    with pytest.raises(AuthorError, match="only an implemented session"):
        author.submit(s.session_id)


def test_every_model_run_is_kept_and_inspectable(tmp_path, tree):
    author = make(tmp_path, tree, [
        [write(SPEC), [("run_check", {})], "Releasing the escrow keeps the total."],
        [write(PROOF), [("run_check", {})], "By unfolding and omega."],
    ], FakeLibrary())
    with TestClient(build_app(author, {"coder": "fake"}), base_url="http://t") as http:
        s = author.start_english("Prove that releasing an escrow conserves money.", "mini-escrow", "Escrow release")
        author.drain()
        author.agree(s.session_id)
        author.implement(s.session_id)
        author.drain()
        got = http.get(f"/author/api/sessions/{s.session_id}/runs").json()
        assert [r["stage"] for r in got["runs"]] == ["draft", "implement"]
        assert got["prompt"]["system"] and all(r["prompt"]["user"] for r in got["runs"])
        draft = got["runs"][0]
        assert [c["name"] for t in draft["transcript"] for c in t["calls"]] == ["Write", "run_check"]
        assert draft["transcript"][1]["calls"][0]["output"].startswith("ok")
        assert draft["check"]["ok"] and draft["response"] == "Releasing the escrow keeps the total."
        assert got["runs"][1]["check"]["ok"] and "cost" in got["runs"][1]
        session = http.get(f"/author/api/sessions/{s.session_id}").json()
        assert session["run_count"] == 2 and "runs" not in session and "history" not in session
        assert http.get("/author/api/sessions/au_nope/runs").status_code == 404
        page = http.get("/author/")
        assert page.status_code == 200 and 'data-api="/author/api"' in page.text
        assert http.get("/author/inspector.js").headers["content-type"].startswith("text/javascript")
        assert http.get("/author/inspector.css").headers["content-type"].startswith("text/css")
        assert http.get("/author/rest.py").status_code == 404
        assert http.get("/", follow_redirects=False).headers["location"] == "/author/"


def test_the_author_may_ask_before_writing_a_statement(tmp_path, tree):
    question = "Should a refund also be covered? I would cover both release and refund."
    author = make(tmp_path, tree, [
        [question],
        [write(SPEC), [("run_check", {})], "Covered release only, as you said."],
    ])
    s = author.start_english("Prove escrow conserves money.", "mini-escrow", "Escrow")
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "drafting" and not s.spec_ok and s.spec_check is None and not s.spec_text
    assert s.messages[-1].role == "author" and s.messages[-1].text == question
    with pytest.raises(AuthorError, match="no statement written"):
        author.agree(s.session_id)
    author.say(s.session_id, "Release only.")
    author.drain()
    s = author.get(s.session_id)
    assert s.state == "drafting" and s.spec_ok and s.messages[-1].text == "Covered release only, as you said."
    assert [r["stage"] for r in s.runs] == ["draft", "reply"] and "check" not in s.runs[0]
    assert author.agree(s.session_id).state == "agreed"


def test_the_state_machine_is_complete_enforced_and_documented():
    from typing import get_args

    from pxc.author.session import FINAL, START, TRANSITIONS, State, TransitionError, mermaid

    states = set(get_args(State))
    targets = {dst for moves in TRANSITIONS.values() for dst in moves}
    assert set(TRANSITIONS) | targets | {START} == states
    assert not set(FINAL) & set(TRANSITIONS), "a final state has no way out"
    assert states - set(FINAL) <= set(TRANSITIONS), "every other state has a way out"
    session = new_session("english", "mini-escrow", "Escrow", datetime.now(UTC))
    assert session.state == START
    with pytest.raises(TransitionError, match="thinking -> committed"):
        session.move("committed")
    session.move("drafting")
    assert session.state == "drafting"
    doc = (Path(__file__).parents[2] / "docs" / "author.md").read_text()
    assert f"```mermaid\n{mermaid()}\n```" in doc, "docs/author.md: paste the output of pxc.author.session.mermaid()"
    keyword = mermaid().split(maxsplit=1)[0]
    assert keyword == keyword.lower(), "some Markdown viewers lowercase diagrams; stateDiagram-v2 then fails to render"


def test_a_recorded_session_replays_under_a_new_entry(tmp_path, tree):
    from pxc.author.replay import Recording, ReplayCoder, ReplayError

    recorded = make(tmp_path / "recorded", tree, [
        ["Should a refund be covered too?"],
        [write(SPEC), [("run_check", {})], "Release only."],
        [write(PROOF), [("run_check", {})], "By unfolding and omega."],
    ])
    s = recorded.start_english("Prove escrow conserves money.", "mini-escrow", "Escrow")
    recorded.drain()
    recorded.say(s.session_id, "Release only.")
    recorded.drain()
    recorded.agree(s.session_id)
    recorded.implement(s.session_id)
    recorded.drain()
    original = recorded.get(s.session_id)
    recording = Recording({"session_id": s.session_id, "runs": original.runs})
    assert recording.namespace == NS

    library = FakeLibrary()
    replay = Author(tmp_path / "replay", FakeLean(tree), recording.coder, library=library)
    r = replay.start_english("Prove the escrow is fair.", "demo-escrow", "Escrow, replayed")
    replay.drain()
    assert replay.get(r.session_id).messages[-1].text == "Should a refund be covered too?"
    replay.say(r.session_id, "Whatever you think.")
    replay.drain()
    replay.agree(r.session_id)
    replay.implement(r.session_id)
    replay.drain()
    got = replay.get(r.session_id)
    new_ns = "Dovetail.Library.DemoEscrow"
    assert got.state == "submitted" and got.module_text == PROOF.replace(NS, new_ns)
    assert library.submitted[0][1] == PROOF.replace(NS, new_ns)
    assert [run["stage"] for run in got.runs] == ["draft", "reply", "implement"]
    assert all(run["backend"].startswith("replay:") and run["offline"] for run in got.runs)
    with pytest.raises(ReplayError, match="all 3 recorded runs were replayed"):
        recording.coder(None)
    with pytest.raises(ReplayError, match="no runs"):
        Recording({"runs": []})
    other = ReplayCoder({"backend": original.runs[0]["backend"],
                         "transcript": [{"text": f"{NS}.holds {NS}Two.holds {NS}'"}]}, NS, "prefix")
    assert other.turn(f"namespace {new_ns}", "", [], []).text == f"{new_ns}.holds {NS}Two.holds {NS}'"
