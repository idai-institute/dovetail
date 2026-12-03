"""The library service over a throwaway git repo: seed commit, submissions (fake checker), review,
REST, MCP and the gateway passthrough. No Lean, no real submodule."""
import argparse
import asyncio
import functools
import hashlib
import json
import subprocess
import time
from pathlib import Path

import httpx2 as httpx
import pytest
import uvicorn
from fastapi.testclient import TestClient
from library_fixtures import CATALOG_DIR, DOVETAIL, FakeChecker

from pxc.core.auth import current_agent
from pxc.core.mcp_client import McpClient, ToolCallError
from pxc.library.catalog import load_catalog
from pxc.library.cli import register
from pxc.library.render import instantiate
from pxc.library.server import build_server, trusted_package_sha256, verify_library_trust
from pxc.library.service import SEED_MESSAGE, Library, standalone_app
from pxc.library.seed import seed_entries
from pxc.library.submissions import SubmissionError, validate_submission

NEG = "ng_0123456789ab"
LEAN = """import Dovetail.Properties.Trace

namespace Dovetail.Library.TinyNonneg

/-- A tiny property: a natural-number trace value is never negative. -/
def TinyNonneg (f : Nat → Nat) : Prop := ∀ t, 0 ≤ f t

theorem tiny_nonneg (f : Nat → Nat) : TinyNonneg f := fun t => Nat.zero_le (f t)

end Dovetail.Library.TinyNonneg
"""


def tiny_entry(**overrides):
    entry = {
        "id": "tiny-nonneg", "kind": "property", "title": "Tiny non-negativity",
        "meaning": "Every value is non-negative: \\[\\forall t,\\ 0 \\le f(t).\\]",
        "lean": [{"name": "Dovetail.Library.TinyNonneg.TinyNonneg", "module": "Dovetail/Library/TinyNonneg.lean"},
                 {"name": "Dovetail.Library.TinyNonneg.tiny_nonneg", "module": "Dovetail/Library/TinyNonneg.lean"}],
        "tags": ["safety"], "related": ["safety-and-invariant-preservation"]}
    return entry | overrides


def existing_entry(**overrides):
    entry = {"id": "trace-safety-alias", "kind": "property", "title": "Trace safety (alias)",
             "meaning": "Documents the existing trace-level safety definition.",
             "lean": [{"name": "Dovetail.Properties.Safety", "module": "Dovetail/Properties/Trace.lean"}]}
    return entry | overrides


def git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(cwd), *args], check=True, capture_output=True, text=True).stdout.strip()


def cli(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(prog="pxc")
    register(parser.add_subparsers(dest="command", required=True))
    args = parser.parse_args(argv)
    return int(args.func(args) or 0)


def test_init_creates_worktree_branch_and_seed_commit(library: Library, fake_dovetail: Path):
    root = library.root
    assert git(root, "rev-parse", "--abbrev-ref", "HEAD") == "library/proposals"
    assert git(root, "log", "--format=%s", "-1") == SEED_MESSAGE
    assert git(fake_dovetail, "rev-parse", "--abbrev-ref", "HEAD") == "main"
    assert git(fake_dovetail, "status", "--porcelain") == ""
    assert "Co-Authored-By" not in git(root, "log", "-1", "--format=%B")
    entries = library.entries()
    assert sum(e.kind == "property" for e in entries.values()) == 20
    assert (root / "library/entries/proofs/reliable-broadcast-cross-time-agreement.json").is_file()
    assert (root / "library/entries/templates/data-access-projection.json").is_file()
    again = library.init()
    assert again["created"] is False and git(root, "rev-list", "--count", "HEAD") == "2"


async def test_templates_from_store_keep_digests(library: Library):
    catalog = load_catalog(CATALOG_DIR)
    assert library.catalog() == catalog
    entry = library.catalog()["survey/randomized-response"]
    local = instantiate(catalog["survey/randomized-response"], {}, "alice", NEG, 1, "bob", 1)
    async with McpClient(build_server(library=library)) as client:
        got = await client.call("library_instantiate", entry_id="survey/randomized-response", params={},
                                client="alice", neg_id=NEG, spec_version=1, provider="bob", round=1)
        by_slug = await client.call("library_instantiate", entry_id="survey-randomized-response", params={},
                                    client="alice", neg_id=NEG, spec_version=1, provider="bob", round=1)
        info = await client.call("library_info")
    assert got == by_slug == local.model_dump(mode="json")
    assert got["package_sha256"] == trusted_package_sha256(entry, {}, "alice", NEG, 1, "bob", 1)
    spec = local.spec_source
    assert verify_library_trust(entry, spec, got["package_sha256"], client="alice", neg_id=NEG, spec_version=1,
                                provider="bob", round=1)
    assert info["entries"] == len(catalog) and info["kinds"] == {"property": 20, "proof": 10, "primitive": 10,
                                                                 "template": len(catalog)}


@pytest.fixture(scope="module")
def seeded() -> dict:
    return {e.id: e for e in seed_entries(DOVETAIL, CATALOG_DIR)}


@pytest.mark.parametrize("entry,lean,match", [
    (tiny_entry(kind="template"), LEAN, "kind must be one of"),
    (tiny_entry(id="agreement"), LEAN, "already exists"),
    (tiny_entry(review={"human_reviewed": True}), LEAN, "cannot mark entries human reviewed"),
    (tiny_entry(kind="proof"), LEAN, "boundary"),
    (tiny_entry(lean=[]), LEAN, "at least one Lean name"),
    (tiny_entry(related=["no-such-entry"]), LEAN, "related ids do not exist"),
    (tiny_entry(), None, "no lean_text was given"),
    (tiny_entry(), LEAN.replace("theorem tiny_nonneg", "theorem other"), "is not declared in the submitted module"),
    (tiny_entry(), LEAN.replace("Nat.zero_le (f t)", "sorry"), "sorry"),
    (tiny_entry(), LEAN + "\n#eval IO.println 1\n", "#eval"),
    (tiny_entry(), LEAN + "\naxiom cheat : False\n", "axiom"),
    (tiny_entry(), LEAN.replace("namespace Dovetail", "set_option x true\nnamespace Dovetail", 1),
     "set_option"),
    (tiny_entry(), "import Lean\n" + LEAN, "import Lean"),
    (tiny_entry(), LEAN.replace("import Dovetail.Properties.Trace", "import Dovetail.Nope"), "no such module"),
    (tiny_entry(), LEAN.replace("namespace Dovetail.Library.TinyNonneg", "namespace Other"), "namespace"),
    (tiny_entry(lean=[{"name": "Dovetail.Other.x", "module": "Dovetail/Library/TinyNonneg.lean"}]), LEAN,
     "namespace Dovetail.Library.TinyNonneg"),
    (existing_entry(lean=[{"name": "Dovetail.X.y", "module": "Dovetail/Nope.lean"}]), None, "does not exist"),
    (existing_entry(), LEAN, "namespace Dovetail.Library.TraceSafetyAlias"),
    ("not an object", None, "JSON object"),
])
def test_submission_validation(seeded: dict, entry, lean, match):
    """`Library.submit` runs exactly this before queueing; no git repo is needed to refuse."""
    with pytest.raises(SubmissionError, match=match):
        validate_submission(entry, lean, "alice", seeded, set(), DOVETAIL)


def test_submission_worker_flow_commits_and_rejects(library: Library):
    checker: FakeChecker = library.checker()  # type: ignore[assignment]
    root = library.root
    seed_head = git(root, "rev-parse", "HEAD")

    sub = library.submit("alice", tiny_entry(source="dovetail", check={"status": "machine-checked"}), LEAN)
    assert sub.status == "queued" and sub.entry["source"] == "agent:alice"
    with pytest.raises(SubmissionError, match="already queued"):
        library.submit("bob", tiny_entry(), LEAN)
    other = library.submit("bob", existing_entry())
    bad = library.submit("carol", existing_entry(id="bad-alias"))
    assert library.drain() == 3

    done = library.submission(sub.submission_id)
    assert done.status == "committed" and done.commit_sha and done.check.status == "machine-checked"
    assert checker.calls[0] == ("tiny-nonneg", {"Dovetail/Library/TinyNonneg.lean": LEAN})
    assert library.submission(other.submission_id).status == "committed"
    rejected = library.submission(bad.submission_id)
    assert rejected.status == "rejected" and "unknown constant" in rejected.error and rejected.commit_sha is None
    assert checker.discarded == []

    log = git(root, "log", "--format=%s", f"{seed_head}..HEAD").splitlines()
    assert log == ["Add property trace-safety-alias from agent bob (documenting existing Lean)",
                   "Add property tiny-nonneg from agent alice (with Lean module Dovetail/Library/TinyNonneg.lean)"]
    assert (root / "Dovetail/Library/TinyNonneg.lean").read_text() == LEAN
    stored = json.loads((root / "library/entries/properties/tiny-nonneg.json").read_text())
    assert stored["source"] == "agent:alice" and stored["review"]["human_reviewed"] is False
    assert stored["check"]["status"] == "machine-checked"
    doc = (root / "docs/LIBRARY.md").read_text()
    assert "### Tiny non-negativity" in doc and "Machine-checked only — not human reviewed" in doc
    assert git(root, "status", "--porcelain") == ""
    assert library.get("bad-alias") is None

    lean_bad = library.submit("alice", tiny_entry(id="tiny-two", lean=[
        {"name": "Dovetail.Library.TinyTwo.T", "module": "Dovetail/Library/TinyTwo.lean"}]),
        "namespace Dovetail.Library.TinyTwo\ndef T : Prop := True -- BAD\nend Dovetail.Library.TinyTwo\n")
    library.drain()
    assert library.submission(lean_bad.submission_id).status == "rejected"
    assert checker.discarded == [{"Dovetail/Library/TinyTwo.lean": "namespace Dovetail.Library.TinyTwo\n"
                                  "def T : Prop := True -- BAD\nend Dovetail.Library.TinyTwo\n"}]
    assert not (root / "Dovetail/Library/TinyTwo.lean").exists()


def test_submissions_survive_restart_and_worker_thread(library: Library, tmp_path: Path):
    sub = library.submit("alice", existing_entry())
    library.subs.db.execute("UPDATE submissions SET status = 'checking'")
    reopened = Library(library.root, repo=library.repo, catalog_dir=CATALOG_DIR, state_dir=tmp_path / "state",
                       checker=FakeChecker, dovetail_root=library.dovetail_root)
    assert reopened.submission(sub.submission_id).status == "queued"
    reopened.worker.idle_s = 0.05
    reopened.worker.start()
    try:
        deadline = time.monotonic() + 10
        while reopened.submission(sub.submission_id).status != "committed":
            assert time.monotonic() < deadline, reopened.worker.last_error
            time.sleep(0.05)
    finally:
        reopened.worker.stop()
    assert reopened.get("trace-safety-alias").source == "agent:alice"


def test_catalog_only_mode_is_read_only(tmp_path: Path):
    lib = Library(None, catalog_dir=CATALOG_DIR, state_dir=tmp_path / "state")
    assert not lib.writable and set(lib.catalog()) == set(load_catalog(CATALOG_DIR))
    assert all(e.kind == "template" for e in lib.entries().values())
    from pxc.library.service import LibraryError
    with pytest.raises(LibraryError, match="pxc library init"):
        lib.submit("alice", existing_entry())
    with pytest.raises(LibraryError):
        lib.review("auction-sealed", "Ada")


def test_review_cli_marks_and_unmarks(library: Library, capsys):
    base = ["--root", str(library.root), "--state", str(library.state_dir)]
    assert cli(["library", "review", "agreement", "--by", "Ada", "--note", "cross-time, as stated", *base]) == 0
    assert "Human reviewed (by Ada)" in capsys.readouterr().out
    entry = library.get("agreement")
    assert entry.review.human_reviewed and entry.review.reviewers[0].note == "cross-time, as stated"
    assert git(library.root, "log", "--format=%s", "-1") == "Mark agreement human reviewed by Ada"
    assert "Reviewed by Ada on 2026-" in (library.root / "docs/LIBRARY.md").read_text()
    assert cli(["library", "review", "agreement", "--by", "Ada", "--unreview", *base]) == 0
    assert not library.get("agreement").review.human_reviewed
    assert len(library.get("agreement").review.reviewers) == 1
    assert cli(["library", "review", "no-such", "--by", "Ada", *base]) == 2
    capsys.readouterr()
    assert cli(["library", "add-agent", "alice", *base]) == 0
    token = capsys.readouterr().out.strip()
    assert library.tokens.lookup(token) == "alice"

    assert cli(["library", "review", "broadcast-reliable", "--by", "Ada", "--verdict", "good", *base]) == 0
    assert library.get("broadcast-reliable").review.verdict == "good"
    assert cli(["library", "review", "broadcast-reliable", "--by", "Bo", "--verdict", "problems", *base]) == 0
    entry = library.get("broadcast-reliable")
    assert entry.review.verdict == "problems" and entry.view()["review"]["verdict"] == "problems"
    assert "Human reviewed (by Ada, Bo): clear problems" in entry.status_label
    assert "(clear problems)" in (library.root / "docs/LIBRARY.md").read_text()
    from pxc.library.service import LibraryError
    with pytest.raises(LibraryError, match="verdict"):
        library.review("broadcast-reliable", "Ada", verdict="fine")


async def test_mcp_has_no_review_tool_and_submit_needs_auth(library: Library):
    server = build_server(library=library)
    async with McpClient(server) as client:
        names = set(await client.tool_names())
        assert not any("review" in n for n in names)
        with pytest.raises(ToolCallError, match="unauthenticated"):
            await client.call("library_submit", entry=existing_entry())
    reset = current_agent.set("alice")
    try:
        async with McpClient(server) as client:
            sub = await client.call("library_submit", entry=existing_entry())
            assert sub["status"] == "queued" and sub["entry"]["source"] == "agent:alice"
            library.drain()
            got = await client.call("library_submission", submission_id=sub["submission_id"])
            assert got["status"] == "committed" and "not human reviewed" in got["note"]
            with pytest.raises(ToolCallError, match="unknown submission"):
                await client.call("library_submission", submission_id="sub_nope")
    finally:
        current_agent.reset(reset)


def test_rest_endpoints(library: Library):
    agent_token = library.issue_agent_token("alice")
    admin_token = library.issue_admin_token("Ada Lovelace")
    with TestClient(library.rest()) as http:
        hits = http.get("/entries", params={"q": "agreement", "kind": "proof"}).json()
        assert hits["entries"][0]["id"] == "reliable-broadcast-cross-time-agreement"
        entry = http.get("/entries/agreement").json()
        assert entry["status_label"] == "Not machine-checked — not human reviewed"
        assert http.get("/entries/nope").status_code == 404

        body = {"params": {}, "client": "alice", "neg_id": NEG, "provider": "bob", "round": 1}
        got = http.post("/templates/survey-randomized-response/instantiate", json=body).json()
        catalog = load_catalog(CATALOG_DIR)
        assert got["package_sha256"] == trusted_package_sha256(catalog["survey/randomized-response"], {},
                                                               "alice", NEG, 1, "bob", 1)
        assert http.post("/templates/agreement/instantiate", json=body).status_code == 404
        assert http.post("/templates/survey-randomized-response/instantiate",
                         json=body | {"neg_id": "bad"}).status_code == 422

        assert http.post("/submissions", json={"entry": existing_entry()}).status_code == 401
        assert http.post("/submissions", json={"entry": existing_entry()},
                         headers={"Authorization": "Bearer nope"}).status_code == 401
        bad = http.post("/submissions", json={"entry": existing_entry(kind="template")},
                        headers={"Authorization": f"Bearer {agent_token}"})
        assert bad.status_code == 422 and "kind" in bad.json()["detail"]
        sub = http.post("/submissions", json={"entry": tiny_entry(), "lean_text": LEAN},
                        headers={"Authorization": f"Bearer {agent_token}"})
        assert sub.status_code == 202 and sub.json()["status"] == "queued"
        library.drain()
        got = http.get(f"/submissions/{sub.json()['submission_id']}").json()
        assert got["status"] == "committed" and got["lean_text"] == LEAN
        assert http.get("/submissions").json()["submissions"][0]["entry_id"] == "tiny-nonneg"
        assert http.get("/submissions/sub_nope").status_code == 404

        for token in (None, agent_token, "nope"):
            headers = {"Authorization": f"Bearer {token}"} if token else {}
            assert http.post("/entries/tiny-nonneg/review", json={}, headers=headers).status_code == 403
        admin = {"Authorization": f"Bearer {admin_token}"}
        reviewed = http.post("/entries/tiny-nonneg/review", json={"note": "fine"}, headers=admin).json()
        assert reviewed["entry"]["review"]["human_reviewed"] is True
        assert reviewed["entry"]["status_label"] == "Human reviewed (by Ada Lovelace); machine-checked"
        assert http.post("/entries/nope/review", json={}, headers=admin).status_code == 404
        doc = http.get("/doc")
        assert doc.headers["content-type"].startswith("text/markdown")
        assert "Human reviewed (by Ada Lovelace)" in doc.text and "### Tiny non-negativity" in doc.text
        assert http.get("/info").json()["human_reviewed"] == 1


async def test_hosted_bearer_auth_and_gateway_passthrough(library: Library, tmp_path: Path, unused_tcp_port,
                                                          monkeypatch):
    from pxc.core.clock import FakeClock
    from pxc.core.config import AgentConfig, library_token_env
    from pxc.core.fakes import FakeLeanToolkit
    from pxc.core.models import Policy
    from pxc.gateway.server import Gateway

    token = library.issue_agent_token("alice")
    server = uvicorn.Server(uvicorn.Config(standalone_app(library), host="127.0.0.1", port=unused_tcp_port,
                                           log_level="warning"))
    task = asyncio.create_task(server.serve())
    url = f"http://127.0.0.1:{unused_tcp_port}/library/mcp"
    try:
        while not server.started:
            await asyncio.sleep(0.05)
        async with McpClient(url) as anonymous:
            with pytest.raises(ToolCallError, match="unauthenticated"):
                await anonymous.call("library_submit", entry=existing_entry())
            assert (await anonymous.call("library_info"))["library_id"] == "pxc-library"
        async with httpx.AsyncClient() as http:
            rest = await http.get(f"http://127.0.0.1:{unused_tcp_port}/library/api/entries/agreement")
        assert rest.json()["id"] == "agreement"

        clock = FakeClock()
        config = AgentConfig(agent_id="alice", role="client", state_dir=tmp_path / "alice",
                             policy=Policy(agent_id="alice"), exchanges=[], library_url=url, backends={})
        gw = Gateway(config, FakeLeanToolkit(tmp_path / "dt", clock), clock=clock)
        monkeypatch.delenv(library_token_env("alice"), raising=False)
        from mcp.server.mcpserver.exceptions import ToolError
        with pytest.raises(ToolError, match="PXC_LIBRARY_TOKEN_ALICE"):
            await gw.library_submit(existing_entry(), None)
        library.open_agent = "anonymous"
        anon = await gw.library_submit(existing_entry(), None)
        assert anon["agent_id"] == "anonymous"
        library.open_agent = None
        monkeypatch.setenv(library_token_env("alice"), token)
        sub = await gw.library_submit(tiny_entry(), LEAN)
        assert sub["status"] == "queued" and sub["agent_id"] == "alice"
        deadline = time.monotonic() + 10
        while (await gw.library_submission(sub["submission_id"]))["status"] != "committed":
            assert time.monotonic() < deadline
            await asyncio.sleep(0.05)
        hits = await gw.library_search("tiny", "", "property")
        assert hits["entries"][0]["id"] == "tiny-nonneg"
        async with McpClient(gw.mcp) as client:
            assert {"library_submit", "library_submission"} <= set(await client.tool_names())
    finally:
        server.should_exit = True
        await task


async def test_open_submissions_accept_without_token_but_review_stays_gated(library: Library):
    library.open_agent = "anonymous"
    agent_token = library.issue_agent_token("alice")
    with TestClient(library.rest()) as http:
        assert http.get("/info").json()["open_submissions"] is True
        anon = http.post("/submissions", json={"entry": tiny_entry(), "lean_text": LEAN})
        assert anon.status_code == 202 and anon.json()["entry"]["source"] == "agent:anonymous"
        named = http.post("/submissions", json={"entry": existing_entry()},
                          headers={"Authorization": f"Bearer {agent_token}"})
        assert named.status_code == 202 and named.json()["entry"]["source"] == "agent:alice"
        library.drain()
        assert http.post("/entries/tiny-nonneg/review", json={}).status_code == 403
    async with McpClient(build_server(library=library)) as client:
        sub = await client.call("library_submit", entry=existing_entry(id="trace-safety-again"))
        assert sub["entry"]["source"] == "agent:anonymous"


async def test_trust_client_accepts_a_machine_checked_entry_and_can_recheck(library: Library, unused_tcp_port, tmp_path):
    from pxc.library.trust import TrustError, trust_entry

    library.open_agent = "anonymous"
    server = uvicorn.Server(uvicorn.Config(standalone_app(library), host="127.0.0.1", port=unused_tcp_port,
                                           log_level="warning"))
    task = asyncio.create_task(server.serve())
    base = f"http://127.0.0.1:{unused_tcp_port}/library/api"
    try:
        while not server.started:
            await asyncio.sleep(0.05)
        library.submit("anonymous", tiny_entry(), LEAN)
        library.drain()
        trust = functools.partial(asyncio.to_thread, trust_entry, base)
        receipt = await trust("tiny-nonneg", ["pxc-library"])
        assert receipt.ok and receipt.kind == "library-trust" and receipt.report["library_id"] == "pxc-library"
        assert receipt.report["files"] == {"Dovetail/Library/TinyNonneg.lean": hashlib.sha256(LEAN.encode()).hexdigest()}
        assert not (await trust("tiny-nonneg", ["idai"])).ok
        unchecked = await trust("agreement", ["pxc-library"])
        assert not unchecked.ok and "unchecked" in unchecked.error
        checker = FakeChecker()
        checker.workspace = tmp_path
        rechecked = await trust("tiny-nonneg", ["pxc-library"], recheck=True, checker_factory=lambda: checker)
        assert rechecked.ok and rechecked.report["recheck"]["ok"]
        assert checker.calls == [("tiny-nonneg", {"Dovetail/Library/TinyNonneg.lean": LEAN})]
        with pytest.raises(TrustError, match="404"):
            await trust("no-such-entry", ["pxc-library"])
    finally:
        server.should_exit = True
        await task
