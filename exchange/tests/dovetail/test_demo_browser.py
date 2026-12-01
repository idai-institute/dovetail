"""The read-only viewer distinguishes replay progress, receipts and unchecked proposals."""
import os

import pytest
from starlette.testclient import TestClient

from pxc.dovetail.demo_viewer import create_app
from pxc.dovetail.encoding import canonical

pytestmark = pytest.mark.e2e


def test_viewer_renders_progress_evidence_and_untrusted_text_without_script_execution(tmp_path):
    api = pytest.importorskip("playwright.sync_api")
    path = tmp_path / "viewer.json"
    state = {"demo": "<img src=x onerror=alert(1)>", "scenario": "ethereum", "profile": "ethereum-ballot-v2",
             "phase": "building", "updated_at": 0, "choices": ["a", "b", "c"], "events": [], "boundary": "explicit boundary",
             "nodes": {"alice": {"state": "building", "choice": None, "progress": {
                 "stage": "evm-replay", "completed_modules": 226, "total_modules": 226}}}}
    path.write_bytes(canonical(state))
    client = TestClient(create_app(path))
    errors = []
    with api.sync_playwright() as playwright:
        executable = os.environ.get("PLAYWRIGHT_CHROMIUM_EXECUTABLE")
        browser = playwright.chromium.launch(**({"executable_path": executable} if executable else {}))
        page = browser.new_page()
        page.on("pageerror", lambda error: errors.append(str(error)))

        def route(request):
            response = client.get(request.request.url.removeprefix("http://dovetail.test"))
            request.fulfill(status=response.status_code, headers=dict(response.headers), body=response.content)

        page.route("http://dovetail.test/**", route)
        page.goto("http://dovetail.test/")
        api.expect(page.locator("#nodes")).to_contain_text("226/226. Final checks still required.")
        api.expect(page.locator("#nodes")).not_to_contain_text("Verified release:")
        api.expect(page.locator("#scenario")).to_contain_text(state["demo"])
        api.expect(page.locator("img")).to_have_count(0)
        state["nodes"]["alice"].update(state="verified", release_digest="release-digest", verification={
            "receipt_digest": "receipt-digest", "candidate_digest": "candidate-digest",
            "axes": {"evm-refinement": {"status": "passed"}}, "ethereum": {
                "claims": 20, "covered_forks": ["amsterdam"], "report_digest": "proof-digest", "runtime_code_hash": "runtime-hash"}})
        state["research"] = {"stage": "proved", "boundary": "Research is not deployment authority", "receipt_digest": "research-receipt"}
        state["submission"] = {"submission": "proposal-digest"}
        path.write_bytes(canonical(state))
        page.reload()
        page.get_by_text("Checked artifacts").click()
        api.expect(page.locator("#nodes")).to_contain_text("Proof report: proof-digest")
        api.expect(page.locator("#nodes")).to_contain_text("Runtime code: runtime-hash")
        api.expect(page.locator("#research")).to_contain_text("unchecked and not published")
        api.expect(page.locator("#research")).to_contain_text("Research is not deployment authority")
        browser.close()
    assert errors == []
