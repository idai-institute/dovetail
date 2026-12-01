"""The author inspector page in a real browser (headless Chromium through Playwright): every step of a session is
visible, and the page raises no JavaScript error. Runs with `-m e2e` or PXC_E2E_TESTS=1, after
`uv sync --group e2e` and `playwright install chromium`."""
import threading
import time

import pytest
import uvicorn

from pxc.author.rest import build_app

from .fakes import PROOF, SPEC, FakeLibrary, make, write

pytestmark = pytest.mark.e2e


@pytest.fixture
def served(tmp_path, tree, unused_tcp_port):
    """An author with one English session taken through drafting, agreement and proof, served on loopback."""
    author = make(tmp_path, tree, [
        [write(SPEC), [("run_check", {})], "Releasing the escrow keeps the total."],
        [write(PROOF), [("run_check", {})], "By unfolding and omega."],
    ], FakeLibrary())
    session = author.start_english("Prove that releasing an escrow conserves money.", "mini-escrow", "Escrow release")
    author.drain()
    author.agree(session.session_id)
    author.implement(session.session_id)
    author.drain()
    server = uvicorn.Server(uvicorn.Config(build_app(author, {"coder": "fake"}), host="127.0.0.1",
                                           port=unused_tcp_port, log_level="warning"))
    thread = threading.Thread(target=server.run, daemon=True)
    thread.start()
    deadline = time.monotonic() + 10
    while not server.started:
        assert time.monotonic() < deadline, "the author did not start"
        time.sleep(0.05)
    yield f"http://127.0.0.1:{unused_tcp_port}", session.session_id
    server.should_exit = True
    thread.join(10)


def test_the_inspector_shows_every_step_of_a_session(served):
    sync_api = pytest.importorskip("playwright.sync_api")
    base, session_id = served
    errors: list[str] = []
    with sync_api.sync_playwright() as playwright:
        browser = playwright.chromium.launch()
        page = browser.new_page()
        page.on("console", lambda m: errors.append(m.text) if m.type == "error" else None)
        page.on("pageerror", lambda e: errors.append(str(e)))

        page.goto(f"{base}/")
        assert page.url == f"{base}/author/"
        page.get_by_role("link", name="Escrow release").click()
        assert page.url.endswith(f"#{session_id}")
        detail = page.locator("#detail")
        sync_api.expect(detail.get_by_role("heading", name="Model runs (2)")).to_be_visible()
        sync_api.expect(detail.locator(".state")).to_have_text("committed")
        request = detail.locator(".msg.requester .text")
        sync_api.expect(request).to_have_text(["Prove that releasing an escrow conserves money."])
        sync_api.expect(detail.get_by_text("Releasing the escrow keeps the total.").first).to_be_visible()

        runs = detail.locator(":scope > details")
        sync_api.expect(runs).to_have_count(2)
        draft = runs.nth(0)
        sync_api.expect(draft.locator("summary").first).to_contain_text("#1 draft")
        sync_api.expect(draft.locator("summary").first).to_contain_text("check ok")
        draft.locator("summary").first.click()
        sync_api.expect(draft.locator(".call .name")).to_have_text(["Write", "run_check"])
        sync_api.expect(draft.locator(".call pre").nth(3)).to_contain_text("ok")
        sync_api.expect(runs.nth(1).locator("summary").first).to_contain_text("#2 implement")
        browser.close()
    assert errors == []
