"""The viewer's Author view in headless Chromium, against the stub library and author: every step of a session is
shown, with no JavaScript error. Needs the built frontend (`cd viewer && pnpm install && pnpm build`); runs with
`-m e2e` or PXC_E2E_TESTS=1."""
import os
import threading
from http.server import ThreadingHTTPServer
from pathlib import Path

import pytest

from pxc.viewer.server import DIST, Viewer, make_handler

pytestmark = pytest.mark.e2e

def badly_rendered_code_lines(page) -> list[str]:
    """Every rendered code line must be a line-number cell plus one code cell, one text row tall, with no line
    break inside: a renderer that puts each token in its own grid cell (as LeanBlock once did) breaks all three."""
    return page.evaluate("""() => [...document.querySelectorAll(".code .code-line")].flatMap((line, i) => {
  const lineHeight = parseFloat(getComputedStyle(line).lineHeight) || 1.5 * parseFloat(getComputedStyle(line).fontSize);
  const cells = line.children.length;
  const rows = line.getBoundingClientRect().height / lineHeight;
  const code = line.children[cells - 1];
  const broken = code && code.innerText.includes("\\n");
  return cells === 2 && rows < 1.5 && !broken ? [] : [`line ${i}: ${cells} cells, ${rows.toFixed(1)} rows${broken ? ", broken" : ""}`];
})""")


def test_the_author_view_shows_every_step_of_a_session(tmp_path: Path, upstream):
    sync_api = pytest.importorskip("playwright.sync_api")
    if not (DIST / "index.html").is_file():
        missing = "viewer/dist is missing: cd viewer && pnpm install && pnpm build"
        if os.environ.get("CI"):
            pytest.fail(missing)
        pytest.skip(missing)
    base_up, _ = upstream
    viewer = Viewer(tmp_path, library_url=f"{base_up}/library/api", author_url=f"{base_up}/author/api")
    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(viewer))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    errors: list[str] = []
    try:
        with sync_api.sync_playwright() as playwright:
            browser = playwright.chromium.launch()
            page = browser.new_page()
            page.on("console", lambda m: errors.append(m.text) if m.type == "error" else None)
            page.on("pageerror", lambda e: errors.append(str(e)))
            page.goto(f"http://127.0.0.1:{server.server_address[1]}/?view=author")
            page.get_by_role("button", name="Escrow conserves funds").click()
            detail = page.locator(".libdetail")
            expect = sync_api.expect
            expect(detail.locator(".convo-row.client .bubble")).to_contain_text("Prove that release keeps the total.")
            expect(detail.locator(".convo-row.provider .bubble")).to_contain_text("confirm the model")
            expect(detail.get_by_text("def Statement : Prop := True")).to_be_visible()
            expect(detail.get_by_text("theorem holds : Statement := trivial")).to_be_visible()
            run = detail.locator("details.run")
            expect(run).to_have_count(1)
            expect(run.locator("summary").first).to_contain_text("#1 draft")
            run.locator("summary").first.click()
            expect(run.locator(".run-call .chip")).to_have_text(["apply_patch", "run_check"])
            expect(run.locator(".run-call").first).to_contain_text("Success. Updated mine/Main.lean")
            assert "session=au_1a" in page.url
            page.get_by_role("button", name="📚 Library").click()
            expect(page.locator(".libcard")).to_have_count(1)
            browser.close()
    finally:
        server.shutdown()
    assert errors == []


def test_the_conversation_plays_back_and_the_code_that_runs_is_shown(counter_run):
    sync_api = pytest.importorskip("playwright.sync_api")
    if not (DIST / "index.html").is_file():
        missing = "viewer/dist is missing: cd viewer && pnpm install && pnpm build"
        if os.environ.get("CI"):
            pytest.fail(missing)
        pytest.skip(missing)
    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(Viewer(counter_run[0])))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    errors: list[str] = []
    try:
        with sync_api.sync_playwright() as playwright:
            browser = playwright.chromium.launch()
            page = browser.new_page()
            page.on("console", lambda m: errors.append(m.text) if m.type == "error" else None)
            page.on("pageerror", lambda e: errors.append(str(e)))
            page.goto(f"http://127.0.0.1:{server.server_address[1]}/?run=demo/counter&tab=conversation")
            for icon, kind in (("favicon.ico", "image/"), ("favicon.svg", "image/svg+xml")):
                got = page.request.get(f"http://127.0.0.1:{server.server_address[1]}/{icon}")
                assert got.ok and got.headers["content-type"].startswith(kind), icon
            rows = page.locator(".convo .convo-row:not(:has(.typing))")
            expect = sync_api.expect
            expect(rows.first).to_be_visible()
            total = rows.count()
            assert total > 3
            page.get_by_role("button", name="▶ play conversation").click()
            expect(page.locator(".bubble.typing")).to_be_visible()
            expect(rows).to_have_count(1)
            expect(page.locator(".bubble.typing")).to_have_count(0)
            page.get_by_role("button", name="next message ▸").click()
            expect(rows).to_have_count(2)
            expect(page.get_by_text(f"2 / {total} messages")).to_be_visible()
            page.get_by_role("button", name="show all").click()
            expect(rows).to_have_count(total)
            page.goto(f"http://127.0.0.1:{server.server_address[1]}/?run=demo/counter&tab=code")
            executed = page.locator(".executed")
            expect(executed).to_contain_text("Code referenced by the package")
            expect(executed.locator(".code").first).to_contain_text("def code")
            expect(page.locator(".codetab .code .code-line").nth(5)).to_be_visible()
            assert page.locator(".codetab .code .code-line").count() > 10
            assert badly_rendered_code_lines(page) == []
            browser.close()
    finally:
        server.shutdown()
    assert errors == []


def test_the_code_that_runs_follows_an_applied_reference_into_dovetail(combinatorial_run):
    """`def code : Code 3 3 10 := Dovetail.Exchange.Combinatorial.reference 3 3 10`: the chain must follow the
    applied name into a namespace that spans several files, and show the Dovetail functions it calls."""
    sync_api = pytest.importorskip("playwright.sync_api")
    if not (DIST / "index.html").is_file():
        missing = "viewer/dist is missing: cd viewer && pnpm install && pnpm build"
        if os.environ.get("CI"):
            pytest.fail(missing)
        pytest.skip(missing)
    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(Viewer(combinatorial_run[0])))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    errors: list[str] = []
    try:
        with sync_api.sync_playwright() as playwright:
            browser = playwright.chromium.launch()
            page = browser.new_page()
            page.on("console", lambda m: errors.append(m.text) if m.type == "error" else None)
            page.on("pageerror", lambda e: errors.append(str(e)))
            page.goto(f"http://127.0.0.1:{server.server_address[1]}/?run=demo/combinatorial&tab=code")
            executed = page.locator(".executed")
            expect = sync_api.expect
            expect(executed).to_contain_text("def reference (n m bound : ℕ)")
            for called in ("def settle", "def fullMenu"):
                expect(executed).to_contain_text(called)
            assert badly_rendered_code_lines(page) == []
            browser.close()
    finally:
        server.shutdown()
    assert errors == []
