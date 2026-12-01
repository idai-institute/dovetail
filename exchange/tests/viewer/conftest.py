"""A stub of the library's and the author's REST APIs, for the viewer's --library-url and --author-url."""
import json
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import pytest

SESSION = {
    "session_id": "au_1a", "entry_id": "escrow", "title": "Escrow conserves funds", "mode": "english",
    "state": "committed", "next": "machine-checked and committed by the library (not human reviewed)",
    "namespace": "Dovetail.Library.Escrow", "requester": "angelo", "run_count": 1,
    "created_at": "2026-12-01T10:00:00Z", "updated_at": "2026-12-01T10:05:00Z", "cost": {"usd": 0.01},
    "messages": [
        {"role": "requester", "text": "Prove that release keeps the total.", "at": "2026-12-01T10:00:00Z"},
        {"role": "author", "text": "Here is the statement; confirm the model.", "at": "2026-12-01T10:01:00Z"},
    ],
    "spec_text": "def Statement : Prop := True", "spec_check": "ok: compiles", "spec_ok": True,
    "module_text": "theorem holds : Statement := trivial", "impl_check": "ok: standard axioms only",
    "library": {"status": "committed"},
}
RUNS = {"session_id": "au_1a", "prompt": {"system": "You author entries.", "user": "Request"}, "runs": [{
    "stage": "draft", "backend": "axonhub:gpt-6-astra", "started_at": "2026-12-01T10:00:01Z",
    "prompt": {"system": "You author entries.", "user": "Request"}, "cost": {"usd": 0.01},
    "transcript": [{"turn": 1, "text": "Writing it.", "calls": [
        {"id": "c1", "name": "apply_patch", "arguments": "*** Begin Patch", "output": "Success. Updated mine/Main.lean"},
        {"id": "c2", "name": "run_check", "arguments": "{}", "output": "ok: compiles"},
    ]}],
    "response": "Here is the statement; confirm the model.", "check": {"ok": True, "text": "ok: compiles"},
}]}
ANSWERS = {
    "/library/api/info": {"library_id": "idai", "library_entries": 1, "kinds": {"proof": 1}},
    "/library/api/entries": {"entries": [{"id": "escrow", "kind": "proof", "title": "Escrow"}], "count": 1},
    "/library/api/entries/escrow": {"id": "escrow", "status_label": "Machine-checked only"},
    "/author/api/info": {"coder": "axonhub:gpt-6-astra", "lean": "Lean v4.34.1", "max_turns": 200, "max_usd": 500},
    "/author/api/sessions": {"sessions": [{k: SESSION[k] for k in
                                            ("session_id", "entry_id", "title", "mode", "state", "updated_at")}]},
    "/author/api/sessions/au_1a": SESSION,
    "/author/api/sessions/au_1a/runs": RUNS,
}


@pytest.fixture
def upstream():
    """(base URL, every path the stub was asked for): /library/api/... and /author/api/... from ANSWERS."""
    asked: list[str] = []

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_GET(self):  # noqa: N802 - http.server API
            asked.append(self.path)
            body = ANSWERS.get(self.path.split("?")[0])
            self.send_response(200 if body is not None else 404)
            self.send_header("Content-Type", "application/json")
            self.end_headers()
            self.wfile.write(json.dumps(body or {"detail": "not found"}).encode())

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    yield f"http://127.0.0.1:{server.server_address[1]}", asked
    server.shutdown()
