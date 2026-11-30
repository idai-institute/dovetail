"""Check coders end to end with the author, before marking them verified in `pxc/coding/registry.py`.

For each model, one at a time: start `pxc author serve --allow-unverified` on loopback with no library (nothing is
submitted anywhere), request a small entry in English, agree to the statement the model writes, and ask for the
proof. A model passes when both stages pass the library's checks with real Lean (session state `implemented`).
Each model's result, its draft-stage tool calls and the final module are kept under `--out`; read them before
setting a model verified, and record the date, what ran and the cost.

    .venv/bin/pxc setup-dovetail                       # the checking tree, once
    export AXONHUB_API_KEY=... AXONHUB_BASE_URL=http://10.6.0.1:8090/v1
    .venv/bin/python eval/check_coders.py axonhub:gpt-6-sol axonhub:gpt-6.1-sol

The coder names are `provider:model`, as in `pxc coder models`. Run it from `exchange/`. It costs a few cents per
model (2026-11-30: $0.004 to $0.12).
"""
from __future__ import annotations

import argparse
import json
import sqlite3
import subprocess
import sys
import time
from datetime import UTC, datetime
from pathlib import Path

import httpx2 as httpx

REQUEST = {
    "entry_id": "escrow-conservation",
    "title": "Escrow release and refund conserve funds",
    "english": ("A two-party escrow holds a buyer balance, an amount held in escrow and a seller balance, all "
                "natural numbers. Releasing moves the held amount to the seller; refunding moves it back to the "
                "buyer. State that neither operation changes the total of the three amounts."),
    "requester": "coder_check",
}
WAITING = ("thinking", "implementing", "submitted")


class Author:
    """A REST client for one local author."""

    def __init__(self, port: int, stage_timeout_s: float):
        self.url = f"http://127.0.0.1:{port}/author/api"
        self.stage_timeout_s = stage_timeout_s

    def call(self, method: str, path: str, body: dict | None = None) -> dict:
        response = httpx.request(method, self.url + path, json=body, timeout=120)
        response.raise_for_status()
        return response.json()

    def wait(self, session: dict) -> dict:
        deadline = time.monotonic() + self.stage_timeout_s
        while session["state"] in WAITING:
            if time.monotonic() > deadline:
                raise TimeoutError(f"still {session['state']} after {self.stage_timeout_s:.0f}s")
            time.sleep(5)
            session = self.call("GET", f"/sessions/{session['session_id']}?full=true")
        return session


def draft_tool_calls(state: Path, session_id: str) -> list[dict]:
    """The draft stage's tool calls, from the author's store: the REST view leaves the history out."""
    db = sqlite3.connect(state / "author.db")
    try:
        row = db.execute("select data from sessions where session_id = ?", (session_id,)).fetchone()
    finally:
        db.close()
    history = (json.loads(row[0]).get("history") or []) if row else []
    return [{"name": c.get("name"), "output": str(c.get("output", ""))[:300]}
            for turn in history if isinstance(turn, dict) for c in turn.get("calls", [])]


def stage_cost(session: dict) -> dict:
    cost = session.get("cost") or {}
    return {"usd": cost.get("usd", 0.0), "calls": sum((cost.get("calls") or {}).values()),
            "input_tokens": sum(t.get("input", 0) for t in (cost.get("tokens") or {}).values())}


def check(coder: str, out: Path, port: int, stage_timeout_s: float) -> dict:
    run_dir = out / coder.replace(":", "_").replace("/", "_")
    run_dir.mkdir(parents=True, exist_ok=True)
    state = run_dir / "state"
    result: dict = {"coder": coder, "started": datetime.now(UTC).isoformat()}
    with (run_dir / "serve.log").open("w") as log:
        server = subprocess.Popen(
            [sys.executable, "-m", "pxc.cli", "author", "serve", "--state", str(state), "--host", "127.0.0.1",
             "--port", str(port), "--coder", coder, "--allow-unverified", "--max-turns", "24", "--max-usd", "2.0"],
            stdout=log, stderr=subprocess.STDOUT)
        try:
            result |= run_stages(Author(port, stage_timeout_s), server, run_dir, state)
        except (httpx.HTTPError, TimeoutError, RuntimeError, OSError) as error:
            result["verdict"] = f"error: {type(error).__name__}: {error}"
        finally:
            server.terminate()
            try:
                server.wait(timeout=20)
            except subprocess.TimeoutExpired:
                server.kill()
    result["finished"] = datetime.now(UTC).isoformat()
    (run_dir / "result.json").write_text(json.dumps(result, indent=1, default=str))
    return result


def run_stages(author: Author, server: subprocess.Popen, run_dir: Path, state: Path) -> dict:
    for _ in range(60):
        try:
            author.call("GET", "/info")
            break
        except httpx.HTTPError:
            if server.poll() is not None:
                raise RuntimeError(f"the author exited: {(run_dir / 'serve.log').read_text()[-1500:]}") from None
            time.sleep(2)
    session = author.wait(author.call("POST", "/sessions", REQUEST))
    result: dict = {"draft": {"state": session["state"], "spec_ok": session["spec_ok"],
                              "spec_check": session.get("spec_check"), "error": session.get("error"),
                              "cost": stage_cost(session),
                              "tool_calls": draft_tool_calls(state, session["session_id"])}}
    if not session["spec_ok"]:
        return result | {"verdict": "fail: the statement did not pass the library's checks"}
    session = author.wait(author.call("POST", f"/sessions/{session['session_id']}/agree"))
    if session["state"] != "agreed":
        return result | {"verdict": f"fail: agreeing left the session {session['state']}: {session.get('error')}"}
    session = author.wait(author.call("POST", f"/sessions/{session['session_id']}/implement"))
    (run_dir / "Main.lean").write_text(session.get("module_text") or "")
    result["implement"] = {"state": session["state"], "impl_check": session.get("impl_check"),
                           "error": session.get("error"), "cost": stage_cost(session)}
    passed = session["state"] == "implemented"
    return result | {"verdict": "pass" if passed else f"fail: {session['state']}: {(session.get('error') or '')[:300]}"}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("coders", nargs="+", help="provider:model, e.g. axonhub:gpt-6-sol")
    parser.add_argument("--out", type=Path, default=Path("work/coder-checks"))
    parser.add_argument("--port", type=int, default=18710)
    parser.add_argument("--stage-timeout", type=float, default=1800.0, help="seconds per stage")
    args = parser.parse_args()
    results = []
    for coder in args.coders:
        print(f"== {coder}", flush=True)
        result = check(coder, args.out, args.port, args.stage_timeout)
        results.append(result)
        cost = sum(result.get(stage, {}).get("cost", {}).get("usd", 0.0) for stage in ("draft", "implement"))
        print(f"   {result['verdict']}  (${cost:.5f})", flush=True)
    (args.out / "summary.json").write_text(json.dumps(results, indent=1, default=str))
    return 0 if all(r["verdict"] == "pass" for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
