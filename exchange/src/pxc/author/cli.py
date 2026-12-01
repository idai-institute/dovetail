"""`pxc author ...`: serve the author, or talk to one as a requester."""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path
from typing import Any

DEFAULT_URL = "http://127.0.0.1:8703/author/api"
DEFAULT_CODER = "axonhub:gpt-6-luna"


def cmd_serve(args: argparse.Namespace) -> int:
    import uvicorn

    from pxc.coding.backend import NoCache
    from pxc.coding.clients import check_coder, make_coder
    from pxc.lean.toolkit import LeanToolkit

    from .rest import build_app
    from .service import Author, LibraryClient

    if args.replay:
        from .replay import Recording
        recording = Recording.load(args.replay)
        coder, coder_name = recording.coder, recording.describe()
    else:
        check_coder(args.coder, allow_unverified=args.allow_unverified)

        def coder(tracker):
            return make_coder(args.coder, tracker, allow_unverified=args.allow_unverified, cache=NoCache())
        coder_name = args.coder

    library = LibraryClient(args.library_url, os.environ.get("PXC_AUTHOR_LIBRARY_TOKEN")) if args.library_url \
        else None
    author = Author(Path(args.state), LeanToolkit(), coder, library=library, max_turns=args.max_turns,
                    max_usd=args.max_usd)
    info = {"coder": coder_name, "library": args.library_url, "max_turns": args.max_turns, "max_usd": args.max_usd}
    app = build_app(author, info)
    print(f"author ({coder_name}) at http://{args.host}:{args.port}/author/api, submitting to "
          f"{args.library_url or 'no library'}", file=sys.stderr)
    uvicorn.run(app, host=args.host, port=args.port, log_level="warning")
    return 0


def _call(args: argparse.Namespace, method: str, path: str, body: dict | None = None) -> dict[str, Any]:
    import httpx2 as httpx
    response = httpx.request(method, args.url.rstrip("/") + path, json=body, timeout=120)
    if response.status_code >= 400:
        raise SystemExit(f"{response.status_code}: {response.text}")
    return response.json()


def _print(session: dict[str, Any], quiet_since: int = 0) -> None:
    print(f"{session['session_id']}  {session['entry_id']}  [{session['state']}]  {session['next']}")
    for m in session.get("messages", [])[quiet_since:]:
        print(f"\n--- {m['role']}\n{m['text']}")
    if session.get("spec_check"):
        print(f"\n[statement] {session['spec_check'][:1500]}")
    if session.get("impl_check"):
        print(f"[proof] {session['impl_check'][:1500]}")
    if session.get("library"):
        print(f"[library] {json.dumps(session['library'])}")
    if session.get("error"):
        print(f"[error] {session['error'][:2000]}")


def _wait(args: argparse.Namespace, session: dict[str, Any]) -> dict[str, Any]:
    while session["state"] in ("thinking", "implementing", "submitted"):
        time.sleep(args.poll)
        session = _call(args, "GET", f"/sessions/{session['session_id']}")
    return session


def cmd_new(args: argparse.Namespace) -> int:
    body: dict[str, Any] = {"entry_id": args.entry, "title": args.title, "statement": args.statement,
                            "requester": args.requester, "boundary": args.boundary or ""}
    if args.lean:
        body |= {"lean_text": Path(args.lean).read_text(), "english": args.english or ""}
    elif args.english:
        body["english"] = args.english
    else:
        raise SystemExit("give --english TEXT or --lean FILE")
    session = _call(args, "POST", "/sessions", body)
    _print(_wait(args, session) if args.wait else session)
    return 0


def cmd_say(args: argparse.Namespace) -> int:
    seen = len(_call(args, "GET", f"/sessions/{args.id}")["messages"])
    session = _call(args, "POST", f"/sessions/{args.id}/messages", {"text": args.text})
    _print(_wait(args, session) if args.wait else session, seen)
    return 0


def cmd_agree(args: argparse.Namespace) -> int:
    _print(_call(args, "POST", f"/sessions/{args.id}/agree"))
    return 0


def cmd_implement(args: argparse.Namespace) -> int:
    session = _call(args, "POST", f"/sessions/{args.id}/implement")
    _print(_wait(args, session) if args.wait else session)
    return 0


def cmd_submit(args: argparse.Namespace) -> int:
    session = _call(args, "POST", f"/sessions/{args.id}/submit")
    _print(_wait(args, {**session, "state": "submitted"}) if args.wait else session)
    return 0


def cmd_show(args: argparse.Namespace) -> int:
    session = _call(args, "GET", f"/sessions/{args.id}")
    session = _wait(args, session) if args.wait else session
    if args.lean:
        print(session.get("module_text") or session.get("spec_text") or "")
        return 0
    _print(session)
    return 0


def cmd_export(args: argparse.Namespace) -> int:
    """Save a session's model runs: the recording `pxc author serve --replay FILE` plays back."""
    recording = _call(args, "GET", f"/sessions/{args.id}/runs")
    Path(args.out).write_text(json.dumps(recording, indent=1))
    print(f"{args.out}: {len(recording['runs'])} runs of {args.id}")
    return 0


def cmd_list(args: argparse.Namespace) -> int:
    for s in _call(args, "GET", "/sessions")["sessions"]:
        print(f"{s['session_id']}  {s['state']:12} {s['mode']:7} {s['entry_id']:40} {s['title']}")
    return 0


def register(subparsers: Any) -> None:
    parser = subparsers.add_parser("author", help="an AI author of library entries: serve it, or request one")
    sub = parser.add_subparsers(dest="author_command", required=True)

    p = sub.add_parser("serve", help="serve the author's REST API (/author/api)")
    p.add_argument("--state", default="state/author")
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=8703)
    p.add_argument("--coder", default=os.environ.get("PXC_AUTHOR_CODER", DEFAULT_CODER),
                   help=f"provider:model (default $PXC_AUTHOR_CODER or {DEFAULT_CODER})")
    p.add_argument("--allow-unverified", action="store_true", help="allow a coder whose edit format is unverified")
    p.add_argument("--library-url", default=os.environ.get("PXC_AUTHOR_LIBRARY_URL"),
                   help="the library REST API to submit to, e.g. http://10.6.0.1:8702/library/api")
    p.add_argument("--max-turns", type=int, default=24)
    p.add_argument("--max-usd", type=float, default=2.0, help="spending cap per model run")
    p.add_argument("--replay", metavar="FILE",
                   help="replay a recorded session (pxc author export) instead of calling a model: the recorded "
                        "turns, in order, with real tools, Lean and library")
    p.set_defaults(func=cmd_serve)

    def client(name: str, func: Any, help_text: str) -> argparse.ArgumentParser:
        c = sub.add_parser(name, help=help_text)
        c.add_argument("--url", default=os.environ.get("PXC_AUTHOR_URL", DEFAULT_URL))
        c.add_argument("--poll", type=float, default=5.0)
        c.set_defaults(func=func)
        return c

    c = client("new", cmd_new, "request an entry, in English (--english) or as a Lean statement (--lean FILE)")
    c.add_argument("--entry", required=True, help="the library entry id (a slug)")
    c.add_argument("--title", required=True)
    c.add_argument("--english")
    c.add_argument("--lean", help="a Lean module stating `def <statement> : Prop` in Dovetail.Library.<PascalId>")
    c.add_argument("--statement", default=None, help="the Prop's name (default Statement)")
    c.add_argument("--boundary", default=None)
    c.add_argument("--requester", default="anonymous")
    c.add_argument("--wait", action="store_true")
    c = client("say", cmd_say, "answer the author while drafting")
    c.add_argument("id")
    c.add_argument("text")
    c.add_argument("--wait", action="store_true")
    client("agree", cmd_agree, "agree to the current statement").add_argument("id")
    c = client("implement", cmd_implement, "prove the agreed statement and submit it to the library")
    c.add_argument("id")
    c.add_argument("--wait", action="store_true")
    c = client("submit", cmd_submit, "submit an implemented session again")
    c.add_argument("id")
    c.add_argument("--wait", action="store_true")
    c = client("show", cmd_show, "show a session")
    c.add_argument("id")
    c.add_argument("--wait", action="store_true")
    c.add_argument("--lean", action="store_true", help="print only the Lean module")
    client("list", cmd_list, "list recent sessions")
    c = client("export", cmd_export, "save a session's model runs as a recording for serve --replay")
    c.add_argument("id")
    c.add_argument("--out", required=True)
