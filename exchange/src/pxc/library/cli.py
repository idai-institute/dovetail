"""`pxc library ...`: the Dovetail library (entries, machine checks, human review) and its servers.

    init                      create work/library-dovetail (branch library/proposals), seed, commit
    search [QUERY]            ranked search over all entries
    show ID                   one entry (a `family/name` id shows the catalog template)
    check ID... | --all       machine-check entries in real Lean (limiter, one job at a time), commit
    review ID --by NAME       record a human review (or --unreview), regenerate the doc, commit
    submit --agent A --entry FILE [--lean FILE]   queue a submission locally (--wait: check now)
    submissions [--id ID]     list submissions or show one
    add-agent AGENT           issue an agent token (for library_submit / POST /submissions)
    add-admin NAME            issue an admin token (for POST /entries/{id}/review)
    serve                     MCP at /library/mcp and REST at /library/api, with the worker
    list | properties | instantiate   the request templates and property vocabulary (as before)
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path
from typing import Any

from pxc.core.config import ServerConfig

from .catalog import CatalogError
from .properties import properties
from .render import DEFAULT_LIBRARY_ID, RenderError, instantiate

DEFAULT_CATALOG = ServerConfig().library_catalog


def _print(value: Any) -> None:
    print(json.dumps(value, indent=2, ensure_ascii=False))


def _library(args: argparse.Namespace) -> Any:
    from .gitstore import default_worktree
    from .service import Library

    root = getattr(args, "root", None)
    catalog = getattr(args, "catalog", None)
    if root is None and catalog is None:
        candidate = default_worktree()
        root = candidate if (candidate / ".git").exists() else None
    return Library(root, catalog_dir=catalog or DEFAULT_CATALOG,
                   library_id=getattr(args, "library_id", DEFAULT_LIBRARY_ID) or DEFAULT_LIBRARY_ID,
                   state_dir=getattr(args, "state", None))


def _writable(args: argparse.Namespace) -> Any:
    from .gitstore import default_worktree
    from .service import Library

    root = args.root or default_worktree()
    return Library(root, catalog_dir=args.catalog or DEFAULT_CATALOG, state_dir=args.state,
                   library_id=getattr(args, "library_id", DEFAULT_LIBRARY_ID) or DEFAULT_LIBRARY_ID)


def cmd_list(args: argparse.Namespace) -> int:
    for entry in _library(args).catalog().values():
        mark = "validated" if entry.validated else "unvalidated"
        print(f"{entry.entry_id:34} {entry.kind:9} {entry.cost:8} {mark:11} {entry.title}")
    return 0


def cmd_show(args: argparse.Namespace) -> int:
    lib = _library(args)
    catalog = lib.catalog()
    if args.entry in catalog:
        _print(catalog[args.entry].model_dump(mode="json"))
        return 0
    entry = lib.get(args.entry)
    if entry is None:
        print(f"unknown entry {args.entry!r}; try `pxc library search`", file=sys.stderr)
        return 2
    _print(entry.view())
    return 0


def cmd_properties(args: argparse.Namespace) -> int:
    for p in properties(args.family):
        print(f"{p.lean:58} {p.meaning}")
    return 0


def cmd_instantiate(args: argparse.Namespace) -> int:
    lib = _library(args)
    catalog = lib.catalog()
    entry = catalog.get(args.entry) or (getattr(lib.get(args.entry), "catalog_entry", None))
    if entry is None:
        print(f"unknown entry {args.entry!r}", file=sys.stderr)
        return 2
    try:
        params = json.loads(args.params)
        result = instantiate(entry, params, args.client, args.neg, args.version,
                             args.provider, args.round, args.library_id)
    except (json.JSONDecodeError, RenderError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    data = result.model_dump(mode="json")
    if args.out:
        out = Path(args.out)
        files = dict(result.spec_source.files) | (result.package.files if result.package else {})
        for rel, text in files.items():
            path = out / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        out.mkdir(parents=True, exist_ok=True)
        (out / "instantiation.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        if result.package:
            (out / "manifest.json").write_text(
                json.dumps(result.package.manifest, indent=2, ensure_ascii=False) + "\n")
        print(f"wrote {len(files)} Lean file(s) and instantiation.json under {out}", file=sys.stderr)
    package_files = sorted(result.package.files) if result.package else []
    _print({"spec_module": result.spec_source.module,
            "spec_source_sha256": result.spec_source_sha256,
            "package_sha256": result.package_sha256,
            "files": sorted(result.spec_source.files) + package_files})
    return 0


def cmd_init(args: argparse.Namespace) -> int:
    result = _writable(args).init(force=args.force)
    _print(result)
    return 0


def cmd_search(args: argparse.Namespace) -> int:
    reviewed = {"yes": True, "no": False}.get(args.reviewed or "")
    found = _library(args).search(" ".join(args.query), kind=args.kind, tags=args.tag or None,
                                  reviewed=reviewed, checked=args.checked, limit=args.limit)
    if args.json:
        _print(found)
        return 0
    for hit in found:
        rank = f"#{hit['rank']}" if hit.get("rank") else "  "
        print(f"{hit['id']:58} {hit['kind']:9} {rank:>3}  {hit['title']}\n"
              f"{'':58} [{hit['status_label']}]")
        if hit.get("snippet") and args.query:
            print(f"{'':58} {hit['snippet']}")
    print(f"{len(found)} entr{'y' if len(found) == 1 else 'ies'}", file=sys.stderr)
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    lib = _writable(args)
    entries = lib.entries()
    if args.all:
        ids = [i for i, e in entries.items() if not args.kind or e.kind == args.kind]
    else:
        ids = list(args.ids)
    if args.limit:
        ids = ids[:args.limit]
    if not ids:
        print("nothing to check: give entry ids or --all", file=sys.stderr)
        return 2
    started = time.monotonic()

    def progress(entry: Any) -> None:
        check = entry.check
        print(f"{entry.id:58} {check.status:15} {check.duration_s or 0:7.1f}s", flush=True)
        if check.status == "failed" and check.diagnostics:
            print("    " + check.diagnostics.splitlines()[0][:200], flush=True)

    result = lib.check(ids, progress)
    print(f"checked {len(ids)} entr{'y' if len(ids) == 1 else 'ies'} in {time.monotonic() - started:.1f}s; "
          f"commit {result['commit']}", file=sys.stderr)
    return 0 if all(r["status"] == "machine-checked" for r in result["results"].values()) else 1


def cmd_review(args: argparse.Namespace) -> int:
    result = _writable(args).review(args.entry, args.by, args.note, args.unreview, args.verdict)
    print(f"{args.entry}: {result['entry']['status_label']} (commit {result['commit']})")
    return 0


def cmd_submit(args: argparse.Namespace) -> int:
    lib = _writable(args)
    entry = json.loads(Path(args.entry).read_text())
    lean_text = Path(args.lean).read_text() if args.lean else None
    submission = lib.submit(args.agent, entry, lean_text)
    if args.wait:
        lib.drain()
        submission = lib.submission(submission.submission_id)
    _print(submission.view())
    return 0 if submission.status != "rejected" else 1


def cmd_submissions(args: argparse.Namespace) -> int:
    lib = _writable(args)
    if args.id:
        found = lib.submission(args.id)
        if found is None:
            print(f"unknown submission {args.id!r}", file=sys.stderr)
            return 2
        _print(found.view(with_text=True))
        return 0
    if args.drain:
        print(f"processed {lib.drain()} submission(s)", file=sys.stderr)
    for s in lib.subs.list(args.status, args.agent):
        print(f"{s.submission_id}  {s.status:9}  {s.agent_id:12}  {s.kind:9}  {s.entry_id}  "
              f"{(s.commit_sha or '')[:12]}")
    return 0


def cmd_add_agent(args: argparse.Namespace) -> int:
    print(_writable(args).issue_agent_token(args.agent, args.token))
    return 0


def cmd_add_admin(args: argparse.Namespace) -> int:
    print(_writable(args).issue_admin_token(args.name, args.token))
    return 0


def cmd_serve(args: argparse.Namespace) -> int:
    import uvicorn

    from .service import standalone_app

    lib = _library(args)
    if args.open_submissions:
        from pxc.core.models import AGENT_ID
        if not AGENT_ID.fullmatch(args.open_submissions):
            print(f"--open-submissions: not an agent id: {args.open_submissions!r}", file=sys.stderr)
            return 2
        lib.open_agent = args.open_submissions
    app = standalone_app(lib)
    mode = f"store {lib.root}" if lib.writable else f"catalog {lib.catalog_dir} (read only)"
    if lib.writable and lib.open_agent:
        mode += f", open submissions as {lib.open_agent!r}"
    print(f"library {lib.library_id} ({mode}) at http://{args.host}:{args.port}/library/mcp "
          f"and /library/api", file=sys.stderr)
    uvicorn.run(app, host=args.host, port=args.port, log_level="warning")
    return 0


def cmd_trust(args: argparse.Namespace) -> int:
    from .trust import TrustError, trust_entry
    trusted = args.trusted or [x for x in os.environ.get("PXC_TRUSTED_LIBRARIES", "").split(",") if x]
    if not trusted:
        print("error: name the libraries you trust: --trusted <library id> (or $PXC_TRUSTED_LIBRARIES)",
              file=sys.stderr)
        return 2
    try:
        receipt = trust_entry(args.url, args.entry, trusted, recheck=args.recheck)
    except TrustError as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    text = receipt.model_dump_json(indent=2)
    if args.out:
        Path(args.out).write_text(text + "\n")
    print(text if args.json else (f"trusted: {args.entry} from {receipt.report['library_id']} "
                                  f"({receipt.report['trusted_on']})" if receipt.ok
                                  else f"NOT trusted: {args.entry}: {receipt.error}"))
    return 0 if receipt.ok else 1


def register(subparsers: Any) -> None:
    parser = subparsers.add_parser("library", help="the Dovetail library (entries, checks, review, servers)")
    sub = parser.add_subparsers(dest="library_command", required=True)

    def command(name: str, func: Any, help_text: str) -> argparse.ArgumentParser:
        p = sub.add_parser(name, help=help_text)
        p.add_argument("--catalog", type=Path, default=None,
                       help="catalog directory (alone: read-only catalog mode)")
        p.add_argument("--root", type=Path, default=None,
                       help="library worktree (default work/library-dovetail)")
        p.add_argument("--state", type=Path, default=None, help="state directory (default state/library)")
        p.set_defaults(func=lambda args: _guard(func, args))
        return p

    command("list", cmd_list, "list request templates")
    command("show", cmd_show, "print one entry as JSON").add_argument("entry")
    command("properties", cmd_properties, "print the Dovetail property vocabulary").add_argument(
        "--family", default="")
    p = command("instantiate", cmd_instantiate, "render a template for a negotiation")
    p.add_argument("entry")
    p.add_argument("--params", default="{}", help="params as a JSON object")
    p.add_argument("--client", required=True)
    p.add_argument("--neg", required=True, help="negotiation id, ng_<12 hex>")
    p.add_argument("--version", type=int, default=1, help="spec version")
    p.add_argument("--provider")
    p.add_argument("--round", type=int)
    p.add_argument("--library-id", default=DEFAULT_LIBRARY_ID)
    p.add_argument("--out", help="write the rendered files under this directory")

    command("init", cmd_init, "create the library worktree, seed it and commit").add_argument(
        "--force", action="store_true", help="re-seed even if entries exist")
    p = command("search", cmd_search, "ranked search over all entries")
    p.add_argument("query", nargs="*")
    p.add_argument("--kind", default="", choices=["", "property", "proof", "primitive", "template"])
    p.add_argument("--tag", action="append")
    p.add_argument("--reviewed", choices=["yes", "no"])
    p.add_argument("--checked", default="", choices=["", "unchecked", "machine-checked", "failed"])
    p.add_argument("--limit", type=int, default=None)
    p.add_argument("--json", action="store_true")
    p = command("check", cmd_check, "machine-check entries in Lean and commit the records")
    p.add_argument("ids", nargs="*")
    p.add_argument("--all", action="store_true")
    p.add_argument("--kind", default="")
    p.add_argument("--limit", type=int, default=None)
    p = command("review", cmd_review, "record a human review of an entry and commit")
    p.add_argument("entry")
    p.add_argument("--by", required=True, help="the reviewing human's name")
    p.add_argument("--note", default="")
    p.add_argument("--verdict", choices=["good", "risks", "problems"], default=None,
                   help="audit verdict: good (looks good), risks (some risks), problems (clear problems)")
    p.add_argument("--unreview", action="store_true", help="withdraw the human-reviewed mark")
    p = command("submit", cmd_submit, "queue a submission locally (as an agent)")
    p.add_argument("--agent", required=True)
    p.add_argument("--entry", required=True, help="entry JSON file")
    p.add_argument("--lean", help="Lean module text file")
    p.add_argument("--wait", action="store_true", help="run the machine check now")
    p = command("submissions", cmd_submissions, "list submissions or show one")
    p.add_argument("--id")
    p.add_argument("--status", default="")
    p.add_argument("--agent", default="")
    p.add_argument("--drain", action="store_true", help="process queued submissions now")
    p = command("add-agent", cmd_add_agent, "issue an agent bearer token")
    p.add_argument("agent")
    p.add_argument("--token", help="use this token instead of a random one")
    p = command("add-admin", cmd_add_admin, "issue an admin (human reviewer) bearer token")
    p.add_argument("name")
    p.add_argument("--token")
    p = command("trust", cmd_trust, "trust a remote library's machine check of an entry (optionally recheck)")
    p.add_argument("entry")
    p.add_argument("--url", default=os.environ.get("PXC_LIBRARY_API"), required=not os.environ.get("PXC_LIBRARY_API"),
                   help="the library REST API, e.g. http://10.6.0.1:8702/library/api (default $PXC_LIBRARY_API)")
    p.add_argument("--trusted", action="append", help="a library id you trust (repeat; default "
                                                      "$PXC_TRUSTED_LIBRARIES, comma-separated)")
    p.add_argument("--recheck", action="store_true", help="also compile the source with the local Lean")
    p.add_argument("--out", help="write the library-trust receipt (JSON) here")
    p.add_argument("--json", action="store_true", help="print the receipt")
    p = command("serve", cmd_serve, "serve MCP (/library/mcp) and REST (/library/api)")
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=8702)
    p.add_argument("--library-id", default=DEFAULT_LIBRARY_ID)
    p.add_argument("--open-submissions", nargs="?", const="anonymous", default=None, metavar="AGENT",
                   help="accept submissions without a token, under agent id AGENT (default anonymous); "
                        "bind only to a private network")


def _guard(func: Any, args: argparse.Namespace) -> int:
    from .service import LibraryError
    from .store import StoreError
    from .submissions import SubmissionError
    try:
        return func(args)
    except CatalogError as error:
        print(f"catalog error: {error}", file=sys.stderr)
        return 2
    except (LibraryError, SubmissionError, StoreError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
