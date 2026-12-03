"""The demo viewer's server (standard library only): a read-only JSON API over a directory of runs,
plus the built frontend (`viewer/dist`).

Endpoints (all JSON):
  GET /api/runs                          every world under the root: scenario, state, expected, passed
  GET /api/runs/<name>                   one world: evidence, exchanges (negotiations with specs, proposals and
                                         package files, reviews, agreement, events), parties (config and policy,
                                         receipts, seals, gate audit, turns, private inputs), executor runs
  GET /api/transcript?run=<name>&path=   a turn transcript (JSONL inside that run)
  GET /api/library?q=&kind=&reviewed=yes|no&checked=   Dovetail library: info + ranked search results
  GET /api/library/entries/<id>          one library entry (review and machine-check status included)
  GET /api/library/module?name=<M>       Lean source of a library module
  GET /api/author/info, /api/author/sessions, /api/author/sessions/<id>, /api/author/sessions/<id>/runs
                                         the author's sessions and every model run (with --author-url)
  GET /api/module?run=<name>&name=<M>    source of Lean module M (run tree, pxc lean/, work tree, Dovetail)
  GET /api/benchmarks                    every benchmark (a dir with report/episodes.json): name, episodes, generated
  GET /api/benchmarks/<name>             its report/episodes.json
  GET /api/benchmarks/<name>/episodes/<episode>   one episode: record, merged conversation, transcripts, wire
                                         summary (a pxc episode is a world: {record, run})
  GET /api/benchmarks/<name>/transcript?episode=&path=   a JSONL file inside that episode, parsed
"""
from __future__ import annotations

import json
import mimetypes
import re
import traceback
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, unquote, urlencode, urlparse

from ..core.config import PROJECT_ROOT
from . import data

DIST = PROJECT_ROOT / "viewer" / "dist"


AUTHOR_PATHS = re.compile(r"^/(info|sessions|sessions/au_[0-9a-f]+(/runs)?)$")


class Remote:
    """GETs JSON from another pxc service's REST API (the library or the author), read-only."""

    def __init__(self, base: str, timeout_s: float = 15):
        self.base, self.timeout_s = base.rstrip("/"), timeout_s

    def get(self, path: str, query: dict[str, Any] | None = None) -> Any:
        url = self.base + path + (f"?{urlencode(query)}" if query else "")
        try:
            with urllib.request.urlopen(url, timeout=self.timeout_s) as response:
                return json.load(response)
        except urllib.error.HTTPError as error:
            if error.code == 404:
                raise FileNotFoundError(path) from None
            raise RuntimeError(f"{url}: HTTP {error.code}") from None


class RemoteEntry:
    """A library entry fetched from the REST API: already its `view()`."""

    def __init__(self, data: dict[str, Any]):
        self.data = data

    def view(self) -> dict[str, Any]:
        return self.data


class RemoteLibrary:
    """The library through its REST API, with the interface the viewer uses from `Library`."""

    root = None

    def __init__(self, url: str):
        self.remote = Remote(url)

    def info(self) -> dict[str, Any]:
        return self.remote.get("/info")

    def search(self, query: str = "", *, kind: str = "", reviewed: bool | None = None, checked: str = "") -> list:
        params = {"q": query, "kind": kind, "checked": checked, "limit": 500}
        if reviewed is not None:
            params["reviewed"] = str(reviewed).lower()
        return self.remote.get("/entries", params)["entries"]

    def get(self, entry_id: str) -> RemoteEntry | None:
        try:
            return RemoteEntry(self.remote.get(f"/entries/{entry_id}"))
        except FileNotFoundError:
            return None


class Viewer:
    def __init__(self, root: Path, library_url: str | None = None, author_url: str | None = None, *, audience=False):
        self.root = root.resolve()
        self.audience = audience
        self._library: Any = RemoteLibrary(library_url) if library_url else None
        self._author = Remote(author_url) if author_url else None

    def author(self, path: str, query: str) -> Any:
        """The author's sessions and runs (`--author-url`); only the read-only paths in AUTHOR_PATHS."""
        if self._author is None:
            raise FileNotFoundError("no author: start the viewer with --author-url")
        if not AUTHOR_PATHS.fullmatch(path):
            raise FileNotFoundError(path)
        full = "true" if path.startswith("/sessions/") and not path.endswith("/runs") else None
        params = {k: v[0] for k, v in parse_qs(query).items() if k == "limit"} | ({"full": full} if full else {})
        return self._author.get(path, params or None)

    @property
    def library(self) -> Any:
        """The Dovetail-backed library, read-only: its REST API (`--library-url`), else the worktree if
        `pxc library init` ran here."""
        if self._library is None:
            from ..library.gitstore import default_worktree
            from ..library.service import Library
            root = default_worktree()
            self._library = Library(root if (root / "library" / "entries").is_dir() else None)
        return self._library

    def run_dir(self, name: str) -> Path:
        target = self.root if name == self.root.name and data.is_run(self.root) else (self.root / name).resolve()
        if target != self.root and self.root not in target.parents or not data.is_run(target):
            raise FileNotFoundError(name)
        return target

    def bench_dir(self, name: str) -> Path:
        target = (self.root / name).resolve()
        if target != self.root and self.root not in target.parents or not (target / "report" / "episodes.json").is_file():
            raise FileNotFoundError(name)
        return target

    def benchmarks(self) -> list[dict[str, Any]]:
        return [data.benchmark_summary(self.root, bench) for bench in data.find_benchmarks(self.root)]

    def benchmark(self, rest: str, query: str) -> Any:
        """Route /api/benchmarks/<name>[/episodes/<episode> | /transcript]; <name> may contain slashes."""
        if rest.endswith("/transcript"):
            q = parse_qs(query)
            return data.read_episode_file(self.bench_dir(rest[:-len("/transcript")]), q["episode"][0], q["path"][0])
        if "/episodes/" in rest:
            name, episode = rest.rsplit("/episodes/", 1)
            return data.load_episode(self.root, self.bench_dir(name), episode)
        return data.load_benchmark(self.bench_dir(rest))

    def runs(self) -> list[dict[str, Any]]:
        out = [data.run_summary(self.root, run) for run in data.find_runs(self.root)]
        return sorted(out, key=lambda r: r["modified"], reverse=True)


def library_module(viewer: Viewer, name: str) -> dict[str, Any]:
    """Lean source for a library entry: the library worktree first, then the shared trees."""
    if not name.replace(".", "").replace("_", "").isalnum():
        raise FileNotFoundError(name)
    rel = name.replace(".", "/") + ".lean"
    lib = viewer.library
    roots = ([(lib.root, "library branch library/proposals")] if lib.root else []) + \
        [(PROJECT_ROOT / "lean", "pxc library module"), (PROJECT_ROOT / "work" / "dovetail", "shared checking tree"),
         (PROJECT_ROOT.parent, "Dovetail (repository root)")]
    for root, origin in roots:
        if (root / rel).is_file():
            return {"name": name, "path": str(root / rel), "origin": origin, "text": (root / rel).read_text()}
    raise FileNotFoundError(name)


def make_handler(viewer: Viewer) -> type[BaseHTTPRequestHandler]:
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002 - base signature
            pass

        def send_json(self, value: Any, status: int = 200) -> None:
            body = json.dumps(value, default=str).encode()
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:  # noqa: N802 - http.server API
            url = urlparse(self.path)
            try:
                if url.path == "/api/runs":
                    return self.send_json(viewer.runs())
                if url.path.startswith("/api/runs/"):
                    return self.send_json(data.load_run(viewer.run_dir(unquote(url.path[len("/api/runs/"):])), audience=viewer.audience))
                if url.path in {"/api/terminal", "/api/chain"}:
                    query = parse_qs(url.query)
                    run = viewer.run_dir(query["run"][0])
                    if url.path == "/api/terminal":
                        from .terminals import transcript
                        return self.send_json(transcript(run, query["path"][0]))
                    from .ethereum import explorer
                    return self.send_json(explorer(run, query.get("transaction", [None])[0]))
                if url.path == "/api/transcript":
                    query = parse_qs(url.query)
                    run = viewer.run_dir(query["run"][0])
                    return self.send_json(data.read_transcript(run, query["path"][0]))
                if url.path == "/api/library":
                    query = {k: v[0] for k, v in parse_qs(url.query).items()}
                    reviewed = {"yes": True, "no": False}.get(query.get("reviewed", ""))
                    lib = viewer.library
                    return self.send_json({
                        "info": lib.info(),
                        "results": lib.search(query.get("q", ""), kind=query.get("kind", ""),
                                              reviewed=reviewed, checked=query.get("checked", ""))})
                if url.path == "/api/benchmarks":
                    return self.send_json(viewer.benchmarks())
                if url.path.startswith("/api/benchmarks/"):
                    return self.send_json(viewer.benchmark(unquote(url.path[len("/api/benchmarks/"):]), url.query))
                if url.path.startswith("/api/library/entries/"):
                    entry = viewer.library.get(unquote(url.path[len("/api/library/entries/"):]))
                    if entry is None:
                        raise FileNotFoundError(url.path)
                    return self.send_json(entry.view())
                if url.path.startswith("/api/author/"):
                    return self.send_json(viewer.author(url.path[len("/api/author"):], url.query))
                if url.path == "/api/library/module":
                    return self.send_json(library_module(viewer, parse_qs(url.query)["name"][0]))
                if url.path == "/api/module":
                    query = parse_qs(url.query)
                    return self.send_json(data.resolve_module(viewer.run_dir(query["run"][0]), query["name"][0]))
                if url.path.startswith("/api/"):
                    return self.send_json({"error": f"no endpoint {url.path}"}, 404)
                return self.static(url.path)
            except (FileNotFoundError, KeyError) as error:
                return self.send_json({"error": f"not found: {error}"}, 404)
            except Exception as error:
                traceback.print_exc()
                return self.send_json({"error": f"{type(error).__name__}: {error}"}, 500)

        def static(self, path: str) -> None:
            if not DIST.is_dir():
                body = (b"viewer/dist is missing: cd viewer && ASDF_NODEJS_VERSION=25.0.0 pnpm install "
                        b"&& ASDF_NODEJS_VERSION=25.0.0 pnpm build")
                self.send_response(503)
                self.send_header("Content-Type", "text/plain")
                self.end_headers()
                self.wfile.write(body)
                return
            target = (DIST / path.lstrip("/")).resolve()
            if DIST.resolve() not in target.parents or not target.is_file():
                target = DIST / "index.html"
            body = target.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", mimetypes.guess_type(target.name)[0] or "application/octet-stream")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    return Handler


def serve(root: Path, host: str = "127.0.0.1", port: int = 8780, library_url: str | None = None,
          author_url: str | None = None) -> None:
    server = ThreadingHTTPServer((host, port), make_handler(Viewer(root, library_url, author_url)))
    print(f"pxc viewer: {root} on http://{host}:{port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
