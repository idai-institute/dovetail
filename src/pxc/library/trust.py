"""A client of a remote library that trusts the library's own machine check, and can recheck it locally.

`trust_entry` reads the entry and its check record from the library's REST API and accepts it when the library is
in the client's trusted list, the record says machine-checked, every declaration was found and only standard axioms
were used. For an entry an agent contributed, it also fetches the committed Lean source and binds the receipt to
its digest. `recheck=True` compiles that source with the client's own Lean and the library's checker, and reports a
different Lean toolchain or Dovetail commit separately from a failed proof.
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable
from datetime import UTC, datetime
from typing import Any

import httpx2 as httpx

from pxc.core.models import CheckReceipt

from .store import ALLOWED_AXIOMS, Entry


class TrustError(RuntimeError):
    pass


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def _get(base: str, path: str, params: dict | None = None) -> Any:
    try:
        response = httpx.get(base.rstrip("/") + path, params=params, timeout=60)
    except httpx.HTTPError as error:
        raise TrustError(f"cannot reach the library at {base}: {error}") from None
    if response.status_code >= 400:
        raise TrustError(f"GET {path}: {response.status_code} {response.text[:300]}")
    return response.json()


def committed_source(base: str, entry_id: str) -> dict[str, Any] | None:
    """The committed submission that added `entry_id` (with its Lean text), if an agent contributed it."""
    listed = _get(base, "/submissions", {"status": "committed"}).get("submissions", [])
    for sub in listed:
        if sub.get("entry_id") == entry_id:
            return _get(base, f"/submissions/{sub['submission_id']}")
    return None


def judge_record(entry: dict[str, Any]) -> list[str]:
    check = entry.get("check") or {}
    problems = []
    if check.get("status") != "machine-checked":
        problems.append(f"the library's check status is {check.get('status')!r}, not machine-checked")
    for decl in check.get("declarations") or []:
        if not decl.get("found"):
            problems.append(f"{decl.get('name')}: not found by the library's check")
        elif decl.get("kind") == "declaration" and (bad := sorted(set(decl.get("axioms") or []) - set(ALLOWED_AXIOMS))):
            problems.append(f"{decl.get('name')}: uses disallowed axioms {bad}")
    return problems


def trust_entry(base: str, entry_id: str, trusted_libraries: list[str], *, recheck: bool = False,
                checker_factory: Callable[[], Any] | None = None) -> CheckReceipt:
    started = datetime.now(UTC)
    info = _get(base, "/info")
    library_id = info.get("library_id")
    entry = _get(base, f"/entries/{entry_id}")
    problems = [] if library_id in trusted_libraries else [
        f"library {library_id!r} is not trusted (trusted: {trusted_libraries})"]
    problems += judge_record(entry)
    source = committed_source(base, entry_id) if str(entry.get("source", "")).startswith("agent:") else None
    files: dict[str, str] = {}
    if source is not None:
        files = {source["lean_path"]: source["lean_text"]} if source.get("lean_path") else {}
    elif str(entry.get("source", "")).startswith("agent:"):
        problems.append("the library lists no committed submission for this agent entry")
    report: dict[str, Any] = {
        "library_id": library_id, "library_url": base, "entry_id": entry_id, "entry_source": entry.get("source"),
        "check": entry.get("check"), "human_reviewed": (entry.get("review") or {}).get("human_reviewed", False),
        "status_label": entry.get("status_label"), "files": {p: _sha(t) for p, t in files.items()},
        "submission_id": source.get("submission_id") if source else None,
        "commit_sha": source.get("commit_sha") if source else None, "trusted_on": "the library's machine check"}
    if recheck and not problems:
        report["recheck"] = _recheck(entry, files, checker_factory)
        report["trusted_on"] = "the library's machine check, rechecked locally"
        if not report["recheck"]["ok"]:
            problems.append("local recheck failed: " + (report["recheck"].get("reason") or "see recheck"))
    text = json.dumps({k: entry.get(k) for k in ("id", "kind", "title", "meaning", "lean", "boundary")},
                      sort_keys=True)
    return CheckReceipt(kind="library-trust", ok=not problems, request_satisfied=not problems,
                        package_sha256=_sha("".join(files[p] for p in sorted(files))) if files else "",
                        spec_seal_sha256=None, spec_source_sha256=_sha(text), report=report,
                        error="; ".join(problems) or None, started_at=started, finished_at=datetime.now(UTC))


def _recheck(entry: dict[str, Any], files: dict[str, str], checker_factory: Callable[[], Any] | None) -> dict:
    if checker_factory is None:
        from .checker import LeanChecker
        checker_factory = LeanChecker
    checker = checker_factory()
    clean = {k: entry[k] for k in ("id", "kind", "title", "rank", "meaning", "lean", "boundary", "tags", "source")
             if k in entry}
    record = checker.check(Entry.model_validate(clean), files)
    if files:
        checker.discard(files)
    remote = entry.get("check") or {}
    mismatch = {k: {"library": remote.get(k), "here": getattr(record, k)}
                for k in ("lean_toolchain", "dovetail_commit") if remote.get(k) != getattr(record, k)}
    return {"ok": record.status == "machine-checked", "reason": record.diagnostics,
            "environment_differs": mismatch or None, "record": record.model_dump(mode="json")}
