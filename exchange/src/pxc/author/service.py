"""The author: turns a request into a machine-checked library entry.

English request: the coding model drafts a Lean statement and answers in English; the requester replies until
they agree (only a statement that passes `check_statement` can be agreed). Lean request: the statement is checked
at once and either agreed or rejected as not compatible with the current library. Once agreed, the model writes
the proof, the library's own machine check runs here, and the module is submitted to the library, whose verdict
is final. Model and Lean work runs on one worker thread, so requests return at once and are polled.
"""
from __future__ import annotations

import json
import queue
import shutil
import threading
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import Any

import httpx2 as httpx

from pxc.coding.clients import Coder
from pxc.coding.support import CostTracker, RunAborted
from pxc.coding.tools import CONTEXT, Workspace
from pxc.coding.workbench import load_guide, run_workbench
from pxc.core.clock import Clock, SystemClock

from .brief import FILE, conversation, draft_prompt, implement_prompt, reply_prompt
from .checks import Checks, Verdict, proof_entry
from .session import AuthorError, Message, Session, SessionStore, new_session

CoderFactory = Callable[[CostTracker], Coder]


class LibraryClient:
    """The library's REST API (`/library/api`): submissions go through the library's own checker."""

    def __init__(self, base_url: str, token: str | None = None, timeout_s: float = 60):
        self.base = base_url.rstrip("/")
        self.headers = {"Authorization": f"Bearer {token}"} if token else {}
        self.timeout_s = timeout_s

    def _call(self, method: str, path: str, body: dict | None = None) -> dict[str, Any]:
        response = httpx.request(method, self.base + path, json=body, headers=self.headers, timeout=self.timeout_s)
        if response.status_code >= 400:
            raise AuthorError(f"library {method} {path}: {response.status_code} {response.text[:500]}")
        return response.json()

    def entry_exists(self, entry_id: str) -> bool:
        response = httpx.get(f"{self.base}/entries/{entry_id}", timeout=self.timeout_s)
        return response.status_code == 200

    def submit(self, entry: dict[str, Any], lean_text: str) -> dict[str, Any]:
        return self._call("POST", "/submissions", {"entry": entry, "lean_text": lean_text})

    def submission(self, submission_id: str) -> dict[str, Any]:
        return self._call("GET", f"/submissions/{submission_id}")


class Author:
    def __init__(self, state_dir: Path, lean: Any, coder: CoderFactory, *, library: LibraryClient | None = None,
                 clock: Clock | None = None, max_turns: int = 24, max_usd: float = 2.0):
        self.state_dir = Path(state_dir)
        self.store = SessionStore(self.state_dir / "author.db")
        self.checks = Checks(lean)
        self.coder, self.library = coder, library
        self.clock = clock or SystemClock()
        self.max_turns, self.max_usd = max_turns, max_usd
        self.jobs: queue.Queue[tuple[str, str, str] | None] = queue.Queue()
        self._thread: threading.Thread | None = None
        self._lock = threading.Lock()

    def _now(self):
        return self.clock.now()

    def _save(self, session: Session) -> Session:
        session.updated_at = self._now()
        return self.store.put(session)

    def get(self, session_id: str) -> Session:
        session = self.store.get(session_id)
        if session is None:
            raise KeyError(session_id)
        return session

    def _claim_entry(self, entry_id: str) -> None:
        if self.store.active_with_entry(entry_id):
            raise AuthorError(f"another open session is already authoring {entry_id!r}")
        if self.library is not None and self.library.entry_exists(entry_id):
            raise AuthorError(f"the library already has an entry {entry_id!r}")

    def start_english(self, english: str, entry_id: str, title: str, *, statement: str | None = None,
                      requester: str = "anonymous", boundary: str = "") -> Session:
        if not english.strip():
            raise AuthorError("english is required")
        with self._lock:
            self._claim_entry(entry_id)
            session = new_session("english", entry_id, title, self._now(), english=english.strip(),
                                  statement=statement, requester=requester, boundary=boundary)
            session.state = "thinking"
            session.messages.append(Message(role="requester", text=english.strip(), at=self._now()))
            self.store.put(session)
        self.jobs.put(("draft", session.session_id, english))
        return session

    def start_lean(self, lean_text: str, entry_id: str, title: str, *, statement: str | None = None,
                   english: str = "", requester: str = "anonymous", boundary: str = "") -> Session:
        if not lean_text.strip():
            raise AuthorError("lean_text is required")
        with self._lock:
            self._claim_entry(entry_id)
            session = new_session("lean", entry_id, title, self._now(), english=english.strip(), statement=statement,
                                  requester=requester, boundary=boundary, spec_text=lean_text)
            session.state = "thinking"
            self.store.put(session)
        self.jobs.put(("validate", session.session_id, ""))
        return session

    def say(self, session_id: str, text: str) -> Session:
        if not text.strip():
            raise AuthorError("the message is empty")
        with self._lock:
            session = self.get(session_id)
            if session.mode != "english" or session.state != "drafting":
                raise AuthorError(f"messages are taken while an English session is drafting (it is {session.state})")
            session.messages.append(Message(role="requester", text=text.strip(), at=self._now()))
            session.state = "thinking"
            self._save(session)
        self.jobs.put(("reply", session_id, text))
        return session

    def agree(self, session_id: str) -> Session:
        with self._lock:
            session = self.get(session_id)
            if session.state != "drafting":
                raise AuthorError(f"only a drafting session can be agreed (it is {session.state})")
            if not session.spec_ok:
                raise AuthorError("the current statement does not pass the check yet: "
                                  + (session.spec_check or "no statement written"))
            session.state = "agreed"
            session.messages.append(Message(role="system", text="The requester agreed to the statement.",
                                            at=self._now()))
            return self._save(session)

    def implement(self, session_id: str) -> Session:
        with self._lock:
            session = self.get(session_id)
            if session.state != "agreed":
                raise AuthorError(f"only an agreed session can be implemented (it is {session.state})")
            session.state = "implementing"
            self._save(session)
        self.jobs.put(("implement", session_id, ""))
        return session

    def refresh(self, session_id: str) -> Session:
        session = self.get(session_id)
        if session.state != "submitted" or self.library is None or session.submission_id is None:
            return session
        got = self.library.submission(session.submission_id)
        session.library = {k: got.get(k) for k in ("status", "commit_sha", "error", "note")}
        if got.get("status") == "committed":
            session.state = "committed"
        elif got.get("status") == "rejected":
            session.state, session.error = "rejected", f"the library rejected the submission: {got.get('error')}"
        return self._save(session) if session.state != "submitted" else session

    def start(self) -> None:
        for session in self.store.interrupted():
            if session.mode == "lean" and session.state == "thinking":
                self.jobs.put(("validate", session.session_id, ""))
                continue
            session.state = "drafting" if session.state == "thinking" else "agreed"
            session.error = "interrupted by a restart; send the last request again"
            self._save(session)
        self._thread = threading.Thread(target=self._loop, name="pxc-author", daemon=True)
        self._thread.start()

    def stop(self) -> None:
        if self._thread is not None:
            self.jobs.put(None)
            self._thread.join(timeout=30)

    def _loop(self) -> None:
        while (job := self.jobs.get()) is not None:
            try:
                self.run_job(*job)
            except Exception:
                traceback.print_exc()

    def drain(self) -> None:
        while not self.jobs.empty():
            job = self.jobs.get()
            if job is not None:
                self.run_job(*job)

    def run_job(self, kind: str, session_id: str, text: str) -> None:
        session = self.get(session_id)
        try:
            {"draft": self._draft, "reply": self._draft, "validate": self._validate,
             "implement": self._implement, "submit": self._submit}[kind](session, text)
        except (Exception, RunAborted) as error:
            session.error = f"{type(error).__name__}: {error}"
            if session.state == "implementing":
                session.state = "agreed"
            elif session.state == "thinking":
                session.state = "drafting" if session.mode == "english" else "failed"
            self._save(session)

    def _workspace(self, session: Session, coder: Coder, check: Callable[[list[str]], str]) -> Workspace:
        tree = self.checks.tree
        root = self.state_dir / "sessions" / session.session_id
        mine = tree / "Dovetail" / "Exchange" / "Candidates" / session.agent
        mine.mkdir(parents=True, exist_ok=True)
        root.mkdir(parents=True, exist_ok=True)
        for name, target in (("mine", mine), ("dovetail", tree)):
            link = root / name
            if not link.is_symlink():
                link.symlink_to(target)
        if session.spec_text and not (mine / "Main.lean").exists():
            (mine / "Main.lean").write_text(session.spec_text)
        context = {CONTEXT + "request.md": conversation(session),
                   **{CONTEXT + k: v for k, v in load_guide(root).items()}}
        return Workspace(root, coder.spec.format, check, context=context, agent_id=session.agent, area="Candidates",
                         dovetail_root=tree)

    def _work(self, session: Session, stage: str, system: str, user: str, history: list[dict], ws: Workspace,
              tracker: CostTracker, coder: Coder) -> str:
        """Run the coder, and keep its whole record (prompt, every turn's text and tool calls with their outputs,
        why it stopped, cost) in `session.runs`, so each step can be inspected afterwards."""
        record: dict[str, Any] = {}
        started = self._now()
        try:
            run_workbench(coder, ws, system, user, record, max_turns=self.max_turns, history=history)
        except RunAborted as error:
            record["stopped"] = str(error)
        session.cost = tracker.summary()
        session.runs.append(json.loads(json.dumps(
            {"stage": stage, "started_at": started, "finished_at": self._now(), **record, "cost": session.cost},
            default=str)))
        if record.get("stopped"):
            session.error = f"the model stopped: {record['stopped']}"
        return record.get("response") or ""

    def _file(self, session: Session) -> str:
        path = self.checks.tree / "Dovetail" / "Exchange" / "Candidates" / session.agent / "Main.lean"
        return path.read_text() if path.is_file() else ""

    def _draft(self, session: Session, text: str) -> None:
        tracker = CostTracker(self.max_usd)
        coder = self.coder(tracker)
        ws = self._workspace(session, coder, lambda changed: self.checks.check_statement(
            session, self._file(session)).text())
        stage = "reply" if session.history else "draft"
        if session.history:
            system, user = session.prompt["system"], session.prompt["user"]
            history = session.history
            history.append({"user": reply_prompt(text, ws)})
        else:
            system, user = draft_prompt(session, ws)
            session.prompt, history = {"system": system, "user": user}, []
        session.error = None
        answer = self._work(session, stage, system, user, history, ws, tracker, coder)
        session.history = json.loads(json.dumps(history, default=str))
        session.spec_text = self._file(session)
        if not session.spec_text and answer.strip() and not session.error:
            session.spec_check, session.spec_ok = None, False
            session.messages.append(Message(role="author", text=answer.strip(), at=self._now()))
            session.state = "drafting"
            self._save(session)
            return
        verdict = (self.checks.check_statement(session, session.spec_text) if session.spec_text
                   else Verdict(False, f"no statement was written to {FILE}"))
        session.spec_check, session.spec_ok = verdict.text(), verdict.ok
        session.runs[-1]["check"] = {"ok": verdict.ok, "text": verdict.text()}
        reply = answer.strip() or (f"(no answer: {session.error})" if session.error else "(no answer)")
        if not verdict.ok:
            reply += f"\n\n[check] {verdict.text()}"
        session.messages.append(Message(role="author", text=reply, at=self._now()))
        session.state = "drafting"
        self._save(session)

    def _validate(self, session: Session, _: str) -> None:
        verdict = self.checks.check_statement(session, session.spec_text)
        session.spec_check, session.spec_ok = verdict.text(), verdict.ok
        if verdict.ok:
            session.state = "agreed"
            session.messages.append(Message(role="system", text=f"Statement accepted: {verdict.report}",
                                            at=self._now()))
        else:
            session.state, session.error = "rejected", verdict.text()
        self._save(session)

    def _implement(self, session: Session, _: str) -> None:
        tracker = CostTracker(self.max_usd)
        coder = self.coder(tracker)
        ws = self._workspace(session, coder, lambda changed: self.checks.check_module(
            session, self._file(session)).text())
        system, user = implement_prompt(session, ws)
        session.error = None
        answer = self._work(session, "implement", system, user, [], ws, tracker, coder)
        session.module_text = self._file(session)
        verdict = self.checks.check_module(session, session.module_text)
        session.impl_check = verdict.text()
        session.runs[-1]["check"] = {"ok": verdict.ok, "text": verdict.text()}
        if answer.strip():
            session.messages.append(Message(role="author", text=answer.strip(), at=self._now()))
        if not verdict.ok:
            session.state = "agreed"
            stopped = f"{session.error}; " if session.error else ""
            session.error = f"{stopped}the proof is not finished: {verdict.text()[:2000]}"
            self._save(session)
            return
        session.state = "implemented"
        self._save(session)
        self._submit(session, "")

    def submit(self, session_id: str) -> Session:
        """Submit an implemented session again (after the library was unreachable or refused it)."""
        if self.library is None:
            raise AuthorError("this author has no library to submit to (--library-url)")
        session = self.get(session_id)
        if session.state != "implemented":
            raise AuthorError(f"only an implemented session can be submitted (it is {session.state})")
        self.jobs.put(("submit", session_id, ""))
        return session

    def _submit(self, session: Session, _: str) -> None:
        if self.library is None:
            session.error = "no library is configured: the checked module is in module_text"
            self._save(session)
            return
        entry = proof_entry(session).model_dump(mode="json", exclude={"source", "check", "review", "template"})
        try:
            got = self.library.submit(entry, session.module_text)
        except (AuthorError, httpx.HTTPError) as error:
            session.error = f"submission failed, retry with submit: {error}"
            self._save(session)
            return
        session.error = None
        session.submission_id = got["submission_id"]
        session.library = {k: got.get(k) for k in ("status", "note", "agent_id")}
        session.state = "submitted"
        self._save(session)

    def discard_workspace(self, session_id: str) -> None:
        session = self.get(session_id)
        shutil.rmtree(self.state_dir / "sessions" / session_id, ignore_errors=True)
        shutil.rmtree(self.checks.tree / "Dovetail" / "Exchange" / "Candidates" / session.agent, ignore_errors=True)
