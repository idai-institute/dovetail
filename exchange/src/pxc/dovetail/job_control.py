"""Fence worker launches, honor approved limits and expose recoverable interruptions."""
from __future__ import annotations

import fcntl
import os
import subprocess
import sys
import time

from .errors import DovetailError, require
from .node import process_identity
from .worker import job_lock


def status(store, job):
    latest = store.db.execute("SELECT * FROM job_attempts WHERE job=? ORDER BY id DESC LIMIT 1", (job["id"],)).fetchone()
    identity = process_identity(latest["pid"]) if latest is not None else None
    active = bool(identity) and identity == store.get(latest["process_digest"])
    interrupted = latest is not None and not active and job["state"] in {"queued", "running"}
    return {"worker_active": active, "interrupted": interrupted,
            "next_actions": [{"tool": "jobs.recover", "arguments": {"job": job["id"]}}] if interrupted else []}


def launch(service, job, spec):
    from .library_build import limiter_path

    store = service.store
    repository = service.repository_for(spec)
    with job_lock(store, job["id"]) as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        with store.transaction():
            if status(store, job)["worker_active"]:
                return
            others = store.db.execute("SELECT * FROM jobs WHERE id!=? AND state IN ('queued','running')", (job["id"],)).fetchall()
            for other in others:
                if status(store, other)["worker_active"]:
                    raise DovetailError("worker_busy", "This node already has an active proof worker. Its other jobs remain queued.",
                        details={"active_job": other["id"]}, retryable=True,
                        next_actions=[{"tool": "jobs.show", "arguments": {"job": other["id"]}}])
            attempts = store.db.execute("SELECT COUNT(*) FROM job_attempts a JOIN jobs j ON a.job=j.id WHERE j.project=? AND j.subject=?",
                                        (job["project"], job["subject"])).fetchone()[0]
            require(attempts < spec.limits.max_attempts, "attempt_limit", "The candidate exhausted its approved attempt budget; review a specification revision before increasing it.",
                    attempts=attempts, maximum=spec.limits.max_attempts)
            root = store.home / "jobs"
            descriptor = os.open(root / (job["id"] + ".log"), os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW, 0o600)
            command = [sys.executable, str(limiter_path()),
                       "--memory-mib", str(spec.limits.memory_mib), "--cpu-percent", str(spec.limits.cpu_percent), "--",
                       sys.executable, "-m", "pxc.dovetail.worker", "--home", str(store.home),
                       "--repository", str(repository), "--identity", service._actor(), "--job", job["id"]]
            with os.fdopen(descriptor, "ab") as log:
                process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True)
            identity = process_identity(process.pid)
            store.db.execute("INSERT INTO job_attempts(job,pid,process_digest,created_at) VALUES(?,?,?,?)",
                              (job["id"], process.pid, store.put(identity), time.time()))
