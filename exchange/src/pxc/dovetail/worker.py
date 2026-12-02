"""One durable job per process; the parent invokes this worker inside the resource limiter."""
from __future__ import annotations

import argparse
import fcntl
import os
import signal
import sys
import time
from pathlib import Path

from .encoding import digest
from .errors import DovetailError, require
from .identity import KeyStore
from .models import Candidate, ProjectSpec
from .research import explore
from .sandbox import proof_lock_path
from .store import Store
from .verification import Verifier


def job_lock(store: Store, job: str):
    root = store.home / "jobs"
    require(not root.is_symlink(), "unsafe_home", "Job directory cannot be a symbolic link.")
    root.mkdir(mode=0o700, exist_ok=True)
    descriptor = os.open(root / (job + ".lock"), os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    return os.fdopen(descriptor, "a+")


def execute(home: Path, repository: Path, actor: str, identity: str) -> None:
    store = Store(home)
    try:
        with job_lock(store, identity) as owned:
            fcntl.flock(owned, fcntl.LOCK_EX)
            job = store.job(identity)
            if job["state"] != "queued":
                return
            with open(proof_lock_path(), "a+") as global_lock:
                while True:
                    try:
                        fcntl.flock(global_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except BlockingIOError:
                        if store.job(identity)["state"] != "queued":
                            return
                        time.sleep(0.2)
                if store.job(identity)["state"] != "queued":
                    return
                store.transition_job(identity, "queued", "running")
                try:
                    candidate = Candidate.model_validate(store.get(job["subject"]))
                    spec = ProjectSpec.model_validate(store.get(candidate.spec_digest))
                    if spec.library is not None:
                        from types import SimpleNamespace
                        from .library_registry import Registry
                        from .profiles import profile_named
                        selected = Registry(SimpleNamespace(store=store, repository=repository)).resolve(spec.library)
                        require(selected == repository.resolve()
                                and spec.library.profile_digests.get(spec.profile) == digest(profile_named(spec.profile)),
                                "library_worker_source_mismatch", "Worker sources or runtime profile differ from the approved library lock.")
                    def expired(_signal, _frame):
                        raise DovetailError("time_limit", "The worker exhausted its approved total wall-clock budget.")
                    signal.signal(signal.SIGALRM, expired)
                    signal.setitimer(signal.ITIMER_REAL, spec.limits.timeout_seconds)
                    require(actor in {p.identity for p in spec.participants}, "forbidden", "Worker identity is not in the approved roster.")
                    cancelled = lambda: bool(store.job(identity)["cancel_requested"])
                    verifier = Verifier(store, repository, store.home / "jobs" / identity, cancelled)
                    if job["kind"] == "experiment":
                        require(spec.profile == "consensus-research-v1", "profile_mismatch", "Experiments require a research profile.")
                        result = {"experiment": explore(spec.parameters, cancelled)}
                    elif job["kind"] == "ethereum-proof":
                        from .ethereum_proof import verify
                        result = verify(verifier, spec, candidate)
                        result["signature"] = KeyStore(home).sign(actor, "evidence",
                            result["proof_receipt_digest"], candidate.spec_digest).model_dump(mode="json")
                    else:
                        result = verifier.verify(spec, candidate)
                        keys = KeyStore(home)
                        signature = keys.sign(actor, "evidence", result["receipt_digest"], candidate.spec_digest)
                        result["signature"] = signature.model_dump(mode="json")
                        if job["kind"] == "build":
                            result.update(verifier.release(spec, candidate, result))
                            result["release_signature"] = keys.sign(actor, "release", result["release_digest"], candidate.spec_digest).model_dump(mode="json")
                    with store.transaction():
                        if cancelled():
                            raise DovetailError("job_cancelled", "Cancelled work cannot publish successful evidence.")
                        if job["kind"] in {"verify", "build"}:
                            store.remember("verification", digest(candidate), actor, result)
                        if job["kind"] == "build":
                            store.remember("release", result["release_digest"], actor, result)
                            store.db.execute("UPDATE projects SET release_digest=?,updated_at=? WHERE id=? AND candidate_digest=? AND spec_digest=?",
                                              (result["release_digest"], time.time(), spec.project, digest(candidate), digest(spec)))
                        store.transition_job(identity, "running", "succeeded", result=result)
                        store.event(spec.project, "job.completed", identity, {"kind": job["kind"], "candidate_digest": digest(candidate)})
                except DovetailError as error:
                    store.transition_job(identity, "running", "cancelled" if error.code == "job_cancelled" else "failed", error=error.payload())
                except Exception as error:
                    store.transition_job(identity, "running", "failed", error={"code": "worker_failed",
                        "message": "The worker failed before issuing complete evidence.", "exception_type": type(error).__name__})
                finally:
                    signal.setitimer(signal.ITIMER_REAL, 0)
    finally:
        store.close()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--home", type=Path, required=True)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--identity", required=True)
    parser.add_argument("--job", required=True)
    args = parser.parse_args()
    execute(args.home, args.repository, args.identity, args.job)
    return 0


if __name__ == "__main__":
    sys.exit(main())
