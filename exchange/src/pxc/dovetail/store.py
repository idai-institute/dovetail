"""Private content-addressed artifacts and transactional project/job state."""
from __future__ import annotations

import os
import hashlib
import re
import secrets
import shlex
import sqlite3
import stat
import time
from contextlib import contextmanager
from pathlib import Path
from typing import Any, Iterator

from .encoding import blob_digest, canonical, decode
from .errors import DovetailError, require

SHA256 = re.compile(r"^[0-9a-f]{64}$")


def file_digest(path: Path) -> str:
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as handle:
        require(stat.S_ISREG(os.fstat(handle.fileno()).st_mode), "artifact_corrupt", "Artifact must be a regular file.")
        return hashlib.file_digest(handle, "sha256").hexdigest()


def verified_copy(source: Path, target: Path, expected: str, mode: int = 0o400) -> None:
    temporary = target.with_name(f".{target.name}.{secrets.token_hex(8)}.tmp")
    try:
        with os.fdopen(os.open(source, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as reader:
            require(stat.S_ISREG(os.fstat(reader.fileno()).st_mode), "artifact_corrupt", "Artifact must be a regular file.")
            with os.fdopen(os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL, mode), "wb") as writer:
                hashed = hashlib.sha256()
                while chunk := reader.read(1024 * 1024):
                    hashed.update(chunk)
                    writer.write(chunk)
                require(hashed.hexdigest() == expected, "artifact_corrupt", "Artifact content does not match its digest.")
                writer.flush()
                os.fsync(writer.fileno())
        temporary.replace(target)
        directory = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        temporary.unlink(missing_ok=True)


def atomic_write(path: Path, content: bytes, mode: int = 0o600) -> None:
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    temporary = path.with_name(f".{path.name}.{secrets.token_hex(8)}.tmp")
    descriptor = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL, mode)
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(content)
            handle.flush()
            os.fsync(handle.fileno())
        temporary.replace(path)
        directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        temporary.unlink(missing_ok=True)


class Store:
    def __init__(self, home: Path):
        self.home = home.expanduser().absolute()
        require(not self.home.is_symlink(), "unsafe_home", "The Dovetail home must not be a symbolic link.")
        self.home.mkdir(parents=True, exist_ok=True, mode=0o700)
        require(self.home.stat().st_uid == os.getuid(), "unsafe_home", "Dovetail home is owned by another user.")
        require(self.home.stat().st_mode & 0o077 == 0, "unsafe_home",
                f"The Dovetail state directory {self.home} must be private because it holds signing keys. "
                f"If it is dedicated to your node, run chmod 700 -- {shlex.quote(str(self.home))}. "
                "For a separate node, choose a new directory with dovetail --home PATH COMMAND.",
                path=str(self.home))
        self.blobs = self.home / "blobs"
        self.blobs.mkdir(exist_ok=True, mode=0o700)
        require(not self.blobs.is_symlink(), "unsafe_home", "Artifact storage must not be a symbolic link.")
        database = self.home / "state.sqlite3"
        require(not database.is_symlink(), "unsafe_home", "The state database must not be a symbolic link.")
        self.db = sqlite3.connect(database, isolation_level=None, timeout=30)
        os.chmod(database, 0o600)
        self.db.row_factory = sqlite3.Row
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("PRAGMA foreign_keys=ON")
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.executescript("""
            CREATE TABLE IF NOT EXISTS projects (
                id TEXT PRIMARY KEY, owner TEXT NOT NULL, spec_digest TEXT NOT NULL,
                candidate_digest TEXT, release_digest TEXT, revision INTEGER NOT NULL DEFAULT 1,
                created_at REAL NOT NULL, updated_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS revisions (
                project TEXT NOT NULL REFERENCES projects(id), revision INTEGER NOT NULL,
                spec_digest TEXT NOT NULL, created_at REAL NOT NULL,
                PRIMARY KEY(project, revision)
            );
            CREATE TABLE IF NOT EXISTS records (
                kind TEXT NOT NULL, subject TEXT NOT NULL, signer TEXT NOT NULL,
                digest TEXT NOT NULL, created_at REAL NOT NULL,
                PRIMARY KEY(kind, subject, signer)
            );
            CREATE TABLE IF NOT EXISTS jobs (
                id TEXT PRIMARY KEY, kind TEXT NOT NULL, project TEXT NOT NULL,
                subject TEXT NOT NULL, request_digest TEXT NOT NULL,
                state TEXT NOT NULL, result_digest TEXT, error_digest TEXT,
                created_at REAL NOT NULL, updated_at REAL NOT NULL,
                cancel_requested INTEGER NOT NULL DEFAULT 0,
                idempotency_key TEXT UNIQUE
            );
            CREATE TABLE IF NOT EXISTS deployments (
                id TEXT PRIMARY KEY, project TEXT NOT NULL, participant TEXT NOT NULL,
                plan_digest TEXT NOT NULL UNIQUE, release_digest TEXT NOT NULL,
                state TEXT NOT NULL, updated_at REAL NOT NULL, details_digest TEXT
            );
            CREATE TABLE IF NOT EXISTS job_attempts (
                id INTEGER PRIMARY KEY AUTOINCREMENT, job TEXT NOT NULL REFERENCES jobs(id),
                pid INTEGER NOT NULL, process_digest TEXT NOT NULL, created_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS events (
                sequence INTEGER PRIMARY KEY AUTOINCREMENT, project TEXT NOT NULL,
                kind TEXT NOT NULL, subject TEXT NOT NULL, details_digest TEXT NOT NULL,
                created_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS tokens (
                hash TEXT PRIMARY KEY, actor TEXT NOT NULL, scopes TEXT NOT NULL,
                expires_at REAL NOT NULL, revoked INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS sessions (
                context TEXT PRIMARY KEY, project TEXT NOT NULL, actor TEXT NOT NULL,
                configuration_digest TEXT NOT NULL, certificate_digest TEXT, created_at REAL NOT NULL
            );
            CREATE TABLE IF NOT EXISTS signing_locks (
                purpose TEXT NOT NULL, context TEXT NOT NULL, signer TEXT NOT NULL,
                subject TEXT NOT NULL, record_digest TEXT NOT NULL,
                PRIMARY KEY(purpose,context,signer)
            );
            CREATE TABLE IF NOT EXISTS messages (
                context TEXT NOT NULL, kind TEXT NOT NULL, signer TEXT NOT NULL,
                subject TEXT NOT NULL, digest TEXT NOT NULL,
                PRIMARY KEY(context,kind,signer,subject)
            );
            CREATE TABLE IF NOT EXISTS ethereum_transactions (
                plan_digest TEXT PRIMARY KEY, project TEXT NOT NULL, actor TEXT NOT NULL,
                chain_id INTEGER NOT NULL, sender TEXT NOT NULL, nonce INTEGER NOT NULL,
                transaction_hash TEXT NOT NULL, signed_digest TEXT NOT NULL, created_at REAL NOT NULL,
                genesis_hash TEXT NOT NULL,
                UNIQUE(chain_id,genesis_hash,sender,nonce)
            );
            CREATE TABLE IF NOT EXISTS ethereum_contracts (
                project TEXT NOT NULL, actor TEXT NOT NULL, spec_digest TEXT NOT NULL,
                candidate_digest TEXT NOT NULL, address TEXT NOT NULL, transaction_hash TEXT NOT NULL,
                artifact_digest TEXT NOT NULL, anchor_digest TEXT NOT NULL,
                PRIMARY KEY(project,actor,spec_digest,candidate_digest)
            );
        """)
        if "genesis_hash" not in {row[1] for row in self.db.execute("PRAGMA table_info(ethereum_transactions)")}:
            with self.transaction():
                if "genesis_hash" not in {row[1] for row in self.db.execute("PRAGMA table_info(ethereum_transactions)")}:
                    self.db.execute("CREATE TABLE ethereum_transactions_next (plan_digest TEXT PRIMARY KEY, project TEXT NOT NULL, actor TEXT NOT NULL, "
                        "chain_id INTEGER NOT NULL, sender TEXT NOT NULL, nonce INTEGER NOT NULL, transaction_hash TEXT NOT NULL, "
                        "signed_digest TEXT NOT NULL, created_at REAL NOT NULL, genesis_hash TEXT NOT NULL, UNIQUE(chain_id,genesis_hash,sender,nonce))")
                    self.db.execute("INSERT INTO ethereum_transactions_next SELECT *, '' FROM ethereum_transactions")
                    self.db.execute("DROP TABLE ethereum_transactions")
                    self.db.execute("ALTER TABLE ethereum_transactions_next RENAME TO ethereum_transactions")

    def close(self) -> None:
        self.db.close()

    @contextmanager
    def transaction(self) -> Iterator[None]:
        self.db.execute("BEGIN IMMEDIATE")
        try:
            yield
        except BaseException:
            self.db.execute("ROLLBACK")
            raise
        self.db.execute("COMMIT")

    def put_bytes(self, content: bytes) -> str:
        identity = blob_digest(content)
        target = self.blobs / identity
        if target.exists() or target.is_symlink():
            require(self.get_bytes(identity) == content, "artifact_corrupt", "Stored artifact content differs.")
        else:
            atomic_write(target, content, 0o400)
        return identity

    def put(self, value: Any) -> str:
        return self.put_bytes(canonical(value))

    def put_file(self, source: Path) -> str:
        identity = file_digest(source)
        target = self.blobs / identity
        if target.exists() or target.is_symlink():
            require(file_digest(target) == identity, "artifact_corrupt", "Stored artifact content differs.")
        else:
            verified_copy(source, target, identity)
        return identity

    def copy_artifact(self, identity: str, target: Path, mode: int = 0o400) -> None:
        require(bool(SHA256.fullmatch(identity)), "invalid_digest", "Expected a SHA-256 artifact digest.")
        verified_copy(self.blobs / identity, target, identity, mode)

    def get_bytes(self, identity: str) -> bytes:
        require(bool(SHA256.fullmatch(identity)), "invalid_digest", "Expected a SHA-256 artifact digest.")
        path = self.blobs / identity
        require(not path.is_symlink(), "artifact_corrupt", "An artifact must not be a symbolic link.")
        try:
            content = path.read_bytes()
        except FileNotFoundError as error:
            raise DovetailError("artifact_missing", "Artifact is not available locally.",
                                details={"digest": identity}) from error
        require(blob_digest(content) == identity, "artifact_corrupt", "Artifact content does not match its digest.",
                digest=identity)
        return content

    def get(self, identity: str) -> Any:
        return decode(self.get_bytes(identity))

    def project(self, identity: str) -> dict[str, Any]:
        row = self.db.execute("SELECT * FROM projects WHERE id=?", (identity,)).fetchone()
        require(row is not None, "project_missing", "Project is not registered in this Dovetail home.", project=identity)
        return dict(row)

    def event(self, project: str, kind: str, subject: str, details: Any) -> int:
        artifact = self.put(details)
        result = self.db.execute("INSERT INTO events(project,kind,subject,details_digest,created_at) VALUES(?,?,?,?,?)",
                                 (project, kind, subject, artifact, time.time()))
        return int(result.lastrowid)

    def remember(self, kind: str, subject: str, signer: str, value: Any) -> str:
        artifact = self.put(value)
        self.db.execute("INSERT INTO records VALUES(?,?,?,?,?) ON CONFLICT(kind,subject,signer) "
                        "DO UPDATE SET digest=excluded.digest,created_at=excluded.created_at",
                        (kind, subject, signer, artifact, time.time()))
        return artifact

    def records(self, kind: str, subject: str) -> list[dict[str, Any]]:
        return [self.get(row[0]) for row in self.db.execute(
            "SELECT digest FROM records WHERE kind=? AND subject=? ORDER BY signer", (kind, subject))]

    def start_job(self, kind: str, project: str, subject: str, request: Any,
                  idempotency_key: str | None = None) -> tuple[dict[str, Any], bool]:
        request_digest = self.put(request)
        with self.transaction():
            if idempotency_key:
                previous = self.db.execute("SELECT * FROM jobs WHERE idempotency_key=?", (idempotency_key,)).fetchone()
                if previous:
                    require((previous["kind"], previous["project"], previous["subject"], previous["request_digest"])
                            == (kind, project, subject, request_digest), "idempotency_conflict",
                            "This idempotency key belongs to a different request or revision.")
                    return dict(previous), False
            identity = "job_" + secrets.token_hex(12)
            now = time.time()
            self.db.execute("INSERT INTO jobs(id,kind,project,subject,request_digest,state,created_at,updated_at,"
                            "idempotency_key) VALUES(?,?,?,?,?,'queued',?,?,?)",
                            (identity, kind, project, subject, request_digest, now, now, idempotency_key))
        return self.job(identity), True

    def job(self, identity: str) -> dict[str, Any]:
        row = self.db.execute("SELECT * FROM jobs WHERE id=?", (identity,)).fetchone()
        require(row is not None, "job_missing", "Job was not found.")
        return dict(row)

    def transition_job(self, identity: str, expected: str, state: str, *, result: Any = None,
                       error: Any = None) -> None:
        transitions = {"queued": {"running", "cancelled"}, "running": {"succeeded", "failed", "cancelled", "interrupted"},
                       "interrupted": {"queued", "cancelled"}}
        require(state in transitions.get(expected, set()), "invalid_transition", "Invalid job state transition.")
        result_digest = self.put(result) if result is not None else None
        error_digest = self.put(error) if error is not None else None
        changed = self.db.execute("UPDATE jobs SET state=?,result_digest=?,error_digest=?,updated_at=? WHERE id=? AND state=?",
                                  (state, result_digest, error_digest, time.time(), identity, expected))
        require(changed.rowcount == 1, "state_conflict", "Job state changed; read the job before retrying.")
