"""Authenticated proof reuse within an explicitly trusted host, never peer proof acceptance."""
from __future__ import annotations

import fcntl
import hashlib
import hmac
import os
import platform
import secrets
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

from .encoding import canonical, decode, digest
from .errors import DovetailError, require
from .store import Store, atomic_write

PROFILE = "ethereum-ballot-cached-v1"
ASSUMPTION = "trusted-host-proof-cache"
BOUNDARY = "Generic proofs reuse authenticated results from this trusted host. This participant did not independently replay them. Runtime tests, exact specification binding, contract checks and approvals remain local."


def location():
    return Path(os.environ.get("DOVETAIL_HOST_PROOF_CACHE", "~/.cache/dovetail/host-proof-cache")).expanduser().absolute()


def private_root(root, *, create=False):
    if create:
        root.mkdir(mode=0o700, parents=True, exist_ok=True)
    require(root.exists(), "host_cache_missing", "Prepare the trusted host cache with dovetail showcase cache warm before using quick mode.")
    info = root.lstat()
    require(stat.S_ISDIR(info.st_mode) and info.st_uid == os.getuid() and info.st_mode & 0o077 == 0,
            "host_cache_unsafe", "The host cache must be an owner-only directory, not a symbolic link.")


def private_read(path, maximum):
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    except FileNotFoundError:
        raise DovetailError("host_cache_missing", "Prepare the trusted host cache with dovetail showcase cache warm.") from None
    except OSError:
        raise DovetailError("host_cache_unsafe", "Cache artifacts must be private regular files.") from None
    try:
        info = os.fstat(descriptor)
        require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid() and info.st_mode & 0o077 == 0
                and info.st_nlink == 1 and info.st_size <= maximum,
                "host_cache_unsafe", "Cache artifacts must be bounded, owner-only regular files without hard links.")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            return stream.read(maximum + 1)
    finally:
        os.close(descriptor)


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def lean_sources(root):
    for directory, children, files in os.walk(root):
        children[:] = sorted(name for name in children if name not in {".git", ".lake"})
        for name in sorted(files):
            if name.endswith(".lean"):
                yield Path(directory) / name


def runtime_inputs(repository):
    return {"native/bin/dovetail-node-core": repository / ".lake/build/bin/dovetail-node-core",
            "native/link": repository / ".lake/build/bin/dovetail-node-core.rsp",
            **{"native/ir/" + name: repository / ".lake/build/ir" / name for name in
               ("DovetailNodeCore.c", "Dovetail/Runtime/Ballot.c", "Dovetail/Runtime/Projection.c")}}


def check_runtime(repository, cached):
    require(all(cached["inputs"].get(name) == file_hash(path) for name, path in runtime_inputs(repository).items()),
            "host_cache_stale", "The executable or its audited native inputs changed; no cached release is issued.")


def inventory(repository):
    """Bind proof source inputs and executed binaries; cached proof reports replace compiled proof imports."""
    from .profiles import profile_named
    from .verification import source_inventory

    result = {"source/" + name: value for name, value in source_inventory(repository).items()}
    result["policy"] = digest(profile_named(PROFILE))
    result["architecture"] = platform.machine()
    for label, base in (("native", repository), ("evm", repository / "ethereum")):
        for package in sorted((base / ".lake/packages").iterdir()):
            if package.is_dir():
                for path in lean_sources(package):
                    result[f"{label}/dependency-sources/{package.name}/{path.relative_to(package)}"] = file_hash(path)
        lean = subprocess.run(["elan", "which", "lean"], cwd=base, capture_output=True, text=True, check=True, timeout=10)
        executable = Path(lean.stdout.strip()).resolve()
        result[label + "/lean"] = file_hash(executable)
        toolchain = executable.parent.parent / "lib/lean"
        for path in sorted(toolchain.glob("*.so")):
            if path.is_file():
                result[f"{label}/toolchain/{path.relative_to(toolchain)}"] = file_hash(path)
        sources = executable.parent.parent / "src/lean"
        require(sources.is_dir(), "host_cache_sources_missing", "The prepared Lean toolchain must include its foundational sources.")
        for path in lean_sources(sources):
            result[f"{label}/toolchain-source/{path.relative_to(sources)}"] = file_hash(path)
        for name in (("dovetail-audit", "dovetail-node-core") if label == "native" else ("dovetail-evm-audit",)):
            result[label + "/bin/" + name] = file_hash(base / ".lake/build/bin" / name)
    for name in ("DovetailNodeCore.c", "Dovetail/Runtime/Ballot.c", "Dovetail/Runtime/Projection.c"):
        result["native/ir/" + name] = file_hash(repository / ".lake/build/ir" / name)
    result["native/link"] = file_hash(repository / ".lake/build/bin/dovetail-node-core.rsp")
    return result


def publish(root, value):
    private_root(root, create=True)
    key_path = root / "key"
    try:
        descriptor = os.open(key_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    except FileExistsError:
        pass
    else:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(secrets.token_bytes(32))
    key = private_read(key_path, 32)
    require(len(key) == 32, "host_cache_unsafe", "The host cache authentication key is invalid.")
    envelope = {"entry": value, "mac": hmac.digest(key, canonical(value), "sha256").hex()}
    atomic_write(root / "entry.json", canonical(envelope))


def load(repository, *, root=None):
    root = root or location()
    private_root(root)
    key = private_read(root / "key", 32)
    try:
        envelope = decode(private_read(root / "entry.json", 64 * 1024 * 1024))
        value = envelope["entry"]
        valid = len(key) == 32 and hmac.compare_digest(envelope["mac"], hmac.digest(key, canonical(value), "sha256").hex())
    except (ValueError, KeyError, TypeError):
        raise DovetailError("host_cache_corrupt", "The trusted host cache is malformed; prepare it again.") from None
    require(valid, "host_cache_corrupt", "The cache authentication failed; no cached proof result is accepted.")
    require(isinstance(value, dict) and value.get("schema_version") == "dovetail-host-proof-cache-v1"
            and all(name in value for name in ("inputs", "kernel", "compiled_code_audit", "evm_report", "started_at", "finished_at")),
            "host_cache_corrupt", "Unsupported or incomplete host cache format.")
    try:
        current = inventory(repository)
    except (OSError, subprocess.SubprocessError):
        raise DovetailError("host_cache_stale", "A prepared proof dependency or toolchain is missing; prepare the workspace and cache again.") from None
    require(value["inputs"] == current, "host_cache_stale",
            "Sources, proof policy, dependency sources or toolchain changed. Run dovetail showcase cache warm; quick mode will not silently replay proofs.")
    from .ethereum_strict import artifact
    artifact(repository, value["evm_report"])
    require(value["kernel"].get("status") == "verified", "host_cache_corrupt", "Cached kernel evidence is incomplete.")
    return {**value, "provenance": {"schema_version": "dovetail-host-proof-reuse-v1", "mode": "trusted-host-cache",
            "entry_digest": digest(value), "input_digest": digest(value["inputs"]), "host_key_id": hashlib.sha256(key).hexdigest(),
            "proof_started_at": value["started_at"], "proof_finished_at": value["finished_at"], "boundary": BOUNDARY}}


def warm(repository):
    """Run the full independent verifier before publishing reusable generic proof results."""
    from .models import Candidate, Limits, Participant, ProjectSpec, Requirement
    from .profiles import profile_named, validate_spec
    from .verification import Verifier, fingerprint

    root = location()
    private_root(root, create=True)
    profile = profile_named("ethereum-ballot-v2")
    names = ("alice", "bob", "carol")
    spec = validate_spec(ProjectSpec(project="host-cache", goal="Prepare generic proof results for the explicitly trusted host cache",
        profile=profile.id, participants=[Participant(identity=name, public_key=f"{i + 1:02x}" * 32) for i, name in enumerate(names)],
        parameters={"choices": ["no", "yes"], "accounts": {name: "0x" + f"{i + 1:02x}" * 20 for i, name in enumerate(names)}},
        requirements=[Requirement(id=name, description=text) for name, text in profile.guarantees.items()],
        accepted_assumptions=list(profile.assumptions), limits=Limits(timeout_seconds=3600),
        library_commit=subprocess.run(["git", "rev-parse", "HEAD"], cwd=repository, capture_output=True, text=True, check=True).stdout.strip()))
    candidate = Candidate(spec_digest=digest(spec), profile_digest=digest(profile), implementation={"source_digest": fingerprint(repository)})
    before = inventory(repository)
    with tempfile.TemporaryDirectory(prefix="warming-", dir=root) as temporary:
        store = Store(Path(temporary) / "node")
        try:
            verifier = Verifier(store, repository, Path(temporary) / "work")
            result = verifier.verify(spec, candidate)
            require(result["deployable"], "host_cache_incomplete", "Only a complete successful independent check can warm the cache.")
            receipt = result["receipt"]
            contract = store.get(receipt["axes"]["evm-refinement"]["artifact"])
            value = {"schema_version": "dovetail-host-proof-cache-v1", "inputs": before,
                     "kernel": store.get(receipt["axes"]["kernel"]["artifact"]),
                     "compiled_code_audit": store.get(receipt["axes"]["implementation"]["artifact"])["compiled_code_audit"],
                     "evm_report": store.get(contract["report_digest"]), "logs": [store.get(log) for log in receipt["logs"]],
                     "started_at": receipt["started_at"], "finished_at": receipt["finished_at"]}
            require(before == inventory(repository), "host_cache_stale", "Proof inputs changed while warming; no cache entry was published.")
            publish(root, value)
            return {"state": "prepared", "entry_digest": digest(value), "cache": str(root), "boundary": BOUNDARY}
        finally:
            store.close()


def prepare(repository):
    from .sandbox import proof_lock_path

    repository = repository.resolve()
    with proof_lock_path().open("a+") as owned:
        try:
            fcntl.flock(owned, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise DovetailError("proof_busy", "Another proof job owns the host budget; wait before warming the cache.", retryable=True) from None
        result = subprocess.run([sys.executable, str(repository / "scripts/resource_limited_run.py"), "--",
                                 sys.executable, "-m", "pxc.dovetail.host_cache", str(repository)],
                                cwd=repository, capture_output=True, text=True)
        require(result.returncode == 0, "host_cache_warm_failed", "Cache preparation failed; the resource budget was not increased.",
                output=(result.stdout + result.stderr)[-12000:])
        return decode(result.stdout)


if __name__ == "__main__":
    print(canonical(warm(Path(sys.argv[1]))).decode())
