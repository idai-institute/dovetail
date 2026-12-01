"""TUF-backed default registry, explicit local sources and per-project resolution."""
from __future__ import annotations

import hashlib
import re
import subprocess
from datetime import datetime, timezone
from pathlib import Path

from tuf.api import exceptions
from tuf.api.metadata import Metadata
from tuf.ngclient import Updater
from tuf.ngclient.config import UpdaterConfig

from pxc.library.store import Entry, LibraryStore

from . import library_sources as sources
from .encoding import canonical, decode, digest
from .errors import DovetailError, require
from .models import LibraryLock
from .profiles import catalog
from .registry_transport import Transport, validate_url
from .store import atomic_write

DEFAULT_URL = "github://idai-institute/dovetail"
DEFAULT_ROOT = Path(__file__).with_name("registry-root.json")
ABI = "dovetail-library-v1"


def profile_digests():
    return {name: digest(value) for name, value in catalog().items()}


def commit(root):
    result = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True, timeout=10)
    require(result.returncode == 0 and re.fullmatch(r"[0-9a-f]{40}", result.stdout.strip()) is not None,
            "library_source_missing", "A local library source must be a Git checkout.")
    return result.stdout.strip()


def cached_metadata(directory, bootstrap):
    root = Metadata.from_bytes(bootstrap)
    root.verify_delegate("root", root)
    for version in range(root.signed.version + 1, root.signed.version + 101):
        path = directory / "root_history" / f"{version}.root.json"
        if not path.exists():
            path = directory / f"{version}.root.json"
        if not path.exists():
            break
        successor = Metadata.from_file(str(path))
        require(successor.signed.version == version, "registry_cache_invalid", "Cached root versions are inconsistent.")
        root.verify_delegate("root", successor)
        successor.verify_delegate("root", successor)
        root = successor
    timestamp = Metadata.from_file(str(directory / "timestamp.json"))
    snapshot_bytes = (directory / "snapshot.json").read_bytes()
    target_bytes = (directory / "targets.json").read_bytes()
    snapshot, targets = Metadata.from_bytes(snapshot_bytes), Metadata.from_bytes(target_bytes)
    for name, value in (("timestamp", timestamp), ("snapshot", snapshot), ("targets", targets)):
        root.verify_delegate(name, value)
    timestamp.signed.snapshot_meta.verify_length_and_hashes(snapshot_bytes)
    snapshot.signed.meta["targets.json"].verify_length_and_hashes(target_bytes)
    require(timestamp.signed.snapshot_meta.version == snapshot.signed.version
            and snapshot.signed.meta["targets.json"].version == targets.signed.version,
            "registry_cache_invalid", "Cached registry metadata versions are inconsistent.")
    expires = min(value.signed.expires for value in (root, timestamp, snapshot, targets))
    return targets.signed.targets, expires


class Registry:
    def __init__(self, service):
        self.service = service
        self.root = service.store.home / "library"

    def configuration(self):
        path = self.root / "sources.json"
        values = decode(path.read_bytes()) if path.exists() else {}
        require(isinstance(values, dict), "registry_configuration_invalid", "Registry configuration is not an object.")
        require(not {"dovetail", "local"}.intersection(values), "registry_reserved", "Built-in source names cannot be replaced.")
        return {"dovetail": {"kind": "registry", "url": DEFAULT_URL, "root": decode(DEFAULT_ROOT.read_bytes())},
                "local": {"kind": "local", "path": str(self.service.repository)}, **values}

    def source(self, name):
        require(re.fullmatch(r"[a-z][a-z0-9_-]{0,63}", name) is not None, "registry_name_invalid", "Invalid library source name.")
        value = self.configuration().get(name)
        require(value is not None, "registry_unknown", "This library source is not configured; add it explicitly before using it.", source=name)
        return value

    def add(self, name, value):
        require(self.service.local_control, "local_control_required", "Only the local operator can configure library sources and publisher trust.")
        require(name not in {"dovetail", "local"}, "registry_reserved", "Built-in source names cannot be replaced.")
        if value["kind"] == "registry":
            validate_url(value["url"])
            root = Metadata.from_bytes(canonical(value["root"]))
            root.verify_delegate("root", root)
            require(not root.signed.is_expired(), "registry_root_expired", "The supplied trust root has expired.")
        else:
            source = Path(value["path"]).expanduser().resolve()
            commit(source)
            sources.inventory(source)
            value = {"kind": "local", "path": str(source)}
        with sources.locked(self.root):
            path = self.root / "sources.json"
            current = decode(path.read_bytes()) if path.exists() else {}
            require(name not in current or current[name] == value, "registry_source_conflict", "An existing source cannot silently change origin or trust root; register a different name.")
            current[name] = value
            atomic_write(path, canonical(current))
        return {"source": name, **self.describe(name, value)}

    @staticmethod
    def describe(name, value):
        return {"name": name, "kind": value["kind"], "location": value.get("url", value.get("path")),
                "authority_digest": digest(value) if value["kind"] == "registry" else digest({"kind": "local", "name": name}),
                "default": name == "dovetail"}

    def update(self, name="dovetail"):
        value = self.source(name)
        require(value["kind"] == "registry", "registry_update_unavailable", "Local sources are read from their checkout; install again to snapshot changes.")
        with sources.locked(self.root):
            directory = self.root / "registries" / name
            directory.mkdir(mode=0o700, parents=True, exist_ok=True)
            metadata = directory / "metadata"
            metadata.mkdir(mode=0o700, exist_ok=True)
            transport = Transport(value["url"])
            try:
                updater = Updater(str(metadata), transport.base + "/metadata/", fetcher=transport,
                                  bootstrap=canonical(value["root"]), config=UpdaterConfig(max_root_rotations=100,
                                      root_max_length=65536, timestamp_max_length=65536, snapshot_max_length=4_194_304,
                                      targets_max_length=8_388_608))
                updater.refresh()
                info = updater.get_targetinfo("catalog.json")
                require(info is not None, "registry_catalog_missing", "The signed registry does not contain a catalog.")
                data = transport.target(info, 8_388_608)
                self.validate_index(decode(data))
                atomic_write(directory / "catalog.json", data)
            except (exceptions.RepositoryError, exceptions.DownloadError) as error:
                raise DovetailError("registry_update_failed", "Registry metadata or downloads could not be authenticated; installed project pins are unchanged.",
                                    details={"source": name, "cause": type(error).__name__}) from error
        _, freshness = self.index(name, fetch=False)
        return {"source": name, **freshness, "projects_changed": False}

    @staticmethod
    def validate_index(value):
        require(isinstance(value, dict) and value.get("schema_version") == "dovetail-registry-v1"
                and isinstance(value.get("releases"), list) and 0 < len(value["releases"]) <= 200,
                "registry_catalog_invalid", "Unsupported or unbounded registry catalog.")
        versions = []
        for release in value["releases"]:
            require(release.get("abi") == ABI and isinstance(release.get("entries"), list)
                    and len(release["entries"]) <= 2000, "registry_incompatible", "Registry release is incompatible with this Dovetail library interface.")
            versions.append(release["version"])
            entries = [Entry.model_validate(entry) for entry in release["entries"]]
            require(len({entry.id for entry in entries}) == len(entries), "registry_catalog_invalid", "Registry release contains duplicate entry identifiers.")
        require(len(set(versions)) == len(versions), "registry_catalog_invalid", "Registry catalog contains duplicate versions.")

    def index(self, name, *, fetch=True):
        value = self.source(name)
        directory = self.root / "registries" / name
        if not (directory / "catalog.json").exists() and fetch:
            self.update(name)
        require((directory / "catalog.json").is_file(), "registry_cache_missing", "Refresh this registry before searching offline.", source=name)
        try:
            targets, expires = cached_metadata(directory / "metadata", canonical(value["root"]))
            data = (directory / "catalog.json").read_bytes()
            targets["catalog.json"].verify_length_and_hashes(data)
        except (exceptions.RepositoryError, OSError, KeyError, ValueError) as error:
            raise DovetailError("registry_cache_invalid", "Cached registry metadata or catalog failed authentication; refresh it explicitly.") from error
        result = decode(data)
        self.validate_index(result)
        return result, {"expires_at": expires.isoformat(), "stale": expires <= datetime.now(timezone.utc),
                        "publisher_authenticated": True, "current_local_verification": "not_run"}

    def entries(self, name="dovetail", version=None, *, offline=False):
        value = self.source(name)
        if value["kind"] == "local":
            if version is not None:
                for path in (self.root / "installed").glob("*.json"):
                    previous = LibraryLock.model_validate(decode(path.read_bytes()))
                    if previous.source == name and previous.version == version:
                        root = self.resolve(previous)
                        return list(LibraryStore(root).load().values()), previous.model_dump(mode="json"), {
                            "kind": "local", "publisher_authenticated": False, "stale": False, "version": version}
                raise DovetailError("library_local_version_missing", "Install this exact local snapshot before selecting its version.")
            return list(LibraryStore(Path(value["path"])).load().values()), None, {"kind": "local", "publisher_authenticated": False, "stale": False}
        index, status = self.index(name, fetch=not offline)
        release = next((item for item in index["releases"] if item["version"] == version), None) if version else index["releases"][-1]
        require(release is not None, "library_version_missing", "The requested version is absent from the authenticated registry catalog.", version=version)
        return [Entry.model_validate(entry) for entry in release["entries"]], release, {"kind": "registry", **status, "version": release["version"]}

    def select(self, reference, version=None, *, offline=False):
        pieces = reference.split("/")
        require(len(pieces) in {1, 2}, "library_reference_invalid", "Use source/entry or an entry in the default registry.")
        name, identity = pieces if len(pieces) == 2 else ("dovetail", pieces[0])
        entries, release, status = self.entries(name, version, offline=offline)
        entry = next((entry for entry in entries if entry.id == identity), None)
        require(entry is not None, "library_entry_missing", "This exact entry is absent from the selected source; no other source was substituted.", source=name, entry=identity)
        return name, entry, release, status

    def install(self, reference, version=None, *, offline=False):
        require(self.service.local_control, "local_control_required", "Installing source snapshots requires the local operator; peers cannot choose executable build inputs.")
        name = reference.split("/", 1)[0] if "/" in reference else "dovetail"
        local_version = version if self.source(name)["kind"] == "local" else None
        if local_version:
            for path in (self.root / "installed").glob("*.json"):
                previous = LibraryLock.model_validate(decode(path.read_bytes()))
                if previous.source == name and previous.entry == reference.split("/")[-1] and previous.version == local_version:
                    return {"lock": previous.model_dump(mode="json"), "lock_digest": digest(previous),
                            "repository": str(self.resolve(previous)), "current_local_verification": "not_run", "publisher_authenticated": False}
        name, entry, release, status = self.select(reference, None if local_version else version, offline=offline)
        value = self.source(name)
        authority = self.describe(name, value)["authority_digest"]
        if value["kind"] == "local":
            root = Path(value["path"])
            data, files = sources.pack(root)
            source_commit = commit(root)
            release = {"version": "local-" + digest(files)[:16] + "-" + source_commit[:12], "commit": source_commit, "source_digest": digest(files),
                       "lean_toolchain": (root / "lean-toolchain").read_text().strip(), "profile_digests": profile_digests()}
            archive_digest = hashlib.sha256(data).hexdigest()
            require(local_version is None or release["version"] == local_version, "library_local_version_missing",
                    "This checkout differs from the requested local snapshot; provide the exact approved sources.")
        else:
            directory = self.root / "registries" / name
            targets, _ = cached_metadata(directory / "metadata", canonical(value["root"]))
            info = targets.get(release["bundle"])
            require(info is not None, "registry_target_missing", "The release bundle is absent from authenticated targets metadata.")
            archive_digest = info.hashes["sha256"]
            cached = self.root / "archives" / (archive_digest + ".tar.gz")
            if cached.exists():
                data = cached.read_bytes()
                info.verify_length_and_hashes(data)
            else:
                require(not offline, "library_offline_missing", "This exact library archive is not available offline.")
                require(not status["stale"], "registry_metadata_expired", "Refresh expired registry metadata before downloading a new release.")
                data = Transport(value["url"]).target(info, sources.MAX_ARCHIVE)
        lock = LibraryLock(source=name, kind=value["kind"], entry=entry.id, version=release["version"],
                           commit=release["commit"], bundle_digest=archive_digest, source_digest=release["source_digest"],
                           entry_digest=digest(entry.model_dump(mode="json")), authority_digest=authority,
                           lean_toolchain=release["lean_toolchain"], profile_digests=release["profile_digests"])
        root = sources.save_install(self.root, lock, data)
        return {"lock": lock.model_dump(mode="json"), "lock_digest": digest(lock), "repository": str(root),
                "current_local_verification": "not_run", "publisher_authenticated": value["kind"] == "registry"}

    def resolve(self, lock):
        value = self.source(lock.source)
        require(value["kind"] == lock.kind and self.describe(lock.source, value)["authority_digest"] == lock.authority_digest,
                "library_authority_mismatch", "This project's library source and trust configuration must be explicitly installed on this node.")
        return sources.resolve(self.root, lock)
