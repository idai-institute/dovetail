"""Build signed library release assets; private signing keys never enter bundles."""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from datetime import datetime, timedelta, timezone
from pathlib import Path

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from securesystemslib.signer import CryptoSigner
from tuf.api.metadata import Metadata, MetaFile, Root, Snapshot, TargetFile, Targets, Timestamp

from pxc.library.store import LibraryStore

from .encoding import canonical, decode, digest
from .errors import require
from .library_registry import ABI, commit, profile_digests
from .library_sources import pack
from .store import atomic_write

ROLES = ("root", "targets", "snapshot", "timestamp")


def initialize(keys: Path, output: Path):
    require(not keys.exists() and not output.exists(), "registry_keys_exist", "Use new paths for registry signing keys and the bootstrap root.")
    keys.mkdir(mode=0o700, parents=True)
    root = Metadata(Root(expires=datetime.now(timezone.utc) + timedelta(days=3650)))
    signers = {}
    for role in ROLES:
        private = Ed25519PrivateKey.generate()
        signers[role] = CryptoSigner(private)
        atomic_write(keys / (role + ".pem"), private.private_bytes(serialization.Encoding.PEM,
                     serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
        root.signed.add_key(signers[role].public_key, role)
    root.sign(signers["root"])
    data = root.to_bytes()
    atomic_write(keys / "root.json", data)
    atomic_write(output, data, 0o644)
    return {"root": str(output), "root_digest": hashlib.sha256(data).hexdigest(), "signing_directory": str(keys)}


def signer(keys, role):
    path = keys / (role + ".pem")
    require(not path.is_symlink() and path.stat().st_uid == os.getuid() and not path.stat().st_mode & 0o077,
            "registry_key_unsafe", "Registry signing keys must be private files owned by this user.")
    return CryptoSigner(serialization.load_pem_private_key(path.read_bytes(), password=None))


def build(repository: Path, keys: Path, output: Path, version: str, *, previous: Path | None = None):
    require(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.-]+)?", version) is not None,
            "registry_version_invalid", "Use a semantic library release version.")
    require(not output.exists(), "registry_output_exists", "Use a new output directory for each immutable release.")
    require(not keys.resolve().is_relative_to(repository.resolve()), "registry_key_unsafe", "Signing keys must be stored outside the source checkout.")
    root = Metadata.from_file(str(keys / "root.json"))
    root.verify_delegate("root", root)
    data, files = pack(repository)
    entries = [entry.model_dump(mode="json") for entry in LibraryStore(repository).load().values()]
    source_commit = commit(repository)
    tag = "library-v" + version
    name = "library-" + source_commit + ".tar.gz"
    archive = TargetFile.from_data(name, data, ["sha256"])
    archive.unrecognized_fields["custom"] = {"release": tag}
    release = {"version": version, "commit": source_commit, "abi": ABI, "bundle": name,
               "source_digest": digest(files), "lean_toolchain": (repository / "lean-toolchain").read_text().strip(),
               "profile_digests": profile_digests(), "entries": entries}
    releases, targets, number = [], {}, 1
    if previous is not None:
        metadata = Metadata.from_file(str(previous / "metadata/targets.json"))
        root.verify_delegate("targets", metadata)
        index = (previous / "catalog.json").read_bytes()
        metadata.signed.targets["catalog.json"].verify_length_and_hashes(index)
        releases = decode(index)["releases"]
        targets = {key: value for key, value in metadata.signed.targets.items() if key != "catalog.json"}
        number = metadata.signed.version + 1
    require(all(item["version"] != version for item in releases), "registry_version_exists", "A published version cannot be replaced.")
    require(name not in targets, "registry_commit_exists", "This source commit already has a published release.")
    index = canonical({"schema_version": "dovetail-registry-v1", "releases": [*releases, release]})
    targets[name] = archive
    targets["catalog.json"] = TargetFile.from_data("catalog.json", index, ["sha256"])
    now = datetime.now(timezone.utc)
    target_meta = Metadata(Targets(version=number, expires=now + timedelta(days=90), targets=targets))
    target_meta.sign(signer(keys, "targets"))
    target_bytes = target_meta.to_bytes()
    root.verify_delegate("targets", target_meta)
    snapshot = Metadata(Snapshot(version=number, expires=now + timedelta(days=90),
                        meta={"targets.json": MetaFile.from_data(number, target_bytes, ["sha256"])}))
    snapshot.sign(signer(keys, "snapshot"))
    snapshot_bytes = snapshot.to_bytes()
    timestamp = Metadata(Timestamp(version=number, expires=now + timedelta(days=7),
                         snapshot_meta=MetaFile.from_data(number, snapshot_bytes, ["sha256"])))
    timestamp.sign(signer(keys, "timestamp"))
    root.verify_delegate("snapshot", snapshot)
    root.verify_delegate("timestamp", timestamp)
    output.mkdir(mode=0o700, parents=True)
    metadata_dir, target_dir = output / "metadata", output / "targets"
    metadata_dir.mkdir()
    target_dir.mkdir()
    if previous is not None:
        for path in (previous / "metadata").glob("*.root.json"):
            shutil.copyfile(path, metadata_dir / path.name)
        for path in (previous / "targets").glob("*.tar.gz"):
            shutil.copyfile(path, target_dir / path.name)
    for filename, content in ((f"{root.signed.version}.root.json", root.to_bytes()), ("root.json", root.to_bytes()),
                              ("timestamp.json", timestamp.to_bytes()), (f"{number}.snapshot.json", snapshot_bytes),
                              ("snapshot.json", snapshot_bytes), (f"{number}.targets.json", target_bytes), ("targets.json", target_bytes)):
        atomic_write(metadata_dir / filename, content, 0o644)
    atomic_write(target_dir / (archive.hashes["sha256"] + "." + name), data, 0o644)
    atomic_write(target_dir / (targets["catalog.json"].hashes["sha256"] + ".catalog.json"), index, 0o644)
    atomic_write(output / "catalog.json", index, 0o644)
    report = {"schema_version": "dovetail-registry-release-v1", "version": version, "tag": tag,
              "commit": source_commit, "source_digest": release["source_digest"], "bundle_digest": archive.hashes["sha256"],
              "verification": "not_run", "boundary": "Registry signatures authenticate sources and publication; they do not grant proof verification, human review or deployment approval."}
    atomic_write(output / "release.json", canonical(report), 0o644)
    return report


def mirror(registry, source: str, output: Path):
    from .library_registry import cached_metadata
    from .registry_transport import Transport

    require(not output.exists(), "registry_output_exists", "Use a new directory for the authenticated publication snapshot.")
    config = registry.source(source)
    require(config["kind"] == "registry", "registry_kind_invalid", "Only a signed registry can be mirrored for publication.")
    transport = Transport(config["url"])
    output.mkdir(mode=0o700, parents=True)
    metadata = output / "metadata"
    metadata.mkdir()
    bootstrap = canonical(config["root"])
    current = Metadata.from_bytes(bootstrap)
    for version in range(current.signed.version, current.signed.version + 101):
        if version == current.signed.version:
            data = bootstrap
        else:
            from tuf.api.exceptions import DownloadHTTPError
            try:
                data = transport.download_bytes(transport.base + f"/metadata/{version}.root.json", 65536)
            except DownloadHTTPError as error:
                if error.status_code != 404:
                    raise
                break
        atomic_write(metadata / "root_history" / f"{version}.root.json", data)
        atomic_write(metadata / f"{version}.root.json", data)
    for name in ("timestamp", "snapshot", "targets"):
        atomic_write(metadata / (name + ".json"), transport.download_bytes(transport.base + f"/metadata/{name}.json", 8_388_608))
    targets, _ = cached_metadata(metadata, bootstrap)
    index = transport.target(targets["catalog.json"], 8_388_608)
    registry.validate_index(decode(index))
    atomic_write(output / "catalog.json", index)
    (output / "targets").mkdir()
    atomic_write(output / "targets" / (targets["catalog.json"].hashes["sha256"] + ".catalog.json"), index)
    root = max((metadata / "root_history").glob("*.root.json"), key=lambda path: int(path.name.split(".")[0]))
    atomic_write(metadata / "root.json", root.read_bytes())
    return {"directory": str(output), "publisher_authenticated": True, "freshness_required": False,
            "boundary": "Publication recovery can authenticate expired metadata; clients still require fresh metadata for new downloads."}


def refresh(keys: Path, previous: Path, output: Path):
    require(not output.exists(), "registry_output_exists", "Use a new directory for refreshed signed metadata.")
    root = Metadata.from_file(str(keys / "root.json"))
    root.verify_delegate("root", root)
    targets = Metadata.from_file(str(previous / "metadata/targets.json"))
    root.verify_delegate("targets", targets)
    index = (previous / "catalog.json").read_bytes()
    targets.signed.targets["catalog.json"].verify_length_and_hashes(index)
    number = targets.signed.version + 1
    now = datetime.now(timezone.utc)
    targets.signed.version = number
    targets.signed.expires = now + timedelta(days=90)
    targets.sign(signer(keys, "targets"))
    target_bytes = targets.to_bytes()
    snapshot = Metadata(Snapshot(version=number, expires=now + timedelta(days=90),
                        meta={"targets.json": MetaFile.from_data(number, target_bytes, ["sha256"])}))
    snapshot.sign(signer(keys, "snapshot"))
    timestamp = Metadata(Timestamp(version=number, expires=now + timedelta(days=7),
                         snapshot_meta=MetaFile.from_data(number, snapshot.to_bytes(), ["sha256"])))
    timestamp.sign(signer(keys, "timestamp"))
    for name, value in (("targets", targets), ("snapshot", snapshot), ("timestamp", timestamp)):
        root.verify_delegate(name, value)
        atomic_write(output / "metadata" / (name + ".json"), value.to_bytes(), 0o644)
        if name != "timestamp":
            atomic_write(output / "metadata" / f"{number}.{name}.json", value.to_bytes(), 0o644)
    for path in (previous / "metadata").glob("*.root.json"):
        atomic_write(output / "metadata" / path.name, path.read_bytes(), 0o644)
    atomic_write(output / "metadata/root.json", root.to_bytes(), 0o644)
    atomic_write(output / "metadata" / f"{root.signed.version}.root.json", root.to_bytes(), 0o644)
    atomic_write(output / "catalog.json", index, 0o644)
    atomic_write(output / "targets" / (targets.signed.targets["catalog.json"].hashes["sha256"] + ".catalog.json"), index, 0o644)
    latest = decode(index)["releases"][-1]
    report = {"schema_version": "dovetail-registry-release-v1", "version": latest["version"],
              "tag": f"library-v{latest['version']}-metadata.{number}", "commit": latest["commit"],
              "source_digest": latest["source_digest"], "verification": "not_run", "metadata_only": True}
    atomic_write(output / "release.json", canonical(report), 0o644)
    return report


def publish(repository: Path, output: Path, expected_repository: str, expected_commit: str):
    from .library_registry import DEFAULT_ROOT, cached_metadata

    report = decode((output / "release.json").read_bytes())
    require(report["commit"] == expected_commit and re.fullmatch(r"library-v[A-Za-z0-9._-]+", report["tag"]) is not None,
            "registry_publication_mismatch", "Review the exact release commit and tag before publishing.")
    remote = subprocess.run(["git", "remote", "get-url", "--push", "origin"], cwd=repository, capture_output=True, text=True, timeout=30, check=True).stdout.strip()
    match = re.fullmatch(r"(?:https://github.com/|git@github.com:)([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?", remote)
    require(match is not None and match[1].casefold() == expected_repository.casefold(),
            "registry_repository_mismatch", "The reviewed repository must match the checkout's push destination.")
    root = Metadata.from_file(str(output / "metadata/root.json"))
    root.verify_delegate("root", root)
    target_meta = Metadata.from_file(str(output / "metadata/targets.json"))
    root.verify_delegate("targets", target_meta)
    _, expires = cached_metadata(output / "metadata", DEFAULT_ROOT.read_bytes())
    require(expires > datetime.now(timezone.utc), "registry_metadata_expired", "Refresh expired metadata before publication.")
    target_meta.signed.targets["catalog.json"].verify_length_and_hashes((output / "catalog.json").read_bytes())
    latest = decode((output / "catalog.json").read_bytes())["releases"][-1]
    require(latest["commit"] == expected_commit and latest["version"] == report["version"],
            "registry_publication_mismatch", "The reviewed publication identity differs from the signed catalog.")
    for role in ("snapshot", "targets"):
        plain = output / "metadata" / (role + ".json")
        version = Metadata.from_file(str(plain)).signed.version
        require((output / "metadata" / f"{version}.{role}.json").read_bytes() == plain.read_bytes(),
                "registry_publication_invalid", "Versioned metadata differs from its authenticated contents.")
    if not report.get("metadata_only"):
        bundle = target_meta.signed.targets[latest["bundle"]]
        require((output / "targets" / (bundle.hashes["sha256"] + "." + bundle.path)).is_file(),
                "registry_publication_invalid", "A source release must include its authenticated bundle.")
    assets = sorted((output / "metadata").glob("*.json")) + sorted((output / "targets").iterdir()) + [output / "release.json"]
    require(len({path.name for path in assets}) == len(assets) and all(path.is_file() and not path.is_symlink() for path in assets),
            "registry_publication_invalid", "Publication assets must be distinct regular files.")
    for path in (output / "targets").iterdir():
        identity, name = path.name.split(".", 1)
        info = target_meta.signed.targets[name]
        require(identity == info.hashes["sha256"], "registry_publication_invalid", "Asset filename does not match signed target metadata.")
        info.verify_length_and_hashes(path.read_bytes())
    with tempfile.TemporaryDirectory(prefix="dovetail-registry-publish-") as temporary:
        notes = Path(temporary) / "notes.md"
        notes.write_text(f"Library sources at `{expected_commit}`.\n\n"
                         "Signed registry metadata authenticates these artifacts. Catalog review status remains explicit; "
                         "each deployment still requires its own verification and approvals.\n")
        command = ["gh", "release", "create", report["tag"], "--repo", expected_repository, "--target", expected_commit,
                   "--title", "Dovetail library " + report["version"], "--notes-file", str(notes), "--draft", *map(str, assets)]
        created = subprocess.run(command, cwd=repository, capture_output=True, text=True, timeout=180)
        require(created.returncode == 0, "registry_publication_failed", "Release creation failed; inspect any retained draft before retrying.", diagnostics=created.stderr[-2000:])
        published = subprocess.run(["gh", "release", "edit", report["tag"], "--repo", expected_repository,
                                    "--draft=false", "--latest=false"], cwd=repository, capture_output=True, text=True, timeout=60)
        require(published.returncode == 0, "registry_publication_failed", "The uploaded release remains a draft; publication did not complete.")
    return {"url": f"https://github.com/{expected_repository}/releases/tag/{report['tag']}", "commit": expected_commit,
            "tag": report["tag"], "verification_authority_granted": False}
