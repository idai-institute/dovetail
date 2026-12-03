"""Authenticated discovery, immutable local/remote locks and explicit project upgrades."""
from __future__ import annotations

import io
import json
import shutil
import subprocess
import tarfile
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace

import pytest
from tuf.api.metadata import Metadata

from pxc.dovetail import library_registry, library_sources, registry_release
from pxc.dovetail.cli import main
from pxc.dovetail.encoding import digest
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.models import LibraryLock, ProjectSpec
from pxc.dovetail.service import Service

REPO = Path(__file__).resolve().parents[3]


def call(service, tool, **arguments):
    value = service.invoke(tool, arguments)
    assert value["ok"], value
    return value["result"]


def commit(repository):
    subprocess.run(["git", "add", "."], cwd=repository, check=True)
    subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                    "commit", "-qm", "test fixture"], cwd=repository, check=True)


@pytest.fixture
def world(tmp_path, monkeypatch):
    repository = tmp_path / "repository"
    repository.mkdir()
    (repository / "Dovetail.lean").write_text("import Dovetail.Example\n")
    (repository / "Dovetail").mkdir()
    (repository / "Dovetail/Example.lean").write_text("def version : Nat := 1\n")
    (repository / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    (repository / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage fixture\nlean_lib Dovetail\n")
    (repository / "lake-manifest.json").write_text('{"packages":[]}\n')
    entries = repository / "library/entries/proofs"
    entries.mkdir(parents=True)
    shutil.copyfile(REPO / "library/entries/proofs/certified-public-ballot.json", entries / "certified-public-ballot.json")
    subprocess.run(["git", "init", "-q"], cwd=repository, check=True)
    commit(repository)
    keys, root, release = tmp_path / "keys", tmp_path / "root.json", tmp_path / "release"
    registry_release.initialize(keys, root)
    registry_release.build(repository, keys, release, "1.0.0")
    mirror = tmp_path / "mirror"
    shutil.copytree(release, mirror)
    monkeypatch.setattr(library_registry, "DEFAULT_URL", mirror.as_uri())
    monkeypatch.setattr(library_registry, "DEFAULT_ROOT", root)
    service = Service(tmp_path / "home", repository=repository)
    yield SimpleNamespace(repository=repository, keys=keys, root=root, release=release,
                          mirror=mirror, service=service, directory=tmp_path)
    service.close()


def project(world, source="dovetail"):
    service = world.service
    participants = [call(service, "identity.create", identity=name) for name in ("alice", "bob", "carol")]
    service.actor = "alice"
    profile = call(service, "profiles.show", profile="voting-unanimous-v1")
    value = call(service, "library.instantiate", entry=source + "/certified-public-ballot", project="ballot",
                 goal="Use an explicitly pinned protocol.", participants=participants,
                 accepted_assumptions=list(profile["assumptions"]))
    for participant in participants:
        approval = service.keys.sign(participant["identity"], "requirements", value["spec_digest"], value["spec_digest"])
        call(service, "requirements.import-approval", project="ballot", approval=approval.model_dump(mode="json"))
    return value


def test_default_discovery_authenticates_and_caches_without_verifying(world, monkeypatch):
    result = call(world.service, "library.search", query="ballot")
    assert result["total"] == 1 and result["source"]["publisher_authenticated"]
    assert result["entries"][0]["readiness"]["current_local_verification"] == "not_run"
    monkeypatch.setattr(library_registry.Transport, "_fetch", lambda *args: pytest.fail("offline discovery used the network"))
    entry = call(world.service, "library.show", entry="certified-public-ballot", offline=True)
    assert entry["reference"] == "dovetail/certified-public-ballot"
    assert entry["source"]["version"] == "1.0.0" and not entry["source"]["stale"]


def test_registering_a_root_preserves_its_metadata(world):
    root = json.loads(world.root.read_text())
    before = json.dumps(root, sort_keys=True)
    call(world.service, "registry.add", name="lab", url=world.mirror.as_uri(), trust_root=root)
    assert json.dumps(root, sort_keys=True) == before
    assert call(world.service, "library.update", source="lab")["publisher_authenticated"]
    assert call(world.service, "library.install", entry="lab/certified-public-ballot")["lock"]["source"] == "lab"


@pytest.mark.parametrize("kind", ["catalog", "bundle", "signature"])
def test_tampered_remote_content_is_rejected_before_installation(world, kind):
    if kind == "signature":
        path = world.mirror / "metadata/timestamp.json"
        value = json.loads(path.read_text())
        value["signatures"][0]["sig"] = "00" * 64
        path.write_text(json.dumps(value))
    else:
        suffix = "*.catalog.json" if kind == "catalog" else "*.tar.gz"
        path = next((world.mirror / "targets").glob(suffix))
        path.write_bytes(path.read_bytes() + b"modified")
    result = world.service.invoke("library.install", {"entry": "certified-public-ballot"})
    assert not result["ok"]
    assert not list((world.service.store.home / "library/installed").glob("*.json"))


def test_local_source_does_not_shadow_default_registry_and_snapshots_are_frozen(world):
    call(world.service, "registry.add-local", name="lab", path=str(world.repository))
    installed = call(world.service, "library.install", entry="lab/certified-public-ballot")
    locked = Path(installed["repository"])
    (world.repository / "Dovetail/Example.lean").write_text("def version : Nat := 2\n")
    assert (locked / "Dovetail/Example.lean").read_text() == "def version : Nat := 1\n"
    fresh = call(world.service, "library.install", entry="lab/certified-public-ballot")
    assert fresh["lock"]["bundle_digest"] != installed["lock"]["bundle_digest"]
    default = call(world.service, "library.install", entry="certified-public-ballot")
    assert default["lock"]["source"] == "dovetail" and default["lock"]["version"] == "1.0.0"
    assert (Path(default["repository"]) / "Dovetail/Example.lean").read_text() == "def version : Nat := 1\n"
    missing = world.service.invoke("library.show", {"entry": "missing/certified-public-ballot"})
    assert missing["error"]["code"] == "registry_unknown"


def test_local_upgrade_changes_spec_and_invalidates_approvals_and_candidate(world):
    original = project(world, "local")
    candidate = call(world.service, "candidate.create", project="ballot")
    selected = world.service.repository_for(ProjectSpec.model_validate(original["specification"]))
    (world.repository / "Dovetail/Example.lean").write_text("def version : Nat := 2\n")
    assert call(world.service, "project.show", project="ballot")["phase"] == "library-unprepared"
    assert (selected / "Dovetail/Example.lean").read_text() == "def version : Nat := 1\n"
    upgraded = call(world.service, "library.upgrade", project="ballot", entry="local/certified-public-ballot",
                    expected_spec_digest=original["spec_digest"])
    assert upgraded["spec_digest"] != original["spec_digest"]
    assert upgraded["candidate_digest"] is None and upgraded["release_digest"] is None
    assert upgraded["approvals"] == [] and upgraded["missing_approvals"] == ["alice", "bob", "carol"]
    assert candidate["candidate"]["spec_digest"] == original["spec_digest"]


def test_installed_tampering_blocks_candidate_and_cannot_relabel_the_snapshot(world):
    original = project(world)
    selected = world.service.repository_for(ProjectSpec.model_validate(original["specification"]))
    (selected / "Dovetail/Example.lean").chmod(0o600)
    (selected / "Dovetail/Example.lean").write_text("def version : Nat := 999\n")
    assert world.service.invoke("candidate.create", {"project": "ballot"})["error"]["code"] == "library_source_changed"
    assert world.service.invoke("library.install", {"entry": "certified-public-ballot"})["error"]["code"] == "library_source_changed"


def test_worker_launch_uses_the_project_snapshot(world, monkeypatch):
    from pxc.dovetail import job_control
    created = project(world)
    call(world.service, "candidate.create", project="ballot")
    queued = call(world.service, "jobs.submit", project="ballot", kind="verify", idempotency_key="verify")
    commands = []
    monkeypatch.setattr(job_control.subprocess, "Popen", lambda command, **kwargs: commands.append(command) or SimpleNamespace(pid=999999))
    monkeypatch.setattr(job_control, "process_identity", lambda pid: None)
    call(world.service, "jobs.start", job=queued["job"]["id"])
    command = commands[0]
    expected = world.service.repository_for(ProjectSpec.model_validate(created["specification"]))
    assert command[command.index("--repository") + 1] == str(expected)
    assert str(world.repository) not in command


def test_imported_project_keeps_portable_lock_and_requires_local_installation(world):
    original = project(world)
    call(world.service, "candidate.create", project="ballot")
    peer = Service(world.directory / "peer", "bob", repository=world.repository)
    try:
        shutil.copy2(world.service.store.home / "keys/bob.ed25519", peer.store.home / "keys/bob.ed25519")
        imported = call(peer, "project.import", **call(world.service, "project.export", project="ballot"))
        assert imported["spec_digest"] == original["spec_digest"] and imported["phase"] == "library-blocked"
        call(peer, "library.install", entry="certified-public-ballot", version="1.0.0")
        assert call(peer, "project.show", project="ballot")["phase"] == "library-unprepared"
        assert not (peer.store.home / "keys/alice.ed25519").exists()
    finally:
        peer.close()


def test_registry_update_does_not_upgrade_projects_and_rejects_rollback(world):
    original = project(world)
    (world.repository / "Dovetail/Example.lean").write_text("def version : Nat := 2\n")
    commit(world.repository)
    second = world.directory / "release2"
    registry_release.build(world.repository, world.keys, second, "1.1.0", previous=world.release)
    shutil.copytree(second, world.mirror, dirs_exist_ok=True)
    call(world.service, "library.update")
    assert call(world.service, "library.show", entry="certified-public-ballot")["source"]["version"] == "1.1.0"
    assert call(world.service, "project.show", project="ballot")["spec_digest"] == original["spec_digest"]
    assert call(world.service, "library.lock", project="ballot")["lock"]["version"] == "1.0.0"
    shutil.copytree(world.release, world.mirror, dirs_exist_ok=True)
    assert world.service.invoke("library.update")["error"]["code"] == "registry_update_failed"


def test_expired_cached_discovery_is_labelled_and_new_downloads_require_refresh(world):
    call(world.service, "library.update")
    path = world.service.store.home / "library/registries/dovetail/metadata/timestamp.json"
    metadata = Metadata.from_file(str(path))
    metadata.signed.expires = datetime.now(timezone.utc) - timedelta(seconds=1)
    metadata.sign(registry_release.signer(world.keys, "timestamp"))
    path.write_bytes(metadata.to_bytes())
    assert call(world.service, "library.search", offline=True)["source"]["stale"]
    assert world.service.invoke("library.install", {"entry": "certified-public-ballot"})["error"]["code"] == "registry_metadata_expired"


def test_cached_catalog_cannot_be_substituted(world):
    call(world.service, "library.update")
    (world.service.store.home / "library/registries/dovetail/catalog.json").write_text('{}')
    assert world.service.invoke("library.search", {"offline": True})["error"]["code"] == "registry_cache_invalid"


@pytest.mark.parametrize("name,kind", [("../outside", "file"), ("Dovetail/Link.lean", "symlink"), ("Dovetail/Big.lean", "oversized")])
def test_archive_rejects_traversal_links_and_expansion(world, name, kind, monkeypatch):
    data = io.BytesIO()
    with tarfile.open(fileobj=data, mode="w:gz") as archive:
        info = tarfile.TarInfo(name)
        if kind == "symlink":
            info.type, info.linkname = tarfile.SYMTYPE, "/etc/passwd"
        if kind == "oversized":
            monkeypatch.setattr(library_sources, "MAX_SOURCES", 1)
            info.size = 2
        archive.addfile(info, io.BytesIO(b"xx") if kind == "oversized" else None)
    with pytest.raises((DovetailError, ValueError)):
        library_sources.unpack(world.directory / "unsafe-cache", data.getvalue(), "0" * 64)
    assert not (world.directory / "outside").exists()


def test_legacy_project_serialization_preserves_signed_identity():
    values = {"project": "old", "goal": "Old signed project", "profile": "consensus-research-v1", "library_commit": "a" * 40,
              "participants": [{"identity": "alice", "public_key": "b" * 64}]}
    spec = ProjectSpec.model_validate(values)
    assert "library" not in spec.model_dump(mode="json")
    assert digest(ProjectSpec.model_validate(spec.model_dump(mode="json"))) == digest(spec)


def test_cli_aliases_use_the_same_registry_tools(world, monkeypatch, capsys):
    monkeypatch.setenv("PXC_DOVETAIL_SOURCE", str(world.repository))
    assert main(["--home", str(world.service.store.home), "library", "search", "ballot"]) == 0
    result = json.loads(capsys.readouterr().out)
    assert result["tool"] == "library.search" and result["result"]["total"] == 1
    assert main(["--home", str(world.service.store.home), "registry"]) == 0
    assert json.loads(capsys.readouterr().out)["tool"] == "registry.list"


def test_remote_sessions_cannot_add_trust_or_prepare_sources(world):
    world.service.local_control = False
    assert world.service.invoke("registry.add-local", {"name": "lab", "path": str(world.repository)})["error"]["code"] == "local_control_required"
    assert world.service.invoke("library.install", {"entry": "certified-public-ballot"})["error"]["code"] == "local_control_required"


def test_local_paths_and_registry_roots_cannot_silently_change(world):
    call(world.service, "registry.add-local", name="lab", path=str(world.repository))
    other = world.directory / "other"
    shutil.copytree(world.repository, other)
    assert world.service.invoke("registry.add-local", {"name": "lab", "path": str(other)})["error"]["code"] == "registry_source_conflict"
    assert world.service.invoke("registry.add-local", {"name": "dovetail", "path": str(other)})["error"]["code"] == "registry_reserved"


def test_source_commit_alone_cannot_disguise_a_different_local_snapshot(world):
    first = call(world.service, "library.install", entry="local/certified-public-ballot")
    (world.repository / "Dovetail/Example.lean").write_text("def version : Nat := 2\n")
    second = call(world.service, "library.install", entry="local/certified-public-ballot")
    assert first["lock"]["commit"] == second["lock"]["commit"]
    assert first["lock_digest"] != second["lock_digest"]
    lock = LibraryLock.model_validate(first["lock"])
    assert library_registry.Registry(world.service).resolve(lock) == Path(first["repository"])


def test_metadata_refresh_needs_no_offline_root_key_and_preserves_versions(world):
    mirrored = world.directory / "mirrored"
    call(world.service, "registry.mirror", output=str(mirrored))
    (world.keys / "root.pem").unlink()
    output = world.directory / "refreshed"
    report = call(world.service, "registry.refresh", signing_directory=str(world.keys), previous=str(mirrored), output=str(output))
    assert report["metadata_only"] and report["version"] == "1.0.0"
    assert (output / "catalog.json").read_bytes() == (world.release / "catalog.json").read_bytes()
    shutil.copytree(output, world.mirror, dirs_exist_ok=True)
    assert call(world.service, "library.update")["publisher_authenticated"]
    assert call(world.service, "library.install", entry="certified-public-ballot")["lock"]["version"] == "1.0.0"


def test_authenticated_root_rotation_survives_offline_restart(world, monkeypatch):
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from securesystemslib.signer import CryptoSigner
    initial = Metadata.from_file(str(world.root))
    rotated = Metadata.from_file(str(world.root))
    replacement = CryptoSigner(Ed25519PrivateKey.generate())
    rotated.signed.version = initial.signed.version + 1
    rotated.signed.keys[replacement.public_key.keyid] = replacement.public_key
    rotated.signed.roles["root"].keyids = [replacement.public_key.keyid]
    rotated.sign(registry_release.signer(world.keys, "root"))
    rotated.sign(replacement, append=True)
    (world.mirror / "metadata/2.root.json").write_bytes(rotated.to_bytes())
    call(world.service, "library.update")
    monkeypatch.setattr(library_registry.Transport, "_fetch", lambda *args: pytest.fail("offline lookup contacted the registry"))
    assert call(world.service, "library.search", offline=True)["source"]["publisher_authenticated"]


def test_registry_download_never_forwards_authentication_to_a_redirect():
    import urllib.request
    from pxc.dovetail.registry_transport import Redirect
    request = urllib.request.Request("https://api.github.com/repos/example/library/releases/assets/1",
                                     headers={"Authorization": "Bearer example-test-token"})
    redirected = Redirect().redirect_request(request, None, 302, "", {}, "https://release-assets.githubusercontent.com/file")
    assert not redirected.has_header("Authorization")


def test_same_length_bundle_tampering_is_rejected_with_a_structured_error(world):
    call(world.service, "library.update")
    path = next((world.mirror / "targets").glob("*.tar.gz"))
    data = bytearray(path.read_bytes())
    data[-1] ^= 1
    path.write_bytes(data)
    result = world.service.invoke("library.install", {"entry": "certified-public-ballot"})
    assert result["error"]["code"] == "registry_authentication_failed"


def test_previously_installed_local_version_remains_available_after_edits(world):
    first = call(world.service, "library.install", entry="local/certified-public-ballot")
    (world.repository / "Dovetail/Example.lean").write_text("def version : Nat := 2\n")
    selected = call(world.service, "library.install", entry="local/certified-public-ballot", version=first["lock"]["version"])
    assert selected["lock_digest"] == first["lock_digest"]


def test_remote_instantiation_cannot_bypass_installation_policy(world):
    world.service.local_control = False
    result = world.service.invoke("library.instantiate", {"entry": "certified-public-ballot", "project": "ballot",
        "goal": "Test installation policy", "participants": [{"identity": "alice", "public_key": "1" * 64}]})
    assert result["error"]["code"] == "local_control_required"


def test_plain_install_never_evaluates_library_sources(world):
    marker = world.directory / "must-not-execute"
    (world.repository / "lakefile.lean").write_text(
        'import Lake\n#eval IO.FS.writeFile "' + str(marker) + '" "executed"\n')
    installed = call(world.service, "library.install", entry="local/certified-public-ballot")
    assert installed["current_local_verification"] == "not_run"
    assert not marker.exists()


def test_checkout_free_project_uses_the_default_registry(world):
    world.service.repository = world.directory / "no-checkout"
    identities = [call(world.service, "identity.create", identity=name) for name in ("alice", "bob", "carol")]
    world.service.actor = "alice"
    created = call(world.service, "project.create", project="ballot", goal="Use the managed default library.",
                   profile="voting-unanimous-v1", participants=identities)
    assert created["specification"]["library"]["source"] == "dovetail"
    assert world.service.repository_for(ProjectSpec.model_validate(created["specification"])).is_dir()


def test_old_local_snapshot_can_be_shown_and_instantiated(world):
    installed = call(world.service, "library.install", entry="local/certified-public-ballot")
    (world.repository / "Dovetail/Example.lean").write_text("def version : Nat := 9\n")
    version = installed["lock"]["version"]
    shown = call(world.service, "library.show", entry="local/certified-public-ballot", version=version)
    assert shown["source"]["version"] == version
    roster = [call(world.service, "identity.create", identity=name) for name in ("alice", "bob", "carol")]
    world.service.actor = "alice"
    created = call(world.service, "library.instantiate", entry="local/certified-public-ballot", version=version,
                   project="old", goal="Use a previous local snapshot.", participants=roster)
    assert created["specification"]["library"] == installed["lock"]


def test_builtin_sources_cannot_be_shadowed_in_configuration(world):
    path = world.service.store.home / "library/sources.json"
    path.parent.mkdir(mode=0o700, exist_ok=True)
    path.write_text('{"dovetail": {"kind": "local"}}')
    result = world.service.invoke("registry.list", {})
    assert result["error"]["code"] == "registry_reserved"


def test_incompatible_runtime_profile_cannot_inherit_a_library_lock(world):
    created = project(world)
    spec = ProjectSpec.model_validate(created["specification"])
    spec.library.profile_digests[spec.profile] = "0" * 64
    with pytest.raises(DovetailError, match="pinned library does not support"):
        world.service.repository_for(spec)


@pytest.mark.parametrize("damage", ["commit", "repository", "versioned", "bundle"])
def test_publication_checks_reviewed_assets_before_calling_github(world, monkeypatch, damage):
    subprocess.run(["git", "remote", "add", "origin", "git@github.com:example/library.git"],
                   cwd=world.repository, check=True)
    actual = subprocess.run
    def run(command, **kwargs):
        assert command[0] != "gh", "invalid publication reached GitHub"
        return actual(command, **kwargs)
    monkeypatch.setattr(subprocess, "run", run)
    report = json.loads((world.release / "release.json").read_text())
    expected_commit, expected_repository = report["commit"], "example/library"
    if damage == "commit":
        expected_commit = "0" * 40
    elif damage == "repository":
        expected_repository = "other/library"
    elif damage == "versioned":
        (world.release / "metadata/1.targets.json").write_text("{}")
    else:
        next((world.release / "targets").glob("*.tar.gz")).unlink()
    result = world.service.invoke("registry.publish", {"output": str(world.release),
              "expected_commit": expected_commit, "expected_repository": expected_repository})
    assert not result["ok"] and result["error"]["code"] in {
        "registry_publication_invalid", "registry_publication_mismatch", "registry_repository_mismatch"}


def test_publication_uploads_a_draft_before_publishing(world, monkeypatch):
    subprocess.run(["git", "remote", "add", "origin", "git@github.com:example/library.git"],
                   cwd=world.repository, check=True)
    actual, calls = subprocess.run, []
    def run(command, **kwargs):
        if command[0] != "gh":
            return actual(command, **kwargs)
        calls.append(command)
        return SimpleNamespace(returncode=0, stdout="", stderr="")
    monkeypatch.setattr(subprocess, "run", run)
    report = json.loads((world.release / "release.json").read_text())
    result = call(world.service, "registry.publish", output=str(world.release),
                  expected_commit=report["commit"], expected_repository="example/library")
    assert calls[0][:3] == ["gh", "release", "create"] and "--draft" in calls[0]
    assert calls[1][:3] == ["gh", "release", "edit"] and "--draft=false" in calls[1]
    assert not result["verification_authority_granted"]


def test_cli_rejects_missing_root_and_version_without_entry(world, capsys):
    home = str(world.service.store.home)
    assert main(["--home", home, "registry", "add", "other", world.mirror.as_uri(),
                 "--trust-root", str(world.directory / "missing.json")]) == 1
    assert json.loads(capsys.readouterr().out)["error"]["code"] == "registry_root_unreadable"
    assert main(["--home", home, "init", "--version", "1.0.0", "--json", "{}"]) == 1
    assert json.loads(capsys.readouterr().out)["error"]["code"] == "library_reference_required"


def test_dependency_cache_copies_keep_symlinks_private(tmp_path):
    from pxc.dovetail.library_build import closed_cache, copy_cache
    source, target = tmp_path / "source", tmp_path / "target"
    source.mkdir()
    (source / "package").mkdir()
    (source / "package/lakefile.lean").write_text("original")
    (source / "alias").symlink_to(source / "package", target_is_directory=True)
    copy_cache(source, target)
    assert (target / "alias").resolve() == target / "package"
    (target / "alias/lakefile.lean").write_text("private")
    assert (source / "package/lakefile.lean").read_text() == "original"
    (source / "external").symlink_to(tmp_path / "outside", target_is_directory=True)
    assert not closed_cache(source)
    with pytest.raises(DovetailError, match="external symbolic links"):
        copy_cache(source, tmp_path / "other")


def test_source_bundles_retain_third_party_license_notices(world):
    directory = world.repository / "LICENSES"
    directory.mkdir()
    (directory / "Lean-Apache-2.0.txt").write_text("Third-party notice")
    installed = call(world.service, "library.install", entry="local/certified-public-ballot")
    assert (Path(installed["repository"]) / "LICENSES/Lean-Apache-2.0.txt").read_text() == "Third-party notice"


def test_cache_preparation_skips_unrelated_executables(tmp_path):
    from pxc.dovetail.library_build import copy_cache
    source, target = tmp_path / "source", tmp_path / "target"
    (source / "build/bin").mkdir(parents=True)
    for name in ("dovetail-audit", "dovetail-audit.trace", "unrelated-demo", "unrelated-demo.trace"):
        (source / "build/bin" / name).write_bytes(b"executable or trace")
    copy_cache(source, target, ["dovetail-audit"])
    assert {path.name for path in (target / "build/bin").iterdir()} == {"dovetail-audit", "dovetail-audit.trace"}


def test_compressed_headers_cannot_exceed_the_expansion_budget(world, monkeypatch):
    import gzip
    monkeypatch.setattr(library_sources, "MAX_TAR_BYTES", 1024)
    data = gzip.compress(b"x" * 1048576)
    with pytest.raises(DovetailError, match="headers and sources"):
        library_sources.unpack(world.directory / "bounded", data, "0" * 64)


def test_local_registry_urls_support_spaces(world):
    spaced = world.directory / "registry with spaces"
    shutil.copytree(world.release, spaced)
    call(world.service, "registry.add", name="spaced", url=spaced.as_uri(), trust_root=json.loads(world.root.read_text()))
    assert call(world.service, "library.install", entry="spaced/certified-public-ballot")["publisher_authenticated"]


@pytest.mark.parametrize("manifest", ["lake-manifest.json", "ethereum/lake-manifest.json"])
def test_floating_dependency_revisions_cannot_be_snapshotted(world, manifest):
    path = world.repository / manifest
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps({"packages": [{"type": "git", "rev": "main"}]}))
    result = world.service.invoke("library.install", {"entry": "local/certified-public-ballot"})
    assert result["error"]["code"] == "library_dependency_unpinned"


def test_publication_refuses_ignored_source_inputs(world):
    (world.repository / ".gitignore").write_text("Dovetail/Unreviewed.lean\n")
    commit(world.repository)
    (world.repository / "Dovetail/Unreviewed.lean").write_text("def unreviewed : Nat := 7\n")
    result = world.service.invoke("registry.release", {"signing_directory": str(world.keys),
              "output": str(world.directory / "next"), "version": "2.0.0"})
    assert result["error"]["code"] == "registry_source_uncommitted"
    assert not (world.directory / "next").exists()


def test_project_guidance_prepares_the_exact_pinned_library(world):
    project(world)
    shown = call(world.service, "project.show", project="ballot")
    assert shown["phase"] == "library-unprepared"
    assert shown["next_actions"][0]["arguments"] == {
        "entry": "dovetail/certified-public-ballot", "version": "1.0.0", "prepare": True}


def test_local_versions_disambiguate_commits_with_identical_source_snapshots(world):
    first = call(world.service, "library.install", entry="local/certified-public-ballot")
    (world.repository / "README.md").write_text("A documentation-only change.\n")
    commit(world.repository)
    second = call(world.service, "library.install", entry="local/certified-public-ballot")
    assert first["lock"]["bundle_digest"] == second["lock"]["bundle_digest"]
    assert first["lock"]["commit"] != second["lock"]["commit"]
    assert first["lock"]["version"] != second["lock"]["version"]
    for installed in (first, second):
        restored = call(world.service, "library.install", entry="local/certified-public-ballot", version=installed["lock"]["version"])
        assert restored["lock"] == installed["lock"]
