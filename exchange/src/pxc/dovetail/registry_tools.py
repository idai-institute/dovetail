"""One registry and installation interface shared by CLI, MCP and authenticated HTTP."""
from __future__ import annotations

from pathlib import Path
from typing import Any

from pydantic import Field

from .errors import require
from .library_registry import Registry
from .library_tools import ShowArgs
from .models import Contract, Digest, LibraryLock, Name


class Empty(Contract):
    pass


class AddArgs(Contract):
    name: Name
    url: str = Field(min_length=1, max_length=2048)
    trust_root: dict[str, Any]


class LocalArgs(Contract):
    name: Name
    path: str = Field(min_length=1, max_length=4096)


class UpdateArgs(Contract):
    source: Name = "dovetail"


class InstallArgs(ShowArgs):
    prepare: bool = False


class ProjectArgs(Contract):
    project: Name


class UpgradeArgs(ShowArgs):
    project: Name
    expected_spec_digest: Digest


class InitializeArgs(Contract):
    signing_directory: str
    root_path: str


class ReleaseArgs(Contract):
    signing_directory: str
    output: str
    version: str
    previous: str | None = None


class MirrorArgs(Contract):
    source: Name = "dovetail"
    output: str


class RefreshArgs(Contract):
    signing_directory: str
    previous: str
    output: str


class PublishArgs(Contract):
    output: str
    expected_repository: str = Field(pattern=r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
    expected_commit: str = Field(pattern=r"^[0-9a-f]{40}$")


def install(service):
    registry = Registry(service)

    def local():
        require(service.local_control, "local_control_required", "Registry configuration, installation and publication require the local operator.")

    def add(args):
        local()
        return registry.add(args.name, {"kind": "registry", "url": args.url, "root": args.trust_root})

    def add_local(args):
        local()
        return registry.add(args.name, {"kind": "local", "path": args.path})

    def update(args):
        local()
        return registry.update(args.source)

    def install_library(args):
        local()
        result = registry.install(args.entry, args.version, offline=args.offline)
        if args.prepare:
            from .library_build import prepare
            result["preparation"] = prepare(Path(result["repository"]), service.repository,
                                            ethereum=result["lock"]["entry"] == "ethereum-unanimous-ballot")
        return result

    def lock(args):
        _, spec = service._project(args.project)
        return {"project": spec.project, "lock": spec.library.model_dump(mode="json") if spec.library else None,
                "legacy_checkout": spec.library is None, "library_commit": spec.library_commit}

    def upgrade(args):
        local()
        from .service import ReviseProjectArgs
        row, spec = service._project(args.project)
        require(row["spec_digest"] == args.expected_spec_digest, "revision_conflict", "Review the current project before selecting another library snapshot.")
        installed = registry.install(args.entry, args.version, offline=args.offline)
        if spec.library is not None:
            require(installed["lock"]["entry"] == spec.library.entry, "library_entry_mismatch", "An upgrade must keep this project's protocol entry; create a new project for another protocol.")
        return service.project_revise(ReviseProjectArgs(project=args.project, expected_spec_digest=args.expected_spec_digest,
                                     library=LibraryLock.model_validate(installed["lock"])))

    def initialize(args):
        local()
        from .registry_release import initialize
        return initialize(Path(args.signing_directory).expanduser(), Path(args.root_path).expanduser())

    def release(args):
        local()
        from .registry_release import build
        from .library_sources import inventory
        import subprocess
        status = subprocess.run(["git", "status", "--porcelain"], cwd=service.repository, capture_output=True, text=True, timeout=30, check=True)
        require(not status.stdout.strip(), "registry_source_uncommitted", "Commit and review the release sources before preparing publication assets.")
        tracked = subprocess.run(["git", "ls-files", "-z"], cwd=service.repository, capture_output=True, text=True, timeout=30, check=True)
        require(set(inventory(service.repository)) <= set(tracked.stdout.split("\0")),
                "registry_source_uncommitted", "Release bundles cannot contain ignored or untracked source inputs.")
        return build(service.repository, Path(args.signing_directory).expanduser(), Path(args.output).expanduser(),
                     args.version, previous=Path(args.previous).expanduser() if args.previous else None)

    def mirror(args):
        local()
        from .registry_release import mirror
        return mirror(registry, args.source, Path(args.output).expanduser())

    def refresh(args):
        local()
        from .registry_release import refresh
        return refresh(Path(args.signing_directory).expanduser(), Path(args.previous).expanduser(), Path(args.output).expanduser())

    def publish(args):
        local()
        from .registry_release import publish
        return publish(service.repository, Path(args.output).expanduser(), args.expected_repository, args.expected_commit)

    for name, arguments, handler, summary, read_only in (
        ("registry.list", Empty, lambda _: {"sources": [registry.describe(name, value) for name, value in registry.configuration().items()]}, "List the default registry and explicitly configured remote or local sources.", True),
        ("registry.add", AddArgs, add, "Register a named registry with an explicitly supplied publisher trust root; names cannot silently replace existing sources.", False),
        ("registry.add-local", LocalArgs, add_local, "Register a development checkout under an explicit local source name.", False),
        ("registry.initialize", InitializeArgs, initialize, "Create private signing keys and a public bootstrap root for a new registry.", False),
        ("registry.release", ReleaseArgs, release, "Prepare signed source-release assets without publishing or claiming verification.", False),
        ("registry.mirror", MirrorArgs, mirror, "Authenticate the current publication assets, including expired metadata needed for publisher recovery.", False),
        ("registry.refresh", RefreshArgs, refresh, "Renew signed metadata without changing any source releases or requiring the offline root key.", False),
        ("registry.publish", PublishArgs, publish, "Publish the reviewed signed assets to the explicitly selected GitHub repository and commit.", False),
        ("library.update", UpdateArgs, update, "Authenticate a registry update; existing project locks are never changed.", False),
        ("library.install", InstallArgs, install_library, "Install an exact immutable source snapshot, optionally preparing its bounded checking environment.", False),
        ("library.lock", ProjectArgs, lock, "Read the library identity approved by this project's participants.", True),
        ("library.upgrade", UpgradeArgs, upgrade, "Explicitly revise a project's library lock, invalidating prior approvals, candidates and release authority.", False),
    ):
        service.register(name, arguments, handler, summary, read_only)
