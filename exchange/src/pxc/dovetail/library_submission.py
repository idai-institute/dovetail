"""Immutable library proposals and explicit draft-PR publication; never execute submissions."""
from __future__ import annotations

import fcntl
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
from contextlib import contextmanager
from pathlib import Path

from pydantic import Field

from pxc.library.store import Entry, LibraryStore

from .encoding import canonical, decode, digest
from .errors import require
from .models import Contract, Digest, Name
from .store import atomic_write

BOUNDARY = "A submission is an unchecked proposal. Only a reviewed and verified merge adds it to the authoritative library; no runtime is installed by submitting."
CHECKS = ["repository lint", "Core validation", "full validation for proofs, protocol behavior or template claims", "human semantic review"]
NEW_SOURCE = re.compile(r"(?:Dovetail/(?:[A-Z][A-Za-z0-9_]*/)*[A-Z][A-Za-z0-9_]*\.lean|protocols/[a-z0-9]+(?:-[a-z0-9]+)*\.json|tests/test_[a-z0-9_]+\.py)\Z")


class SubmitArgs(Contract):
    entry: dict = Field(description="New catalog entry, including exact Lean references, meaning and boundary. Review and check claims must be absent or unchecked.")
    files: dict[str, str] = Field(default_factory=dict, max_length=32,
        description="New production Lean modules, protocol manifests and regression tests. Existing files cannot be overwritten.")
    rationale: str = Field(min_length=1, max_length=12000)


class SubmissionArgs(Contract):
    submission: Digest


class PublishArgs(SubmissionArgs):
    expected_commit: str = Field(pattern=r"^[0-9a-f]{40}$")
    expected_repository: str = Field(pattern=r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", max_length=200)
    remote: Name = "origin"
    base: Name = "main"


class ExportArgs(SubmissionArgs):
    artifact: str = Field(default="proposal", pattern=r"^(proposal|patch)$")
    offset: int = Field(default=0, ge=0)
    limit: int = Field(default=65536, ge=1, le=262144)


def command(cwd, *arguments):
    result = subprocess.run(arguments, cwd=cwd, capture_output=True, text=True, timeout=90,
        env={**os.environ, "GIT_TERMINAL_PROMPT": "0", "GH_PROMPT_DISABLED": "1"})
    require(result.returncode == 0, "submission_command_failed", "Library proposal command failed; no acceptance is implied.",
            command=list(arguments[:2]), diagnostics=result.stderr[-3000:])
    return result.stdout.strip()


@contextmanager
def locked(directory: Path):
    require(not directory.is_symlink(), "unsafe_home", "Submission storage cannot be a symbolic link.")
    directory.mkdir(parents=True, exist_ok=True, mode=0o700)
    with os.fdopen(os.open(directory / "lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600), "a+") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def install(service):
    root = service.store.home / "library-submissions"

    def local():
        require(service.local_control, "local_control_required", "Library proposals and publication require the local operator.")
        return service._actor()

    def load(identity):
        actor = local()
        path = root / identity / "proposal.json"
        require(path.is_file() and not path.is_symlink(), "submission_missing", "No local proposal with that digest exists.")
        proposal = decode(path.read_bytes())
        require(digest(proposal) == identity, "submission_corrupt", "Proposal content no longer matches its digest.")
        require(proposal["actor"] == actor, "forbidden", "This proposal belongs to another local identity.")
        return proposal

    def state(identity):
        path = root / identity / "state.json"
        require(not path.is_symlink(), "unsafe_home", "Submission state cannot be a symbolic link.")
        return decode(path.read_bytes()) if path.exists() else {"state": "submitted"}

    def view(identity):
        proposal = load(identity)
        current = state(identity)
        cli = shlex.join(["dovetail", "--home", str(service.store.home), "--identity", proposal["actor"]])
        actions = [{"tool": "library.prepare", "arguments": {"submission": identity},
                    "command": f"{cli} library prepare {identity}"}] if current["state"] == "submitted" else [
            {"tool": "library.export", "arguments": {"submission": identity, "artifact": "patch"},
             "command": f"{cli} library export {identity} --artifact patch"},
            {"tool": "tools.describe", "arguments": {"tool": "library.publish"},
             "command": f"{cli} tools describe library.publish"}]
        return {"submission": identity, **current, "entry": proposal["entry"],
                "base_commit": proposal["base_commit"], "files": sorted(proposal["files"]),
                "rationale": proposal["rationale"], "required_checks": CHECKS, "boundary": BOUNDARY,
                "verification": "not_run", "next_actions": actions}

    def export(args):
        proposal = load(args.submission)
        if args.artifact == "patch":
            require(state(args.submission)["state"] != "submitted", "submission_not_prepared", "Prepare the proposal before exporting its patch.")
            path = root / args.submission / "proposal.patch"
            require(not path.is_symlink(), "unsafe_home", "Proposal patch cannot be a symbolic link.")
            content = path.read_text()
        else:
            content = json.dumps(proposal, indent=2, ensure_ascii=False) + "\n"
        end = min(len(content), args.offset + args.limit)
        return {"submission": args.submission, "artifact": args.artifact, "content": content[args.offset:end],
                "offset": args.offset, "next_offset": end, "total_characters": len(content), "complete": end == len(content)}

    def submit(args):
        actor = local()
        require(len(canonical(args.model_dump())) <= 2_097_152, "input_limit", "A library proposal may contain at most 2 MiB.")
        value = Entry.model_validate(args.entry)
        require(value.lean and value.boundary.strip(), "submission_invalid", "State exact Lean references and the claim's boundary.")
        require(not value.review.human_reviewed and not value.review.reviewers and value.check.status == "unchecked"
                and not value.historical_checks, "submission_invalid", "New submissions cannot claim reviews or verification receipts.")
        require(value.template is None or not value.template.get("validated"), "submission_invalid", "A template cannot claim instance validation.")
        catalog = LibraryStore(service.repository).load()
        require(value.id not in catalog, "entry_exists", "Use a reviewed update PR for an existing entry.")
        require(set(value.related) <= set(catalog), "submission_invalid", "Related entries must already exist in the library.")
        base = command(service.repository, "git", "rev-parse", "HEAD")
        tracked = set(command(service.repository, "git", "ls-tree", "-r", "--name-only", base).splitlines())
        for path, text in args.files.items():
            require(bool(NEW_SOURCE.fullmatch(path)) and path not in tracked, "submission_path_invalid",
                    "Contributions may add new Dovetail modules, protocol manifests and regression tests only.", path=path)
            require("\x00" not in text and len(text.encode()) <= 262144, "input_limit", "A source file must be text of at most 256 KiB.")
            if path.startswith("protocols/"):
                manifest = decode(text)
                require(isinstance(manifest, dict) and manifest.get("schema") == "dovetail-verification-v1",
                        "submission_invalid", "Protocol manifests must use dovetail-verification-v1.")
        require(value.rel_path not in tracked, "entry_exists", "The proposed catalog path already exists.")
        for ref in value.lean:
            require(ref.module in tracked or ref.module in args.files, "submission_invalid", "A referenced module must exist or accompany the proposal.", module=ref.module)
        value.source = "dovetail"
        entry = value.model_dump(mode="json")
        entry["check"] = {"status": "unchecked"}
        entry["review"] = {"human_reviewed": False, "reviewers": []}
        proposal = {"schema_version": "dovetail-library-submission-v1", "actor": actor,
                    "base_commit": base, "entry": entry, "files": args.files, "rationale": args.rationale}
        identity = digest(proposal)
        with locked(root):
            directory = root / identity
            with locked(directory):
                atomic_write(directory / "proposal.json", canonical(proposal))
        return view(identity)

    def prepare(args):
        proposal = load(args.submission)
        directory = root / args.submission
        with locked(directory):
            previous = state(args.submission)
            if previous["state"] != "submitted":
                return view(args.submission)
            tree = directory / "worktree"
            branch = "dovetail/library-" + proposal["entry"]["id"] + "-" + args.submission[:12]
            require(not tree.exists() and not tree.is_symlink(), "submission_prepare_interrupted",
                    "An interrupted preparation worktree remains. Inspect it before preparing a new proposal.", path=str(tree))
            command(service.repository, "git", "worktree", "add", "--detach", str(tree), proposal["base_commit"])
            value = Entry.model_validate(proposal["entry"])
            files = {**proposal["files"], value.rel_path: json.dumps(proposal["entry"], indent=2, ensure_ascii=False) + "\n"}
            for path, text in files.items():
                target = tree / path
                require(not target.exists() and not target.is_symlink(), "submission_path_invalid", "Contribution cannot overwrite a file.")
                for parent in target.parents:
                    if parent == tree:
                        break
                    require(not parent.is_symlink(), "submission_path_invalid", "Contribution paths cannot traverse symbolic links.")
                atomic_write(target, text.encode(), 0o644)
            modules = sorted(path.removesuffix(".lean").replace("/", ".") for path in files if path.endswith(".lean"))
            if modules:
                umbrella = tree / "Dovetail.lean"
                atomic_write(umbrella, (umbrella.read_text().rstrip() + "\n" + "".join("import " + module + "\n" for module in modules)).encode(), 0o644)
            command(tree, sys.executable, "scripts/library.py")
            command(tree, "git", "add", "--", *sorted(files), "Dovetail.lean", "docs/LIBRARY.md", "tests/LibraryReferences.lean")
            paths = command(tree, "git", "ls-files", "-z").split("\0")
            excluded = {"source-manifest.sha256", "review/build-output.txt", "review/audit-output.txt", "review/catalog-output.txt", "review/protocol-output.json"}
            inventory = "".join(f"{hashlib.sha256((tree / path).read_bytes()).hexdigest()}  {path}\n" for path in sorted(set(paths) - excluded - {""}))
            atomic_write(tree / "source-manifest.sha256", inventory.encode(), 0o644)
            command(tree, "git", "add", "--", "source-manifest.sha256")
            command(tree, "git", "-c", "core.hooksPath=/dev/null", "commit", "-m", "feat(library): propose " + value.id)
            commit = command(tree, "git", "rev-parse", "HEAD")
            command(tree, "git", "branch", branch, commit)
            patch = command(tree, "git", "format-patch", "-1", "--stdout", "--no-signature") + "\n"
            atomic_write(directory / "proposal.patch", patch.encode())
            body = f"Propose **{value.title}**.\n\n{proposal['rationale']}\n\nClaim: {value.meaning}\n\nBoundary: {value.boundary}\n\nSubmission: `{args.submission}`\nBase: `{proposal['base_commit']}`\n\nValidation has not run. Before acceptance:\n" + "".join(f"- [ ] {check}\n" for check in CHECKS) + "\n" + BOUNDARY + "\n"
            atomic_write(directory / "pr-body.md", body.encode())
            atomic_write(directory / "state.json", canonical({"state": "prepared", "branch": branch,
                "commit": commit, "worktree": str(tree), "patch": str(directory / "proposal.patch")}))
        return view(args.submission)

    def publish(args):
        proposal = load(args.submission)
        directory = root / args.submission
        with locked(directory):
            current = state(args.submission)
            require(current["state"] in {"prepared", "published"}, "submission_not_prepared", "Call library.prepare and inspect the patch before publishing.")
            require(current["commit"] == args.expected_commit, "submission_changed", "Publication must name the inspected preparation commit.")
            remotes = command(service.repository, "git", "remote", "get-url", "--push", "--all", args.remote).splitlines()
            require(len(remotes) == 1, "repository_mismatch", "Publication requires exactly one push destination.")
            remote = remotes[0]
            match = re.fullmatch(r"(?:https://github.com/|git@github.com:)([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?", remote)
            require(match is not None and match[1].casefold() == args.expected_repository.casefold(), "repository_mismatch", "The push remote must match the explicitly selected GitHub repository.")
            require(command(service.repository, "git", "rev-parse", current["branch"]) == current["commit"],
                    "submission_changed", "The prepared branch changed; inspect it and create a fresh proposal.")
            existing = decode(command(service.repository, "gh", "pr", "list", "--repo", args.expected_repository,
                "--head", current["branch"], "--base", args.base, "--state", "all", "--json", "url,state"))
            if existing:
                url = existing[0]["url"]
            else:
                command(service.repository, "git", "push", args.remote, current["commit"] + ":refs/heads/" + current["branch"])
                url = command(service.repository, "gh", "pr", "create", "--draft", "--repo", args.expected_repository,
                    "--head", current["branch"], "--base", args.base, "--title", "feat(library): propose " + proposal["entry"]["id"],
                    "--body-file", str(directory / "pr-body.md"))
            atomic_write(directory / "state.json", canonical({**current, "state": "published", "url": url}))
        return view(args.submission)

    def listing(_args):
        actor = local()
        entries = []
        for path in sorted(root.glob("*/proposal.json")):
            if not path.is_symlink() and decode(path.read_bytes()).get("actor") == actor:
                entries.append(view(path.parent.name))
        return {"submissions": entries}

    class Empty(Contract):
        pass

    for name, arguments, handler, summary, read_only in (
        ("library.submit", SubmitArgs, submit, "Submit an immutable, unchecked library proposal with new Lean modules, manifests and tests. No code runs or publication occurs.", False),
        ("library.submission", SubmissionArgs, lambda args: view(args.submission), "Inspect a local submission and its review requirements.", True),
        ("library.submissions", Empty, listing, "List this identity's local library submissions.", True),
        ("library.export", ExportArgs, export, "Read a proposal or prepared Git patch in character-offset chunks for review through Dovetail.", True),
        ("library.prepare", SubmissionArgs, prepare, "Prepare a local review commit and patch in an isolated worktree, regenerating catalog and inventory. Does not run proofs or push.", False),
        ("library.publish", PublishArgs, publish, "Explicitly push the prepared proposal branch and open a draft GitHub PR in the named repository. Never merges or marks it reviewed.", False),
    ):
        service.register(name, arguments, handler, summary, read_only)
