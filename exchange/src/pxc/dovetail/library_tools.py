"""Read the repository's authoritative catalog without inventing review or deployment status."""
from __future__ import annotations

from typing import Any, Literal

from pydantic import Field

from pxc.library.store import LibraryStore

from .encoding import digest
from .errors import require
from .models import Contract, Name, Participant
from .profiles import profile_named

RUNTIME_ENTRIES = {"certified-public-ballot": "voting-unanimous-v1",
                   "ethereum-unanimous-ballot": "ethereum-ballot-v1",
                   "private-field-projection": "data-access-v1"}


class SearchArgs(Contract):
    query: str = Field(default="", max_length=500)
    kind: Literal["property", "proof", "primitive", "template"] | None = None
    limit: int = Field(default=20, ge=1, le=100)


class ShowArgs(Contract):
    entry: str = Field(pattern=r"^[a-z0-9]+(?:-[a-z0-9]+)*$", max_length=80)


class InstantiateArgs(ShowArgs):
    project: Name
    goal: str = Field(min_length=1, max_length=12000)
    participants: list[Participant] = Field(min_length=1, max_length=32)
    parameters: dict[str, Any] = Field(default_factory=dict)
    accepted_assumptions: list[str] = Field(default_factory=list)


def install(service):
    catalog = LibraryStore(service.repository)

    def entry(identity):
        value = catalog.get(identity)
        require(value is not None, "library_entry_missing", "No entry with that identifier exists in the installed library.")
        return value

    def view(value):
        profile = RUNTIME_ENTRIES.get(value.id)
        result = value.model_dump(mode="json")
        return {"entry": result, "entry_digest": digest(result), "runtime_profile": profile,
                "readiness": {"human_reviewed": value.review.human_reviewed and bool(value.review.reviewers),
                              "reviewers": [review.name for review in value.review.reviewers],
                              "historical_machine_check": "recorded-unverified" if value.historical_checks else value.check.status,
                              "historical_check_count": len(value.historical_checks), "current_local_verification": "not_run",
                              "deployment": "requires-project-verification" if profile else "no-installed-runtime"},
                "next_actions": [{"tool": "profiles.show", "arguments": {"profile": profile}}] if profile else [],
                "boundary": "Catalog membership and historical checks do not establish a new project's correctness. Human review is separately recorded."}

    def search(args):
        terms = args.query.casefold().split()
        entries = []
        for value in catalog.load().values():
            text = " ".join([value.id, value.title, value.meaning, *value.tags]).casefold()
            if (args.kind is None or args.kind == value.kind) and all(term in text for term in terms):
                entries.append(view(value))
        return {"entries": entries[:args.limit], "total": len(entries), "authority": "library/entries"}

    def instantiate(args):
        from .service import CreateProjectArgs

        value = entry(args.entry)
        profile = RUNTIME_ENTRIES.get(value.id)
        require(profile is not None, "runtime_unavailable", "This entry is research material or a legacy template without an installed deployment profile.",
                entry=value.id, references=[ref.model_dump() for ref in value.lean])
        profile_named(profile)
        return service.project_create(CreateProjectArgs(project=args.project, goal=args.goal, profile=profile,
            participants=args.participants, parameters=args.parameters, accepted_assumptions=args.accepted_assumptions))

    for name, arguments, handler, summary, read_only in (
        ("library.search", SearchArgs, search, "Search the authoritative library and distinguish human review, historical checks and runtime availability.", True),
        ("library.show", ShowArgs, lambda args: view(entry(args.entry)), "Read exact library meaning, Lean references, boundaries and provenance.", True),
        ("library.instantiate", InstantiateArgs, instantiate, "Create a project from an installed library runtime without inheriting verification or approvals.", False),
    ):
        service.register(name, arguments, handler, summary, read_only)
