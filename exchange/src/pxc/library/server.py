"""Library MCP server (`/library/mcp`): reading is open, `library_submit` needs a bearer token
unless the library was started with `open_agent` (`pxc library serve --open-submissions`).

Gateways should not trust the network answer of `library_instantiate`; they import
`trusted_package_sha256` (or `verify_library_trust`) and recompute digests from their own copy
of the catalog.

There is deliberately no review tool here: agents must not mark their own work human reviewed.
Reviews go through `pxc library review` or the admin-token REST endpoint.
"""
from __future__ import annotations

import asyncio
from pathlib import Path
from typing import TYPE_CHECKING, Any

from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
from mcp.types import ToolAnnotations

from pxc.core.auth import current_agent, require_agent
from pxc.core.digest import digest
from pxc.core.models import SpecSource

from .catalog import CatalogEntry
from .properties import properties
from .render import DEFAULT_LIBRARY_ID, Instantiation, RenderError, instantiate

if TYPE_CHECKING:
    from .service import Library

READ_ONLY = ToolAnnotations(read_only_hint=True, idempotent_hint=True, open_world_hint=False)
WRITE = ToolAnnotations(read_only_hint=False, idempotent_hint=False, open_world_hint=False)


def trusted_package_sha256(entry: CatalogEntry, params: dict[str, Any] | None, client: str,
                           neg_id: str, spec_version: int, provider: str, round: int,
                           library_id: str = DEFAULT_LIBRARY_ID) -> str:
    """Digest of the reference package the library vouches for at this placement (trust rule)."""
    result = instantiate(entry, params, client, neg_id, spec_version, provider, round, library_id)
    if result.package_sha256 is None:
        raise RenderError(f"{entry.entry_id} has no reference package")
    return result.package_sha256


def verify_library_trust(entry: CatalogEntry, spec_source: SpecSource, package_sha256: str, *,
                         client: str, neg_id: str, spec_version: int, provider: str, round: int,
                         library_id: str = DEFAULT_LIBRARY_ID) -> bool:
    """True iff `spec_source` is exactly this entry's instantiation (by the recorded params) and
    `package_sha256` is the vouched reference package for the same placement."""
    ref = spec_source.library
    if ref is None or ref.library_id != library_id or ref.entry_id != entry.entry_id:
        return False
    try:
        result = instantiate(entry, ref.params, client, neg_id, spec_version, provider, round,
                             library_id)
    except ValueError:
        return False
    return (result.spec_source_sha256 == digest(spec_source)
            and result.package_sha256 is not None and result.package_sha256 == package_sha256)


def build_server(catalog_dir: Path | None = None, library_id: str = DEFAULT_LIBRARY_ID, *,
                 library: Library | None = None) -> MCPServer:
    """The library MCP server over `library` (a `pxc.library.service.Library`). With only
    `catalog_dir`, it serves the request templates of that catalog, read only (the old behaviour)."""
    from .service import Library, LibraryError
    from .submissions import SubmissionError

    if library is None:
        library = Library(None, catalog_dir=catalog_dir, library_id=library_id)
        library.catalog()
    lib = library
    server = MCPServer(lib.library_id, instructions=(
        "Dovetail library: properties, proofs, primitives (from Dovetail's ranked doc) and request "
        "templates with reference packages. Search, read an entry, instantiate a template for a "
        "negotiation's placement. Entries are machine-checked at most unless `human_reviewed` is true. "
        "Agents may propose new entries with library_submit (bearer token)."))

    def template_of(entry_id: str) -> CatalogEntry:
        catalog = lib.catalog()
        if entry_id in catalog:
            return catalog[entry_id]
        entry = lib.get(entry_id)
        if entry is not None and entry.catalog_entry is not None:
            return entry.catalog_entry
        raise ToolError(f"unknown entry {entry_id!r}")

    @server.tool(annotations=READ_ONLY)
    async def library_info() -> dict[str, Any]:
        """The library id, its request templates, and counts of every entry kind and status."""
        return lib.info()

    @server.tool(annotations=READ_ONLY)
    async def library_search(query: str = "", family: str = "", kind: str = "", tags: list[str] | None = None,
                             reviewed: bool | None = None, checked: str = "", limit: int = 50) -> dict[str, Any]:
        """Ranked search over every entry (properties, proofs, primitives, templates) by title, meaning,
        boundary, Lean names and tags; every query word must match. Filters: `kind`
        (property|proof|primitive|template), `family` (template family or tag, e.g. "auction"),
        `tags`, `reviewed` (human review), `checked` (unchecked|machine-checked|failed).
        Each hit has `status_label`; anything not human reviewed is labelled so."""
        try:
            found = lib.search(query, kind=kind, family=family, tags=tags or None, reviewed=reviewed,
                               checked=checked, limit=max(1, min(limit, 200)))
        except LibraryError as error:
            raise ToolError(str(error)) from None
        return {"entries": found}

    @server.tool(annotations=READ_ONLY)
    async def library_get(entry_id: str) -> dict[str, Any]:
        """One entry. A template id in `family/name` form returns the catalog template (params JSON
        schema, spec and reference templates); any other id returns the library entry with its
        meaning, Lean names, boundary, machine-check record and human-review status."""
        catalog = lib.catalog()
        if entry_id in catalog:
            return catalog[entry_id].model_dump(mode="json")
        entry = lib.get(entry_id)
        if entry is None:
            raise ToolError(f"unknown entry {entry_id!r}")
        return entry.view()

    @server.tool(annotations=READ_ONLY)
    async def library_properties(family: str = "") -> dict[str, Any]:
        """Dovetail property vocabulary (name, Lean name, module, meaning, quantifier scope) plus the
        library's `property` entries."""
        entries = lib.search("", kind="property")
        return {"properties": [p.model_dump(mode="json") for p in properties(family)],
                "entries": entries}

    @server.tool(annotations=READ_ONLY)
    async def library_instantiate(entry_id: str, params: dict[str, Any], client: str, neg_id: str,
                                  spec_version: int = 1, provider: str | None = None,
                                  round: int | None = None) -> dict[str, Any]:
        """Render a template for a negotiation. The spec goes to the client's Requests area; the
        reference package (only with provider and round) to the provider's Candidates area."""
        try:
            result: Instantiation = instantiate(template_of(entry_id), params, client, neg_id,
                                                spec_version, provider, round, lib.library_id)
        except ValueError as error:
            raise ToolError(str(error)) from None
        return result.model_dump(mode="json")

    @server.tool(annotations=WRITE)
    async def library_submit(entry: dict[str, Any], lean_text: str | None = None) -> dict[str, Any]:
        """Propose a new entry (kind property|proof|primitive) in the ranked-doc style: `id` (slug),
        `kind`, `title`, `meaning` (markdown, TeX allowed), `lean` ([{name, module, kind}]), `boundary`
        (required for proofs), `tags`, `related`, optional `rank`. Either give `lean_text`, a new
        module for `Dovetail/Library/<PascalId>.lean` whose declarations live in namespace
        `Dovetail.Library.<PascalId>`, or document existing Dovetail declarations without Lean text.
        Returns at once with a submission id; a Lean machine check runs in the background and, if it
        passes, the entry is committed as machine-checked only (not human reviewed). Poll with
        library_submission."""
        agent = current_agent.get() or lib.open_agent or require_agent()
        try:
            submission = await asyncio.to_thread(lib.submit, agent, entry, lean_text)
        except (SubmissionError, LibraryError) as error:
            raise ToolError(str(error)) from None
        return submission.view()

    @server.tool(annotations=READ_ONLY)
    async def library_submission(submission_id: str) -> dict[str, Any]:
        """Status of a submission: queued | checking | committed (machine-checked, not human
        reviewed) | rejected (with the Lean diagnostics in `error`)."""
        if not lib.writable:
            raise ToolError("this library does not accept submissions")
        submission = lib.submission(submission_id)
        if submission is None:
            raise ToolError(f"unknown submission {submission_id!r}")
        return submission.view()

    return server
