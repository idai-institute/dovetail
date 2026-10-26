"""Library MCP server (`/library/mcp`): text only, no auth, no subprocesses.

Gateways should not trust the network answer of `library_instantiate`; they import
`trusted_package_sha256` (or `verify_library_trust`) and recompute digests from their own copy
of the catalog.
"""
from __future__ import annotations

from pathlib import Path
from typing import Any

from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
from mcp.types import ToolAnnotations

from pxc.core.digest import digest
from pxc.core.models import SpecSource

from .catalog import CatalogEntry, load_catalog
from .properties import properties
from .render import DEFAULT_LIBRARY_ID, Instantiation, RenderError, instantiate

READ_ONLY = ToolAnnotations(read_only_hint=True, idempotent_hint=True, open_world_hint=False)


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
    except ValueError:  # includes RenderError
        return False
    return (result.spec_source_sha256 == digest(spec_source)
            and result.package_sha256 is not None and result.package_sha256 == package_sha256)


def build_server(catalog_dir: Path, library_id: str = DEFAULT_LIBRARY_ID) -> MCPServer:
    catalog = load_catalog(catalog_dir)
    server = MCPServer(library_id, instructions=(
        "Trusted catalog of Dovetail-verifiable protocol specs and reference packages. "
        "Search, read an entry, then instantiate it for a negotiation's placement."))

    def entry_of(entry_id: str) -> CatalogEntry:
        try:
            return catalog[entry_id]
        except KeyError:
            raise ToolError(f"unknown entry {entry_id!r}") from None

    @server.tool(annotations=READ_ONLY)
    async def library_info() -> dict[str, Any]:
        """The library id and its entries."""
        return {"library_id": library_id, "entries": len(catalog), "entry_ids": sorted(catalog),
                "families": sorted({e.family for e in catalog.values()})}

    @server.tool(annotations=READ_ONLY)
    async def library_search(query: str = "", family: str = "") -> dict[str, Any]:
        """Entries whose id, title, English or properties contain every word of `query`,
        optionally restricted to one family (e.g. "auction", "data-access")."""
        terms = query.lower().split()
        found = []
        for entry in catalog.values():
            if family and entry.family != family:
                continue
            text = " ".join([entry.entry_id, entry.title, entry.english, entry.family,
                             *entry.properties]).lower()
            if all(term in text for term in terms):
                found.append(entry.summary())
        return {"entries": found}

    @server.tool(annotations=READ_ONLY)
    async def library_get(entry_id: str) -> dict[str, Any]:
        """The full entry: params JSON schema, spec and reference templates, properties."""
        return entry_of(entry_id).model_dump(mode="json")

    @server.tool(annotations=READ_ONLY)
    async def library_properties(family: str = "") -> dict[str, Any]:
        """Dovetail property vocabulary: name, Lean name, module, meaning, quantifier scope."""
        return {"properties": [p.model_dump(mode="json") for p in properties(family)]}

    @server.tool(annotations=READ_ONLY)
    async def library_instantiate(entry_id: str, params: dict[str, Any], client: str, neg_id: str,
                                  spec_version: int = 1, provider: str | None = None,
                                  round: int | None = None) -> dict[str, Any]:
        """Render the entry for a negotiation. The spec goes to the client's Requests area; the
        reference package (only with provider and round) to the provider's Candidates area."""
        try:
            result: Instantiation = instantiate(entry_of(entry_id), params, client, neg_id,
                                                spec_version, provider, round, library_id)
        except ValueError as error:
            raise ToolError(str(error)) from None
        return result.model_dump(mode="json")

    return server
