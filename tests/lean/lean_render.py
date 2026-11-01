"""Instantiate lean-owned catalog entries for tests, through the library's renderer (which also
validates the entry)."""
from __future__ import annotations

from pxc.library.catalog import CatalogEntry
from pxc.library.render import instantiate


def instantiate_models(entry: dict, params: dict, client: str, neg_id: str, version: int = 1,
                       provider: str = "bob", round_: int = 1) -> dict:
    """{spec_source: SpecSource, spec_source_sha256, package: Package, package_sha256}."""
    inst = instantiate(CatalogEntry.model_validate(entry), params, client, neg_id, version, provider, round_)
    return {"spec_source": inst.spec_source, "spec_source_sha256": inst.spec_source_sha256,
            "package": inst.package, "package_sha256": inst.package_sha256}
