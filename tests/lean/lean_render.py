"""Instantiate lean-owned catalog entries for tests.

Uses the library area's renderer (`pxc.library.render.instantiate`, which also validates the
entry) when it is importable, else a tiny local renderer with the same placeholder rules
(CONTRACTS.md: placement names, `@@param.x@@` as a Lean literal)."""
from __future__ import annotations

import json
import re
from typing import Any

from pxc.core.digest import digest
from pxc.core.lean_api import candidate_module, module_path, neg_token, relative_dir, spec_module
from pxc.core.models import LibraryRef, Package, SpecSource

PLACEHOLDER = re.compile(r"@@([A-Za-z0-9_.]+)@@")


def lean_literal(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value) if value >= 0 else f"({value})"
    if isinstance(value, str):
        escaped = value.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
        return f'"{escaped}"'
    if isinstance(value, list):
        return "[" + ", ".join(lean_literal(item) for item in value) + "]"
    return lean_literal(json.dumps(value, sort_keys=True, separators=(",", ":")))


def _local(entry: dict, params: dict, client: str, neg_id: str, version: int, provider: str,
           round_: int) -> dict:
    spec = spec_module(client, neg_id, version)
    cand = candidate_module(provider, neg_id, round_)
    values = {"client": client, "provider": provider, "neg": neg_token(neg_id), "version": str(version),
              "round": str(round_), "spec_module": spec, "spec_path": module_path(spec),
              "candidate_module": cand, "candidate_path": module_path(cand),
              "candidate_dir": relative_dir(provider, "Candidates")}

    def render(text: str) -> str:
        def sub(match: re.Match) -> str:
            name = match.group(1)
            if name in values:
                return values[name]
            if name.startswith("param."):
                return lean_literal(params[name.removeprefix("param.")])
            if name.startswith("param_json."):
                return lean_literal(json.dumps(params[name.removeprefix("param_json.")], sort_keys=True))
            raise KeyError(name)
        return PLACEHOLDER.sub(sub, text)

    def deep(value: Any) -> Any:
        if isinstance(value, str):
            return render(value)
        if isinstance(value, list):
            return [deep(v) for v in value]
        if isinstance(value, dict):
            return {k: deep(v) for k, v in value.items()}
        return value

    ref = LibraryRef(library_id="pxc-library", entry_id=entry["entry_id"], params=params)
    source = SpecSource(module=render(entry["spec"]["module"]), declaration=render(entry["spec"]["declaration"]),
                        files={render(k): render(v) for k, v in entry["spec"]["files"].items()}, library=ref)
    r = entry["reference"]
    package = Package(files={render(k): render(v) for k, v in r["files"].items()}, manifest=deep(r["manifest"]),
                      entrypoint=render(r["entrypoint"]), io=r["io"], library=ref)
    return {"spec_source": source, "spec_source_sha256": digest(source), "package": package,
            "package_sha256": digest(package)}


def instantiate_models(entry: dict, params: dict, client: str, neg_id: str, version: int = 1,
                       provider: str = "bob", round_: int = 1) -> dict:
    """{spec_source: SpecSource, spec_source_sha256, package: Package, package_sha256}."""
    try:
        from pxc.library.catalog import CatalogEntry
        from pxc.library.render import instantiate
    except ImportError:
        return _local(entry, params, client, neg_id, version, provider, round_)
    inst = instantiate(CatalogEntry.model_validate(entry), params, client, neg_id, version, provider, round_)
    return {"spec_source": inst.spec_source, "spec_source_sha256": inst.spec_source_sha256,
            "package": inst.package, "package_sha256": inst.package_sha256}


def instantiate_entry(entry: dict, params: dict, client: str, neg_id: str, version: int = 1,
                      provider: str = "bob", round_: int = 1) -> dict:
    """JSON view of `instantiate_models`, cross-checked against the local renderer."""
    models = instantiate_models(entry, params, client, neg_id, version, provider, round_)
    local = _local(entry, params, client, neg_id, version, provider, round_)
    assert models["package"].files == local["package"].files
    assert models["spec_source"].files == local["spec_source"].files
    return {"spec_source": models["spec_source"].model_dump(mode="json"),
            "package": models["package"].model_dump(mode="json")}
