"""Catalog entries (`library/catalog/<family>-<name>.json`, one per file) and their validation.

The JSON format is the one in CONTRACTS.md ("Catalog entry format"). Loading checks everything
that can be checked without Lean: ids and file names, known placeholders, the params schema,
and the placement of every rendered file. Whether the Lean compiles is recorded in `validated`.
"""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Literal

from pydantic import Field, ValidationError, model_validator

from pxc.core.lean_api import module_path, relative_dir
from pxc.core.models import Model, PackageIO

from .render import (
    PARAM_PREFIXES,
    PLACEMENT_NAMES,
    SPEC_PLACEMENT_NAMES,
    RenderError,
    check_area,
    check_schema,
    placeholders,
    placement,
    render_text,
)

ENTRY_ID = re.compile(r"^([a-z][a-z0-9]*(?:-[a-z0-9]+)*)/([a-z0-9]+(?:-[a-z0-9]+)*)$")
MANIFEST_KEYS = ("schema", "module", "bundle", "certificate")
SPEC_IMPORT = re.compile(r"^import @@spec_module@@[ \t]*$", re.MULTILINE)
SAMPLE = placement("client", "ng_000000000000", 1, "provider", 1)  # for load-time path checks


class CatalogError(ValueError):
    pass


class SpecTemplate(Model):
    files: dict[str, str]
    module: str
    declaration: str | None = None  # required for kind "request"


class ReferenceTemplate(Model):
    files: dict[str, str] = Field(default_factory=dict)
    manifest: dict[str, Any]
    entrypoint: str | None = None
    io: PackageIO | None = None


class CatalogEntry(Model):
    entry_id: str  # "<family>/<name>"
    kind: Literal["request", "certified"]
    title: str
    family: str
    english: str
    properties: list[str] = Field(default_factory=list)  # Lean names, see `properties.py`
    cost: str  # expected verification cost: "seconds", "minutes" or "hours"
    validated: bool = False
    params_schema: dict[str, Any] = Field(default_factory=lambda: {"type": "object", "properties": {}})
    spec: SpecTemplate
    reference: ReferenceTemplate | None = None

    @property
    def file_stem(self) -> str:
        return self.entry_id.replace("/", "-")

    @model_validator(mode="after")
    def _check(self) -> CatalogEntry:
        try:
            check_entry(self)
        except RenderError as error:
            raise ValueError(str(error)) from None
        return self

    def summary(self) -> dict[str, Any]:
        return {"entry_id": self.entry_id, "kind": self.kind, "title": self.title,
                "family": self.family, "english": self.english, "properties": self.properties,
                "has_reference": self.reference is not None, "cost": self.cost,
                "validated": self.validated}


def _strings(value: Any) -> list[str]:
    if isinstance(value, str):
        return [value]
    if isinstance(value, list):
        return [s for item in value for s in _strings(item)]
    if isinstance(value, dict):
        return [s for item in value.values() for s in _strings(item)]
    return []


def _check_names(texts: list[str], allowed: frozenset[str], params: set[str], where: str,
                 allow_params: bool = True) -> None:
    for text in texts:
        for name in placeholders(text):
            if name.startswith(PARAM_PREFIXES):
                key = name.split(".", 1)[1]
                if not allow_params:
                    raise RenderError(f"{where}: params may not appear in paths or module names")
                if key not in params:
                    raise RenderError(f"{where}: @@{name}@@ names an undeclared or optional param")
            elif name not in allowed:
                raise RenderError(f"{where}: unknown placeholder @@{name}@@")


def _rendered_paths(files: dict[str, str], values: dict[str, str]) -> dict[str, str]:
    rendered = {render_text(path, values, {}): "" for path in files}
    if len(rendered) != len(files):
        raise RenderError("two file templates render to the same path")
    return rendered


def check_entry(entry: CatalogEntry) -> None:
    match = ENTRY_ID.match(entry.entry_id)
    if not match:
        raise RenderError(f"entry_id must look like 'family/name': {entry.entry_id!r}")
    if entry.family != match.group(1):
        raise RenderError(f"family {entry.family!r} does not match entry_id {entry.entry_id!r}")
    for field in ("title", "english", "cost"):
        if not getattr(entry, field).strip():
            raise RenderError(f"{field} must not be empty")
    if not all(isinstance(p, str) and p.strip() for p in entry.properties):
        raise RenderError("properties must be non-empty strings")

    schema = entry.params_schema
    check_schema(schema)
    if schema.get("type") != "object":
        raise RenderError("params_schema must have type 'object'")
    props = schema.get("properties", {})
    usable = {k for k, sub in props.items() if k in schema.get("required", []) or "default" in sub}

    spec = entry.spec
    _check_names(list(spec.files), SPEC_PLACEMENT_NAMES, usable, "spec.files paths", False)
    _check_names([spec.module] + ([spec.declaration] if spec.declaration else []),
                 SPEC_PLACEMENT_NAMES, usable, "spec module", False)
    _check_names(list(spec.files.values()), SPEC_PLACEMENT_NAMES, usable, "spec.files")
    if entry.kind == "request" and not (spec.declaration or "").strip():
        raise RenderError("request entries need spec.declaration")

    values = SAMPLE
    spec_values = {k: v for k, v in values.items() if k in SPEC_PLACEMENT_NAMES}
    files = _rendered_paths(spec.files, spec_values)
    check_area(files, relative_dir(values["client"], "Requests"))
    module = render_text(spec.module, spec_values, {})
    if module != values["spec_module"] or module_path(module) not in files:
        raise RenderError("spec.module must be @@spec_module@@ with its file at @@spec_path@@")
    if spec.declaration and not render_text(spec.declaration, spec_values, {}).startswith(module + "."):
        raise RenderError("spec.declaration must be a declaration of spec.module")

    reference = entry.reference
    if reference is None:
        if entry.kind == "certified":
            raise RenderError("certified entries need a reference manifest")
        return
    if not all(isinstance(reference.manifest.get(k), str) for k in MANIFEST_KEYS):
        raise RenderError(f"reference.manifest needs string fields {list(MANIFEST_KEYS)}")
    structural = list(reference.files) + ([reference.entrypoint] if reference.entrypoint else []) + [
        reference.manifest[k] for k in ("module", "bundle", "certificate")]
    _check_names(structural, PLACEMENT_NAMES, usable, "reference paths and names", False)
    _check_names(list(reference.files.values()) + _strings(reference.manifest), PLACEMENT_NAMES,
                 usable, "reference")
    files = _rendered_paths(reference.files, values)
    check_area(files, values["candidate_dir"])
    if reference.entrypoint and render_text(reference.entrypoint, values, {}) not in files:
        raise RenderError("reference.entrypoint must be one of reference.files")
    if entry.kind == "request":
        if render_text(reference.manifest["module"], values, {}) != values["candidate_module"] \
                or values["candidate_path"] not in files:
            raise RenderError("a request reference must define @@candidate_module@@ at @@candidate_path@@")
        if not any(SPEC_IMPORT.search(text) for text in reference.files.values()):
            raise RenderError("a reference file must `import @@spec_module@@` (check-request requires it)")


def load_entry(path: Path) -> CatalogEntry:
    try:
        entry = CatalogEntry.model_validate(json.loads(path.read_text()))
    except ValidationError as error:
        detail = "; ".join(f"{'.'.join(map(str, e['loc'])) or 'entry'}: {e['msg']}"
                           for e in error.errors())
        raise CatalogError(f"{path.name}: {detail}") from None
    except (OSError, json.JSONDecodeError) as error:
        raise CatalogError(f"{path.name}: {error}") from None
    if path.stem != entry.file_stem:
        raise CatalogError(f"{path.name}: file must be named {entry.file_stem}.json")
    return entry


def load_catalog(directory: str | Path) -> dict[str, CatalogEntry]:
    """Load and validate every `*.json` entry, keyed by entry id, in file-name order."""
    directory = Path(directory)
    if not directory.is_dir():
        raise CatalogError(f"catalog directory {directory} does not exist")
    entries: dict[str, CatalogEntry] = {}
    for path in sorted(directory.glob("*.json")):
        entry = load_entry(path)
        if entry.entry_id in entries:
            raise CatalogError(f"{path.name}: duplicate entry_id {entry.entry_id!r}")
        entries[entry.entry_id] = entry
    return entries
