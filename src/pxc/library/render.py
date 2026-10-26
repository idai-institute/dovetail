"""Template rendering, parameter validation and deterministic instantiation of catalog entries.

Placeholders are `@@name@@` (Lean uses `{}` itself). Placement names come from
`core.lean_api`; `@@param.x@@` renders a param as a Lean literal and `@@param_json.x@@` as a
Lean string literal holding its canonical JSON. Rendering is one pass, so text inside a param
value is never re-expanded.
"""
from __future__ import annotations

import copy
import json
import math
import re
from collections.abc import Callable
from functools import partial
from typing import TYPE_CHECKING, Any

from pxc.core.digest import digest
from pxc.core.lean_api import candidate_module, module_path, neg_token, relative_dir, spec_module
from pxc.core.models import NEG_ID, LibraryRef, Model, Package, SpecSource, check_agent_id

if TYPE_CHECKING:
    from .catalog import CatalogEntry

DEFAULT_LIBRARY_ID = "pxc-library"
PLACEHOLDER = re.compile(r"@@([A-Za-z0-9_.]+)@@")
PLACEMENT_NAMES = frozenset({"client", "provider", "neg", "version", "round", "spec_module",
                             "spec_path", "candidate_module", "candidate_path", "candidate_dir"})
SPEC_PLACEMENT_NAMES = frozenset({"client", "neg", "version", "spec_module", "spec_path"})
PARAM_PREFIXES = ("param.", "param_json.")


class RenderError(ValueError):
    pass


class Instantiation(Model):
    spec_source: SpecSource
    spec_source_sha256: str
    package: Package | None = None
    package_sha256: str | None = None


# --- Lean literals -----------------------------------------------------------------------------

def canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False)


def lean_string(text: str) -> str:
    """A Lean 4 string literal. Escapes `\\`, `"` and every control character."""
    out = []
    for ch in text:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append(f"\\x{ord(ch):02x}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_literal(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value) if value >= 0 else f"({value})"
    if isinstance(value, float):
        if not math.isfinite(value):
            raise RenderError(f"cannot render non-finite number {value!r}")
        return repr(value) if value >= 0 else f"({value!r})"
    if isinstance(value, str):
        return lean_string(value)
    if isinstance(value, list):
        return "[" + ", ".join(lean_literal(item) for item in value) + "]"
    if isinstance(value, dict):
        return json_literal(value)
    raise RenderError(f"cannot render {type(value).__name__} as a Lean literal")


def json_literal(value: Any) -> str:
    return lean_string(canonical_json(value))


# --- placeholders ------------------------------------------------------------------------------

def placeholders(text: str) -> list[str]:
    """Placeholder names in `text`. Raises on a stray `@@` that is not part of a placeholder."""
    names = PLACEHOLDER.findall(text)
    if text.count("@@") != 2 * len(names):
        raise RenderError(f"malformed placeholder in {text[:80]!r}")
    return names


def placement(client: str, neg_id: str, spec_version: int = 1, provider: str | None = None,
              round_: int | None = None) -> dict[str, str]:
    """Placement values. Candidate names appear only when both provider and round are given."""
    check_agent_id(client)
    if not NEG_ID.match(neg_id):
        raise RenderError(f"neg_id must match {NEG_ID.pattern}: {neg_id!r}")
    if isinstance(spec_version, bool) or not isinstance(spec_version, int) or spec_version < 1:
        raise RenderError(f"spec_version must be a positive integer: {spec_version!r}")
    spec = spec_module(client, neg_id, spec_version)
    values = {"client": client, "neg": neg_token(neg_id), "version": str(spec_version),
              "spec_module": spec, "spec_path": module_path(spec)}
    if (provider is None) != (round_ is None):
        raise RenderError("provider and round must be given together")
    if provider is not None and round_ is not None:
        check_agent_id(provider)
        if isinstance(round_, bool) or not isinstance(round_, int) or round_ < 1:
            raise RenderError(f"round must be a positive integer: {round_!r}")
        candidate = candidate_module(provider, neg_id, round_)
        values |= {"provider": provider, "round": str(round_), "candidate_module": candidate,
                   "candidate_path": module_path(candidate),
                   "candidate_dir": relative_dir(provider, "Candidates")}
    return values


def render_text(text: str, values: dict[str, str], params: dict[str, Any]) -> str:
    placeholders(text)

    def substitute(match: re.Match[str]) -> str:
        name = match.group(1)
        if name in values:
            return values[name]
        for prefix, render in (("param.", lean_literal), ("param_json.", json_literal)):
            if name.startswith(prefix):
                key = name.removeprefix(prefix)
                if key not in params:
                    raise RenderError(f"template needs param {key!r}")
                return render(params[key])
        raise RenderError(f"unknown or unavailable placeholder @@{name}@@")

    return PLACEHOLDER.sub(substitute, text)


def render_json(value: Any, render: Callable[[str], str]) -> Any:
    """Render every string value (not key) inside a JSON value."""
    if isinstance(value, str):
        return render(value)
    if isinstance(value, list):
        return [render_json(item, render) for item in value]
    if isinstance(value, dict):
        return {key: render_json(item, render) for key, item in value.items()}
    return value


def render_files(files: dict[str, str], render: Callable[[str], str]) -> dict[str, str]:
    out: dict[str, str] = {}
    for path, text in files.items():
        rendered = render(path)
        if rendered in out:
            raise RenderError(f"two templates render to the same path {rendered!r}")
        out[rendered] = render(text)
    return out


def check_area(files: dict[str, str], root: str) -> None:
    for path in files:
        parts = path.split("/")
        if not path.startswith(root + "/") or ".." in parts or "" in parts or not path.endswith(".lean"):
            raise RenderError(f"{path!r} must be a .lean file under {root}/")


# --- parameter schemas (a small JSON-schema subset) --------------------------------------------

SCHEMA_KEYWORDS = frozenset({"type", "properties", "required", "enum", "items", "minimum",
                             "maximum", "additionalProperties", "minItems", "maxItems",
                             "uniqueItems", "minLength", "maxLength", "pattern", "default",
                             "description", "title", "examples"})
JSON_TYPES: dict[str, Callable[[Any], bool]] = {
    "string": lambda v: isinstance(v, str),
    "integer": lambda v: isinstance(v, int) and not isinstance(v, bool),
    "number": lambda v: isinstance(v, int | float) and not isinstance(v, bool),
    "boolean": lambda v: isinstance(v, bool),
    "array": lambda v: isinstance(v, list),
    "object": lambda v: isinstance(v, dict),
    "null": lambda v: v is None,
}


def check_schema(schema: Any, where: str = "params_schema") -> None:
    """Raise unless `schema` uses only the supported keywords with well-formed values."""
    if not isinstance(schema, dict):
        raise RenderError(f"{where} must be an object")
    unknown = set(schema) - SCHEMA_KEYWORDS
    if unknown:
        raise RenderError(f"{where} uses unsupported keywords {sorted(unknown)}")
    types = schema.get("type")
    if types is not None:
        for name in types if isinstance(types, list) else [types]:
            if name not in JSON_TYPES:
                raise RenderError(f"{where}.type {name!r} is not a JSON type")
    props = schema.get("properties", {})
    if not isinstance(props, dict):
        raise RenderError(f"{where}.properties must be an object")
    for key, sub in props.items():
        check_schema(sub, f"{where}.properties.{key}")
    required = schema.get("required", [])
    if not isinstance(required, list) or not all(isinstance(r, str) and r in props for r in required):
        raise RenderError(f"{where}.required must list declared properties")
    if "items" in schema:
        check_schema(schema["items"], f"{where}.items")
    if "enum" in schema and (not isinstance(schema["enum"], list) or not schema["enum"]):
        raise RenderError(f"{where}.enum must be a non-empty list")
    if not isinstance(schema.get("additionalProperties", True), bool):
        raise RenderError(f"{where}.additionalProperties must be a boolean")
    for key in ("minimum", "maximum"):
        if key in schema and not JSON_TYPES["number"](schema[key]):
            raise RenderError(f"{where}.{key} must be a number")
    for key in ("minItems", "maxItems", "minLength", "maxLength"):
        if key in schema and not (JSON_TYPES["integer"](schema[key]) and schema[key] >= 0):
            raise RenderError(f"{where}.{key} must be a non-negative integer")
    if "pattern" in schema:
        try:
            re.compile(schema["pattern"])
        except (re.error, TypeError) as error:
            raise RenderError(f"{where}.pattern is not a regular expression: {error}") from None
    if "default" in schema:
        errors = schema_errors(schema, schema["default"], f"{where}.default")
        if errors:
            raise RenderError("; ".join(errors))


def schema_errors(schema: dict[str, Any], value: Any, where: str) -> list[str]:
    types = schema.get("type")
    if types is not None:
        names = types if isinstance(types, list) else [types]
        if not any(JSON_TYPES[name](value) for name in names):
            return [f"{where} must be of type {' or '.join(names)}"]
    errors: list[str] = []
    if "enum" in schema and not any(_same(value, option) for option in schema["enum"]):
        errors.append(f"{where} must be one of {schema['enum']}")
    if JSON_TYPES["number"](value):
        if "minimum" in schema and value < schema["minimum"]:
            errors.append(f"{where} must be >= {schema['minimum']}")
        if "maximum" in schema and value > schema["maximum"]:
            errors.append(f"{where} must be <= {schema['maximum']}")
    if isinstance(value, str):
        if "minLength" in schema and len(value) < schema["minLength"]:
            errors.append(f"{where} must have at least {schema['minLength']} characters")
        if "maxLength" in schema and len(value) > schema["maxLength"]:
            errors.append(f"{where} must have at most {schema['maxLength']} characters")
        if "pattern" in schema and not re.search(schema["pattern"], value):
            errors.append(f"{where} must match {schema['pattern']!r}")
    if isinstance(value, list):
        if "minItems" in schema and len(value) < schema["minItems"]:
            errors.append(f"{where} must have at least {schema['minItems']} items")
        if "maxItems" in schema and len(value) > schema["maxItems"]:
            errors.append(f"{where} must have at most {schema['maxItems']} items")
        if schema.get("uniqueItems") and len({canonical_json(v) for v in value}) != len(value):
            errors.append(f"{where} items must be unique")
        if "items" in schema:
            for index, item in enumerate(value):
                errors += schema_errors(schema["items"], item, f"{where}[{index}]")
    if isinstance(value, dict):
        props = schema.get("properties", {})
        errors += [f"{where}.{key} is required" for key in schema.get("required", []) if key not in value]
        for key, item in value.items():
            if key in props:
                errors += schema_errors(props[key], item, f"{where}.{key}")
            elif schema.get("additionalProperties", True) is False:
                errors.append(f"{where}.{key} is not allowed")
    return errors


def _same(a: Any, b: Any) -> bool:
    """JSON equality, where `true` is not `1`."""
    if isinstance(a, bool) or isinstance(b, bool):
        return type(a) is type(b) and a == b
    return a == b


def validate_params(schema: dict[str, Any], params: dict[str, Any] | None) -> dict[str, Any]:
    """Check params against the entry's schema and return them with top-level defaults filled in.

    Unknown top-level params are always refused: they would change digests without meaning."""
    params = {} if params is None else params
    if not isinstance(params, dict):
        raise RenderError("params must be a JSON object")
    try:
        canonical_json(params)
    except (TypeError, ValueError) as error:
        raise RenderError(f"params are not plain JSON: {error}") from None
    props = schema.get("properties", {})
    errors = [f"params.{key} is not a declared parameter" for key in params if key not in props]
    errors += schema_errors(schema, params, "params")
    if errors:
        raise RenderError("; ".join(errors))
    normalized = copy.deepcopy(params)
    for key, sub in props.items():
        if key not in normalized and "default" in sub:
            normalized[key] = copy.deepcopy(sub["default"])
    return {key: normalized[key] for key in sorted(normalized)}


# --- instantiation -----------------------------------------------------------------------------

def instantiate(entry: CatalogEntry, params: dict[str, Any] | None, client: str, neg_id: str,
                spec_version: int = 1, provider: str | None = None, round: int | None = None,
                library_id: str = DEFAULT_LIBRARY_ID) -> Instantiation:
    """Render the entry's spec (always) and reference package (only with provider and round).

    The same inputs always give the same digests; `library_id` is part of both digests through
    the `LibraryRef` recorded on the spec source and package."""
    normalized = validate_params(entry.params_schema, params)
    values = placement(client, neg_id, spec_version, provider, round)
    ref = LibraryRef(library_id=library_id, entry_id=entry.entry_id, params=normalized)

    spec_values = {k: v for k, v in values.items() if k in SPEC_PLACEMENT_NAMES}
    spec_render = partial(render_text, values=spec_values, params=normalized)
    spec_files = render_files(entry.spec.files, spec_render)
    check_area(spec_files, relative_dir(client, "Requests"))
    module = spec_render(entry.spec.module)
    if module != values["spec_module"] or module_path(module) not in spec_files:
        raise RenderError(f"spec module must be {values['spec_module']} in {values['spec_path']}")
    if entry.spec.declaration is not None:
        declaration = spec_render(entry.spec.declaration)
    elif entry.reference is not None:
        declaration = render_text(str(entry.reference.manifest.get("bundle", "")), {}, {})
    else:
        raise RenderError(f"{entry.entry_id} has no spec declaration")
    source = SpecSource(module=module, declaration=declaration, files=spec_files, library=ref)
    result = Instantiation(spec_source=source, spec_source_sha256=digest(source))

    reference = entry.reference
    if reference is None or provider is None:
        return result
    render = partial(render_text, values=values, params=normalized)
    files = render_files(reference.files, render)
    check_area(files, values["candidate_dir"])
    manifest = render_json(reference.manifest, render)
    entrypoint = render(reference.entrypoint) if reference.entrypoint is not None else None
    if entrypoint is not None and entrypoint not in files:
        raise RenderError(f"entrypoint {entrypoint!r} is not one of the reference files")
    if entry.kind == "request" and (manifest.get("module") != values["candidate_module"]
                                    or values["candidate_path"] not in files):
        raise RenderError(f"reference module must be {values['candidate_module']}")
    package = Package(files=files, manifest=manifest, entrypoint=entrypoint, io=reference.io,
                      library=ref)
    result.package, result.package_sha256 = package, digest(package)
    return result
