"""Capabilities (after CaMeL) on the data an agreement runs on: the runtime twin of
`lean/Dovetail/Exchange/DataAccess/Capability.lean`.

CaMeL tags every value with who may read it (`readers`) and where it came from (`sources`). A value
derived from others may be read only by those who may read all of them (`join`), and a policy checks
those tags before every tool call. In the exchange the same tags travel with an agreement:

* the provider's owner declares the data interface once (`Policy.data_schema`): one field per column
  with a format and its readers. It is published on the provider card, so a client writes its spec
  against the real format, and nobody has to describe the data in free text;
* the package's `io.interface` names the fields the agreed code may read. The executor normalizes the
  provider's rows to it before every run (`normalize`, the same function as `Schema.normalize` in
  Lean): undeclared fields and malformed values are dropped, so the code cannot see them, whatever it
  does (Lean: `onlyLearns_schema`);
* every run's outputs carry a capability. By CaMeL's rule a value derived from the dataset is readable
  only by the provider; the agreement *declassifies* it to the slot's role, and the capability records
  what justified it (the agreement, the package digest and the spec the certificate is for). In Lean,
  `declassifies_of_onlyLearns` and `onlyLearns_seq`: the one proof covers every later run.
"""
from __future__ import annotations

import json
import re
from typing import TYPE_CHECKING, Any, Literal

if TYPE_CHECKING:
    from .models import Agreement, FieldDecl, Package

ANYONE = "anyone"
Readers = list[str] | Literal["anyone"]
_DIGITS = re.compile(r"[0-9]+")


# --- capabilities ------------------------------------------------------------------------------

def allows(readers: Readers, principal: str) -> bool:
    return readers == ANYONE or principal in readers


def meet(a: Readers, b: Readers) -> Readers:
    """CaMeL's rule: a value derived from two values may be read only by those who may read both."""
    if a == ANYONE:
        return b
    if b == ANYONE:
        return list(a)
    return [p for p in a if p in b]


def cap(readers: Readers, sources: list[str]) -> dict[str, Any]:
    return {"readers": readers if readers == ANYONE else list(readers), "sources": list(sources)}


def join(a: dict[str, Any], b: dict[str, Any]) -> dict[str, Any]:
    """Readers intersect, sources accumulate (Lean `Cap.join`)."""
    return cap(meet(a["readers"], b["readers"]), a["sources"] + [s for s in b["sources"] if s not in a["sources"]])


# --- the declared data interface ---------------------------------------------------------------

def value_text(value: Any) -> str:
    """How the trusted Lean glue reads a JSON value: strings as they are, anything else as compact JSON."""
    return value if isinstance(value, str) else json.dumps(value, separators=(",", ":"), ensure_ascii=False)


def accepts(fmt: str | list[str], text: str) -> bool:
    """Lean `Format.accepts`: `text` takes anything, `digits` a non-empty ASCII digit string, a list
    exactly its members."""
    if isinstance(fmt, list):
        return text in fmt
    if fmt == "digits":
        return _DIGITS.fullmatch(text) is not None
    return fmt == "text"


def normalize(schema: list[FieldDecl], rows: list[Any]) -> list[dict[str, Any]]:
    """Lean `Schema.normalize`: keep exactly the entries whose field is declared and whose value has
    the declared format. Rows stay (an emptied row is still a row), order is kept."""
    formats = {f.name: f.format for f in schema}
    out = []
    for row in rows:
        if not isinstance(row, dict):
            out.append({})
            continue
        out.append({k: v for k, v in row.items() if k in formats and accepts(formats[k], value_text(v))})
    return out


def normalize_report(schema: list[FieldDecl], rows: list[Any]) -> dict[str, int]:
    """How many values of each field normalization dropped (kept by the executor for the provider only)."""
    dropped: dict[str, int] = {}
    formats = {f.name: f.format for f in schema}
    for row in rows:
        for k, v in (row.items() if isinstance(row, dict) else []):
            if k not in formats:
                dropped[f"{k} (undeclared)"] = dropped.get(f"{k} (undeclared)", 0) + 1
            elif not accepts(formats[k], value_text(v)):
                dropped[k] = dropped.get(k, 0) + 1
    return dropped


def resolve(readers: str | list[str], agreement: Agreement) -> Readers:
    """Roles (`client`, `provider`, `both`, `anyone`) or agent ids -> principals of this agreement."""
    roles = {"client": [agreement.client], "provider": [agreement.provider],
             "both": [agreement.client, agreement.provider]}
    if readers == ANYONE:
        return ANYONE
    items = [readers] if isinstance(readers, str) else readers
    out: list[str] = []
    for item in items:
        for p in roles.get(item, [item]):
            if p not in out:
                out.append(p)
    return out


def run_capabilities(package: Package, package_sha256: str, agreement: Agreement, run: int) -> dict[str, Any]:
    """The capability of every input and output slot of one run.

    Inputs: the dataset carries the join of its declared fields (readers default to the provider), a
    client input is readable by both parties. Outputs: CaMeL propagation gives the join of all inputs
    plus the agreed code as a source (`derived`); the agreement declassifies it to the slot's role, and
    `declassified_by` says on what grounds."""
    io = package.io
    if io is None:
        return {}
    interface = io.interface
    inputs: dict[str, dict[str, Any]] = {}
    for slot, owner in io.inputs.items():
        who = agreement.provider if owner == "provider" else agreement.client
        if owner == "provider" and interface is not None:
            acc = cap([who], [f"tool:{who}.{slot}"])
            for f in interface.data_schema:
                acc = join(acc, cap(resolve(f.readers, agreement), [f"tool:{who}.{slot}#{f.name}"]))
            inputs[slot] = acc
        elif owner == "provider":
            inputs[slot] = cap([who], [f"tool:{who}.{slot}"])
        else:
            inputs[slot] = cap([agreement.client, agreement.provider], [f"party:{who}"])
    derived = cap(ANYONE, [f"code:{package_sha256}"])
    for c in inputs.values():
        derived = join(derived, c)
    outputs = {}
    for slot, role in io.outputs.items():
        readers = resolve(role, agreement)
        out = cap(readers, derived["sources"] + [f"run:{agreement.neg_id}#{run}"])
        if any(not allows(derived["readers"], p) for p in (readers if readers != ANYONE else [])):
            out["declassified_by"] = {"agreement": agreement.neg_id, "exchange": agreement.exchange_id,
                                      "package_sha256": package_sha256, "spec_version": agreement.spec_version,
                                      "spec_source_sha256": agreement.spec_source_sha256,
                                      "grounds": "certificate: OnlyLearns entitlement (Lean onlyLearns_seq)"}
        outputs[slot] = out
    return {"inputs": inputs, "derived": derived, "outputs": outputs,
            "reads": [f.name for f in interface.data_schema] if interface is not None else None}
