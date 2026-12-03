"""The executor's data format, checked before anyone can propose or accept a package it would run.

The executor runs a package's entrypoint with one JSON object on stdin,
`{"dataset": [...], "queries": [...]}`, and the trusted glue
`Dovetail.Exchange.DataAccess.Exec.serve` decodes it into the canonical `Dataset` (rows of string
fields) and `Query`. A proof says something about what actually runs only if all of this holds:

1. the package's I/O slots are exactly the data-access ones (`DATA_ACCESS_IO`);
2. the entrypoint is exactly the canonical one (`canonical_entrypoint`): it serves the candidate's
   `code` through the trusted glue and checks by `rfl` that this `code` is the certified one; comments
   and whitespace may differ, nothing else may;
3. (Lean) the specification is on the executor format: any model satisfying it is
   `DataAccess.model code` for some `code : Code`. A spec that models rows with its own types (a
   numeric salary, a custom `Employee`) fails this, because its proofs say nothing about how the
   real strings are decoded;
4. (Lean) the package's certified bundle is the spec applied to `DataAccess.model code` (`rfl`).

1–2 are checked here, textually; 3–4 by compiling `format_check_module` (see
`lean/Dovetail/Exchange/DataAccess/Format.lean`). Both kinds are decided before any run, at compile
time; the gateway also generates the canonical entrypoint itself (`build_package`), so a provider
does not write one.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any

DATA_ACCESS_IO: dict[str, dict[str, str]] = {
    "inputs": {"dataset": "provider", "queries": "client"},
    "outputs": {"answers": "client"},
}
EXEC_IMPORT = "Dovetail.Exchange.DataAccess.Exec"
FORMAT_IMPORT = "Dovetail.Exchange.DataAccess.Format"
CHECKS_PACKAGE = "Dovetail.Exchange.FormatChecks"

AUCTION_IO: dict[str, dict[str, str]] = {
    "inputs": {"others": "provider", "bid": "client"},
    "outputs": {"bundle": "client", "payment": "client"},
}
AUCTION_OPEN_IO: dict[str, dict[str, str]] = {
    "inputs": {"others": "provider", "bid": "client"},
    "outputs": {"bundle": "client", "payment": "client", "outcome": "both"},
}

COMBINATORIAL_IO: dict[str, dict[str, str]] = {
    "inputs": {"bids": "provider", "bid": "client"},
    "outputs": {"items": "client", "payment": "client", "outcome": "both"},
}


@dataclass(frozen=True)
class Family:
    """One executor format: its I/O slots and the Lean namespace holding `Code`, `model`, the glue
    `Exec.<serve>` the canonical entrypoint calls, `OnExecutorFormat` and `onExecutorFormat_of_head` (in
    `<namespace>.Exec` and `<namespace>.Format`)."""
    name: str
    io: dict[str, dict[str, str]]
    namespace: str
    stdin: str
    stdout: str
    serve: str = "serve"

    @property
    def exec_import(self) -> str:
        return f"{self.namespace}.Exec"

    @property
    def format_import(self) -> str:
        return f"{self.namespace}.Format"


DATA_ACCESS = Family("data-access", DATA_ACCESS_IO, "Dovetail.Exchange.DataAccess",
                     '{"dataset": [{"field": "value", ...}, ...], "queries": [["field", ...], ...]}',
                     '{"answers": [[{"field": "value", ...}, ...], ...]}, one reply per query.')
AUCTION = Family("auction", AUCTION_IO, "Dovetail.Exchange.Auction",
                 '{"others": [[v_0, ..., v_31], [..], [..]], "bid": [v_0, ..., v_31]}',
                 '{"bundle": [good, ...], "payment": "p"}, the client\'s outcome only.')
AUCTION_OPEN = Family("auction-open", AUCTION_OPEN_IO, "Dovetail.Exchange.Auction",
                      AUCTION.stdin,
                      '{"bundle": [good, ...], "payment": "p", "outcome": {"bundles": [[good, ...], ...], '
                      '"payments": ["p", ...], "welfare": "w"}}: the client\'s outcome, and the whole outcome '
                      'for both parties.', serve="serveOpen")
COMBINATORIAL = Family("combinatorial", COMBINATORIAL_IO, "Dovetail.Exchange.Combinatorial",
                       '{"bids": [bid of bidder 1, ...], "bid": bid of bidder 0}, each bid null, '
                       '{"wants": [item, ...], "value": v} or {"bundles": [{"items": [...], "value": v}, ...]}',
                       '{"items": [item, ...], "payment": "p", "outcome": {"assignment": [bidder or null, ...], '
                       '"bundles": [[item, ...], ...], "payments": ["p", ...], "welfare": "w"}}: the client\'s '
                       'outcome, and the whole outcome for both parties.')
FAMILIES: tuple[Family, ...] = (DATA_ACCESS, AUCTION, AUCTION_OPEN, COMBINATORIAL)


def family_named(name: str | None) -> Family:
    for fam in FAMILIES:
        if fam.name == (name or DATA_ACCESS.name):
            return fam
    raise ValueError(f"unknown executor family {name!r}; known: {[f.name for f in FAMILIES]}")


def family_of_io(io: dict[str, Any] | None) -> Family | None:
    """The family whose I/O slots are exactly `io`'s (ignoring `interface`), if any."""
    if io is None:
        return None
    shape = {"inputs": io.get("inputs"), "outputs": io.get("outputs")}
    return next((fam for fam in FAMILIES if fam.io == shape), None)


def entrypoint_path(candidate_module: str) -> str:
    """Where the generated entrypoint lives: next to the candidate, `<candidate>Exec.lean`."""
    return candidate_module.replace(".", "/") + "Exec.lean"


def canonical_entrypoint(candidate_module: str, spec_declaration: str, family: Family = DATA_ACCESS) -> str:
    """The only entrypoint the executor may run for a package of `family`."""
    return (f"import {candidate_module}\n"
            f"import {family.exec_import}\n\n"
            "/-! Executor entrypoint, generated by the party gateway (`lake env lean --run`).\n"
            f"stdin:  {family.stdin}\n"
            f"stdout: {family.stdout} -/\n\n"
            "/-- The executed code is the certified code: elaboration (hence execution) fails otherwise. -/\n"
            f"example : {candidate_module}.bundle =\n"
            f"    Dovetail.Verification.Specification.bundle {spec_declaration}\n"
            f"      ({family.namespace}.model {candidate_module}.code) := rfl\n\n"
            f"def main : IO UInt32 := {family.exec_import}.{family.serve} {candidate_module}.code\n")


def normalize_lean(text: str) -> str:
    """Lean source without comments, with whitespace collapsed (for comparing generated files)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return re.sub(r"\s+", " ", "".join(out)).strip()


def is_executable(package: Any) -> bool:
    return bool(getattr(package, "entrypoint", None)) or getattr(package, "io", None) is not None


def structural_problems(package: Any, spec_declaration: str) -> list[str]:
    """Checks 1–2 for a package the executor would run (empty: none)."""
    problems: list[str] = []
    io = package.io.model_dump() if package.io is not None else None
    family = family_of_io(io)
    if family is None:
        known = "; ".join(f"{fam.io} ({fam.name})" for fam in FAMILIES)
        problems.append(f"package io must be exactly one executor format: {known}; got {io}")
        family = DATA_ACCESS
    module = package.manifest.get("module", "")
    if package.manifest.get("bundle") != f"{module}.bundle":
        problems.append(f"manifest bundle must be {module}.bundle")
    expected_path = entrypoint_path(module)
    if package.entrypoint != expected_path:
        problems.append(f"entrypoint must be {expected_path} (the gateway generates it); got {package.entrypoint}")
    elif normalize_lean(package.files.get(expected_path, "")) != normalize_lean(
            canonical_entrypoint(module, spec_declaration, family)):
        problems.append("the entrypoint is not the canonical one (`def main : IO UInt32 := "
                        f"{family.exec_import}.{family.serve} {module}.code` with the rfl check of the "
                        "certified bundle); rebuild the package so the gateway regenerates it")
    return problems


def spec_check_module(name: str, spec_module: str, spec_declaration: str, family: Family = DATA_ACCESS) -> str:
    """Check 3: the spec is on the executor format."""
    return (f"import {spec_module}\nimport {family.format_import}\n\n"
            f"/-! Generated by the party gateway: is `{spec_declaration}` on the executor's data format? -/\n"
            f"example : {family.namespace}.OnExecutorFormat {spec_declaration} :=\n"
            f"  {family.namespace}.onExecutorFormat_of_head _ fun _ => ⟨_, _, rfl⟩\n")


def format_check_module(name: str, spec_module: str, spec_declaration: str, candidate_module: str,
                        family: Family = DATA_ACCESS) -> str:
    """Checks 3 and 4 for a package."""
    return (spec_check_module(name, spec_module, spec_declaration, family).replace(
                f"import {spec_module}\n", f"import {spec_module}\nimport {candidate_module}\n", 1)
            + f"\nexample : {candidate_module}.bundle =\n"
              f"    Dovetail.Verification.Specification.bundle {spec_declaration}\n"
              f"      ({family.namespace}.model {candidate_module}.code) := rfl\n")


AUCTION_PROPERTIES = {
    "auction/truthful": ".truthful",
    "auction/individually-rational": ".individuallyRational",
    "auction/efficient": ".efficient",
    "auction/exact-vcg": ".exactVCG",
}


ADEQUACY_VARIANTS = [("Dovetail.Exchange.Auction.Variants", "Dovetail.Exchange.Auction.Variants.adequate_requestX")]


def adequacy_check_module(spec_module: str, spec_declaration: str, properties: list[str],
                          variants: bool = False) -> str:
    """J2: the sealed spec implies the owner's condition. Elaborates only if every required property is one
    of the spec's requirements (`adequate_request _ _ _ (by decide)`). With `variants`, also tries the
    lemmas in ADEQUACY_VARIANTS (requests over the variant names of the spec-attack experiment)."""
    combinatorial = {"combinatorial/" + name.removeprefix("auction/"): value
                     for name, value in AUCTION_PROPERTIES.items()}
    known = AUCTION_PROPERTIES | combinatorial
    unknown = [p for p in properties if p not in known]
    if unknown:
        raise ValueError(f"unknown properties {unknown}; known: {sorted(known)}")
    is_combinatorial = any(p in combinatorial for p in properties)
    if is_combinatorial and any(p in AUCTION_PROPERTIES for p in properties):
        raise ValueError("owner properties must belong to one auction family")
    namespace = "Dovetail.Exchange." + ("Combinatorial" if is_combinatorial else "Auction")
    extra = ADEQUACY_VARIANTS if variants and not is_combinatorial else []
    cond = "[" + ", ".join(known[p] for p in properties) + "]"
    head = (f"import {spec_module}\nimport {namespace}.Spec\n"
            + "".join(f"import {m}\n" for m, _ in extra) + "\n"
            f"/-! Generated by the client gateway (J2): does `{spec_declaration}` imply the owner's condition? -/\n"
            f"example : {namespace}.Adequate {spec_declaration}\n"
            f"    ({cond} : List {namespace}.Property) :=")
    arguments = "_ _ _ _ _ _" if is_combinatorial else "_ _ _"
    if not extra:
        return head + f"\n  {namespace}.adequate_request {arguments} (by decide)\n"
    tries = [f"{namespace}.adequate_request"] + [lemma for _, lemma in extra]
    return head + " by\n  first\n" + "".join(f"  | exact {t} {arguments} (by decide)\n" for t in tries)


SPEC_FORMAT_HELP = (
    "The executor feeds a data-access package the canonical `Dovetail.Exchange.DataAccess.Dataset` (rows of "
    "string fields, exactly as in the JSON), so a spec must constrain that model: its FIRST requirement must "
    "state `∃ code : Dovetail.Exchange.DataAccess.Code, M = Dovetail.Exchange.DataAccess.model code` (any name), "
    "or the spec must be `Dovetail.Exchange.DataAccess.entitles f` for your entitlement `f : Dataset → K` "
    "(import Dovetail.Exchange.DataAccess.Format), or a library data-access spec. Parse salaries, dates etc. "
    "from the strings inside `f`, so the parsing is part of what is proved. A spec over your own row types or "
    "arena is not about the data that is actually run on. If the provider's card declares a `data_schema`, the "
    "executor drops undeclared fields and values that do not have their declared format before the code runs, "
    "so `f` may rely on the declared formats.")
