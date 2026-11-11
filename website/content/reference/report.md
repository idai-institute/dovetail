# Verification report

`python3 scripts/dovetail.py check MANIFEST --json` prints one JSON object.
This page lists its fields in the order they appear.

## Identity and inputs

| Field | Meaning |
| --- | --- |
| `source_sha256` | Fingerprint of the Lean sources, dependency lock, checker and every protocol manifest |
| `manifest_sha256` | SHA-256 of the checked manifest file |
| `lean_toolchain` | Contents of `lean-toolchain`, e.g. `leanprover/lean4:v4.34.1` |
| `module`, `bundle`, `certificate` | Copied from the manifest |

## Outcome

| Field | Values | Meaning |
| --- | --- | --- |
| `status` | `verified`, `inspected`, `failed` | `verified` only after a fresh-kernel replay |
| `proof_body_status` | `kernel-replayed`, `not-replayed` | Whether proof bodies were checked again |
| `kernel_checked_declarations` | integer or `null` | Declarations replayed, including dependencies |
| `requirements` | list of strings | Requirement names extracted from the reduced Lean bundle |
| `requirement_count` | integer | Length of `requirements` |
| `banned_logical_axioms` | list | Extra axioms banned with `--ban-logical-axiom` |

## Specification

| Field | Meaning |
| --- | --- |
| `specification_status` | `matched` against a sealed request, or `self-declared` |
| `request_satisfied` | `true` only for a verified `check-request` run |
| `specification_sha256`, `specification` | The digest supplied and the sealed declaration name |

## Assumptions and deployment

| Field | Meaning |
| --- | --- |
| `model_assumptions` | The manifest's `assumptions` strings, verbatim |
| `assumption_scope` | Reminder that descriptions are author-supplied |
| `assurance` | v2/v3: established contracts, external contracts and conditional arguments |
| `assumption_packages` | v3: package names, descriptions and members |
| `assumption_policy` | `not-audited` for v1/v2; for v3, `accepted` with allowed, banned, selected claims and their dependencies |
| `deployment_status` | `external-obligations-remain` if the assurance lists external contracts, else `not-assessed` |

## Diagnostics

| Field | Meaning |
| --- | --- |
| `evidence` | Text output of the audit backend: axioms found and requirement list |
| `build` | Output of the Lean build step |

On failure, the report is only `{"status": "failed", "error": "..."}` and the
exit status is `1`.

!!! note "Recorded reports"
    The repository's `review/protocol-output.json` stores the reports from the last full
    validation. Those entries additionally record the whole-library kernel replay
    that full validation performs.
