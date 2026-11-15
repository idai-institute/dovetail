# Checker command

`scripts/dovetail.py` checks an author-supplied verification bundle. It never
generates protocol or proof code.

```text
python3 scripts/dovetail.py {check,check-request,inspect} MANIFEST [options]
```

Run it from anywhere; paths are resolved against the repository. The command
builds the manifest's Lean module and the `dovetail-audit` executable itself.

## Subcommands

| Subcommand | What it does | Successful `status` |
| --- | --- | --- |
| `check` | Type, metadata, axiom and policy checks, then a fresh-kernel replay of the proof bodies | `verified` |
| `check-request` | As `check`, and also requires a sealed requester-owned specification; sets `request_satisfied` | `verified` |
| `inspect` | Type, metadata, axiom-name and policy inspection **without** proof replay | `inspected` |

!!! warning "`inspect` is not verification"
    `inspect` reports `proof_body_status: not-replayed`. Use it for fast metadata
    checks only, never as evidence that a proof holds.

## Options

### Output

| Option | Effect |
| --- | --- |
| `--json` | Print a machine-readable [report](report.md) instead of text |

### Claim selection and assumption policy

These options apply to v3 manifests, which carry a typed assumption audit. Using
any of them on a v1 or v2 manifest is an error.

| Option | Effect |
| --- | --- |
| `--model-only` | Check the model certificate only; select no conditional deployment claim |
| `--claim NAME` | Select a specific conditional claim (repeatable). Exclusive with `--model-only` |
| `--allow-assumption NAME` | Permit claims to depend on this premise (repeatable) |
| `--allow-package NAME` | Permit every premise in this package (repeatable) |
| `--ban-assumption NAME` | Reject any selected claim that depends on this premise (repeatable) |
| `--ban-package NAME` | Reject any selected claim depending on a premise in this package (repeatable) |
| `--strict-assumptions` | Require a v3 manifest; reject legacy manifests |

Policy **fails closed**. Without `--model-only` or `--claim`, every conditional
claim in the assurance record is selected, and each premise they use must be
allowed and not banned. Unknown names are errors. Allowing a premise does not
establish that it holds.

```sh
# Only bounded response may be assumed for this conditional claim.
python3 scripts/dovetail.py check protocols/theoretical-assumptions.json \
  --strict-assumptions --allow-package responsive-participants \
  --claim participants/eventual-response
```

### Requester-owned specifications

| Option | Effect |
| --- | --- |
| `--specification FILE` | Sealed specification JSON produced by `scripts/specification.py` |
| `--specification-sha256 DIGEST` | Digest the requester kept, independently of the candidate |

Both must be given together, and `check-request` requires them. The candidate
module must be inside the `Dovetail` library and import the sealed specification
module. See [Requester-owned specifications](../developers/audits/VERIFICATION.md#requester-owned-specifications).

### Logical axioms

| Option | Effect |
| --- | --- |
| `--ban-logical-axiom AXIOM` | Additionally ban `propext`, `Classical.choice` or `Quot.sound` |

By default only these three standard axioms are permitted.

## Exit status

| Code | Meaning |
| --- | --- |
| `0` | The selected check passed |
| `1` | The manifest, build, audit, replay or policy failed. With `--json`, the output is `{"status": "failed", "error": ...}` |

If the Lean sources, dependency lock or manifest change while a check runs, the
check fails and must be run again.
