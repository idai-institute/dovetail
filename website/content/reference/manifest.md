# Manifest format

A manifest is a JSON file, conventionally under `protocols/`, that tells the
checker which Lean declarations to verify. Three schema versions are supported;
each adds fields to the previous one.

## Fields

| Field | Schema | Type | Meaning |
| --- | --- | --- | --- |
| `schema` | all | string | `dovetail-verification-v1`, `-v2` or `-v3` |
| `module` | all | string | Lean module to build, e.g. `Dovetail.Examples.SharedInfrastructureAssumptions` |
| `bundle` | all | string | Fully qualified name of a `Verification.Bundle n` |
| `certificate` | all | string | Theorem of type `Verification.Certificate bundle` |
| `assumptions` | all | list of strings | Author's plain-language modeling assumptions, reported verbatim |
| `assurance` | v2, v3 | string | Declaration of type `Verification.Assurance bundle` |
| `assumption_audit` | v3 | string | Declaration of type `Verification.AssumptionAudit bundle` |

The `assumptions` strings are **descriptions, not checked premises**. They help
a reviewer; the checker never infers a proved fact from them.

## Choosing a version

| Version | Use when |
| --- | --- |
| v1 | The certificate is unconditional and no deployment claims are made |
| v2 | You also report external platform obligations and conditional arguments with checked premise names |
| v3 | You also want assumption packages, so reviewers can allow or ban premises with checker flags |

## Example (v3)

```json
{
  "schema": "dovetail-verification-v3",
  "module": "Dovetail.Examples.SharedInfrastructureAssumptions",
  "bundle": "Dovetail.Examples.SharedInfrastructure.bundle",
  "certificate": "Dovetail.Examples.SharedInfrastructure.certificate",
  "assurance": "Dovetail.Examples.SharedInfrastructure.assurance",
  "assumption_audit": "Dovetail.Examples.SharedInfrastructure.assumptionAudit",
  "assumptions": [
    "Public fixed identities and overlapping resource needs; ...",
    "..."
  ]
}
```

The complete file is
[`protocols/shared-infrastructure.json`](../../../protocols/shared-infrastructure.json).

## Adding a manifest to the repository

Every manifest under `protocols/` is discovered and checked by full validation,
and listed in the generated [Protocol catalog](../developers/reference/PROTOCOL_CATALOG.md).
Adding one is a contribution to the library: see
[Development](../developers/DEVELOPMENT.md) for the full checklist.
