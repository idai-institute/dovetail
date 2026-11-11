# Quickstart

This page checks an existing certified protocol, reads its report and runs a
reference demonstration. It assumes you completed [Installation](installation.md).

## 1. Check a certified protocol

Every certified protocol is described by a JSON **manifest** under `protocols/`.
Check the shared-infrastructure funding protocol:

```sh
python3 scripts/dovetail.py check protocols/shared-infrastructure.json --model-only
```

The checker:

1. builds the Lean module named by the manifest;
2. confirms that the named certificate has exactly the type
   `Verification.Certificate bundle`;
3. audits the logical dependencies of the bundle and certificate, rejecting
   `sorry`, native-decision axioms and any axiom beyond Lean's standard three;
4. replays the declarations into a fresh Lean kernel, so proof bodies are checked
   again independently of the build.

`--model-only` checks the mathematical certificate without selecting any
conditional deployment claim. See [the checker reference](../reference/checker.md)
for what happens without it.

## 2. Read the result

The text output begins with `Verified <certificate>` and lists the certified
requirement names, the assumption-policy status and the author's model
assumptions. For a machine-readable report, add `--json`:

```sh
python3 scripts/dovetail.py check protocols/shared-infrastructure.json --model-only --json
```

The fields that matter most:

| Field | Meaning |
| --- | --- |
| `status` | `verified` only after a full kernel replay; `inspected` or `failed` otherwise |
| `requirements` | The exact requirement names the certificate proves |
| `proof_body_status` | `kernel-replayed` when proof bodies were checked again |
| `specification_status` | `self-declared` unless checked against a requester-owned specification |
| `deployment_status` | Whether physical-platform obligations remain outside the proof |

[The report reference](../reference/report.md) describes every field.

!!! warning "A requirement name is not a proposition"
    Names such as `coalitions/strong-deterministic-Pareto-resistance` are navigation. The Lean
    statement behind each name is the claim. Read it before relying on a result;
    see [What a result means](trust-and-scope.md).

## 3. Run a reference demonstration

Several developments include an executable reference implementation:

```sh
lake exe cost-sharing-demo
```

A demonstration executes reference code; the checker verifies proofs. They serve
different purposes, and a successful demo is not evidence of a proof.

## 4. Check a small Lean file yourself

The repository contains a fully worked quota service. Check it with:

```sh
lake env lean docs/examples/Quota.lean
```

It defines a typed interface, a stateful service and a client program, and proves
that **every** terminating client leaves the quota no larger than it started.
The [developer tutorial](../developers/guides/GETTING_STARTED.md) walks through it line
by line.

## Next

- Learn the vocabulary in [Core concepts](concepts.md).
- Browse other certified protocols in the [Example gallery](../reference/examples.md).
