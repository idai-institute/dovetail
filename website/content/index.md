---
title: Dovetail
description: Protocol modeling and verification in Lean
hide:
  - navigation
  - toc
---

<div class="dt-hero" markdown>

<span class="dt-eyebrow">Protocol modeling and verification</span>

# Dovetail

<p class="dt-lede">
Define a protocol, the information each participant sees and the adversaries it
must withstand. State the properties you require. Lean checks the proofs against
the protocol's actual mathematical executions, and Dovetail audits every logical
dependency of the result.
</p>

[Get started](guide/quickstart.md){ .md-button .md-button--primary }
[Read the concepts](guide/concepts.md){ .md-button }

</div>

<div class="grid cards" markdown>

-   :material-rocket-launch-outline: **Quickstart**

    ---

    Install the pinned toolchain and check an existing certified protocol in a
    few commands.

    [:octicons-arrow-right-24: Quickstart](guide/quickstart.md)

-   :material-shape-outline: **Core concepts**

    ---

    Protocols, observations, adversaries, properties, bundles, certificates and
    manifests, and how they fit together.

    [:octicons-arrow-right-24: Concepts](guide/concepts.md)

-   :material-console: **Checker reference**

    ---

    Every subcommand and flag of `scripts/dovetail.py`, the manifest format and
    the fields of a verification report.

    [:octicons-arrow-right-24: Reference](reference/index.md)

-   :material-scale-balance: **What a result means**

    ---

    A verified certificate proves its exact Lean propositions. What it does not
    establish matters as much.

    [:octicons-arrow-right-24: Trust and scope](guide/trust-and-scope.md)

</div>

## How it works

```mermaid
flowchart LR
  A[Protocol model<br/>state, actions, observations] --> B[Requirements<br/>Verification.Bundle]
  B --> C[Proofs<br/>Verification.Certificate]
  C --> D[Manifest<br/>protocols/*.json]
  D --> E[dovetail.py check]
  E --> F[Kernel replay and<br/>axiom audit]
  F --> G[Verification report]
```

An author, often a coding agent, writes the protocol, the list of required
properties and their proofs in Lean. Dovetail supplies execution semantics,
reusable property definitions and proof rules, and a checker. **Dovetail does not
generate protocols or proofs.** The checker confirms that a certificate proves
exactly the listed propositions using only Lean's standard axioms.

## Explore

| If you want to… | Go to |
| --- | --- |
| See complete certified protocols | [Example gallery](reference/examples.md) |
| Write your own protocol and proofs | [Writing a protocol](guide/writing-a-protocol.md) |
| Look up a term | [Glossary](reference/glossary.md) |
| Work on the library itself | [Developer documentation](developers/README.md) |

!!! warning "Experimental research library"
    Dovetail supports theoretical protocol work. Its reference services are not
    deployed implementations, and a verified model does not establish that a
    particular network, payment system or cryptographic implementation realizes it.
