# Contributing to Dovetail

Keep a change's definitions, proofs, manifests, regressions and documentation
together in one pull request. Use the pinned Lean toolchain and dependencies.

First-party contributions are submitted under **MIT OR Apache-2.0**. Include
source and license information for copied or adapted material, and preserve its
notices. See [licensing and attribution](LICENSING.md).

- Follow the [library contribution workflow](docs/LIBRARY_CONTRIBUTIONS.md) to
  add or change a property, primitive, proof or protocol template. It includes
  the semantic review criteria and the requirements for promoting a proposal.
- Use [development and resource limits](docs/DEVELOPMENT.md) for local commands.
  On the shared Linux host, every proof build or check must run through
  `scripts/resource_limited_run.py`, one invocation at a time.
- Follow the [coding rules and commit checklist](AGENTS.md#coding-rules), and run
  the [repository lint](docs/DEVELOPMENT.md#lint-and-contributor-checks). New public
  Lean theorems need docstrings; existing docstring exemptions may only be removed.
- Attach [validation evidence](docs/reference/VALIDATION_EVIDENCE.md) for the
  actual candidate source. Preserve the distinction between machine checks,
  human review and external deployment assumptions.

Production modules belong in the audited `Dovetail.lean` umbrella. Experiments
remain outside production imports, certificates and proof counts. Preserve
`docs/ORIGINAL_FORMALIZATION.md` as the original design reference.

See [maintainer responsibilities](MAINTAINERS.md), [security reporting](SECURITY.md)
and [publication preparation](docs/PUBLICATION.md) for review and release operations.
