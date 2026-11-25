# Licensing and attribution

Dovetail's first-party code, documentation, diagrams and original project
materials are available under **MIT OR Apache-2.0**, at the recipient's choice.
The full texts are [MIT](LICENSE-MIT) and [Apache-2.0](LICENSE-APACHE).
This includes the Lean library, Python tools, Rust compiler/runtime, browser
assets, examples and first-party research code. Existing third-party notices
take precedence for the material they identify.

The Rust package metadata uses the same SPDX expression. The MIT option remains
available to users of earlier Rust snapshots. The Apache option remains available
for the Lean sources. This change adds a common choice for first-party work; it
does not remove earlier grants or erase third-party attribution.

## Third-party material

| Material | License / attribution |
| --- | --- |
| Adapted secp256k1 primality certificates and proof structure | Apache-2.0; [upstream notice and modifications](third_party/ecdlp-lean-verification/NOTICE.md) and [license](third_party/ecdlp-lean-verification/LICENSE) |
| Bitcoin Core fixtures, translated constants and credited algorithms | MIT; [COPYING](tests/fixtures/bitcoin/COPYING) and [fixture provenance](tests/fixtures/bitcoin/README.md) |
| BIP340 test vectors | [BSD-2-Clause](tests/fixtures/bitcoin/BIP340-LICENSE) |
| BIP341 test vectors | [BSD-3-Clause](tests/fixtures/bitcoin/BIP341-LICENSE) |
| Transcribed BIP143 examples | Public-domain source, as recorded in [fixture provenance](tests/fixtures/bitcoin/README.md) |
| Terra/LUNA derived research dataset | CC BY 4.0 with attribution and source-provider boundaries in [data provenance](experiments/terra-history/tests/fixtures/terra/README.md); no grant to the providers' full databases |
| Imported Google Docs reviews and external audit snapshots | Preserve original authorship and source provenance in [audit records](audits/README.md); the first-party grant does not establish permission to republish or relicense reviewer material |
| Downloaded Lean, Rust, Python and website dependencies | Their respective upstream licenses; dependency pins do not change those licenses |

Reviewers' publication permission and third-party redistribution requirements
must be resolved before public release. Keeping a file in Git is not evidence
that its author granted the project's dual license. Historical snapshots and
generated documents can contain the same third-party material as current files.

## Contributions

By intentionally submitting first-party work for inclusion in Dovetail, you
agree to make that contribution available under MIT OR Apache-2.0, unless a
different arrangement is explicitly agreed before inclusion. Submit only work
you are entitled to contribute under those terms. Identify copied or adapted
material, preserve its notices and state its source and license in the PR.

No copyright assignment is required by this policy. Semantic review and proof
validation are separate from copyright ownership and permission to publish.
