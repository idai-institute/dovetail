# Unverified secp256k1 certificate experiments

These adapted Lucas/Pratt certificate sources have **not completed compilation
or kernel auditing** under the pinned Lean 4.19 toolchain. They are excluded from
`Dovetail.lean`, production builds, and all claimed proof counts. Their presence
is not evidence that the secp256k1 primes, curve operations, or signature verifier
have been proved in Dovetail.

Earlier unbounded compilation attempts coincided with terminal-scope OOM kills
(peaks of 9.3 GiB). Do not retry them unconstrained. Use
`python3 scripts/resource_limited_run.py -- lake env lean experiments/bitcoin-secp/PrimeP.lean`
for an explicitly requested future experiment. The current default cap is 2 GiB.
Proof reconstruction/performance remains unresolved. In particular, the broad
`norm_num` fallback may attempt costly ordinary power normalization if modular
reduction does not close the goal. Avoid that path when revisiting these files.

Provenance, modifications and Apache-2.0 license are recorded in
[`third_party/ecdlp-lean-verification/NOTICE.md`](../../third_party/ecdlp-lean-verification/NOTICE.md).
No upstream native-decision certificate is imported into production.
