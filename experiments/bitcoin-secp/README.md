# Archived secp256k1 reconstruction attempts

The original `PrimeP.lean` and `PrimeN.lean` files below remain unverified as written.
Their broad ordinary-power fallback caused expensive reconstruction. The actual
moduli now have kernel-checked primality proofs in
[`SecpPrimes`](../../Dovetail/Consensus/Bitcoin/SecpPrimes.lean), using the bounded
[`ModularCertificate`](../../Dovetail/Consensus/Bitcoin/ModularCertificate.lean)
evaluator. Use those production modules; the archived paths are not imported or
counted as verified declarations. The successful replacement also used the
unchanged 2 GiB process-tree cap and imported-proof kernel rechecking.

## Original failure record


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
