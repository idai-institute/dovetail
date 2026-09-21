# Bitcoin completion work

The active objective is to close all gaps described in the Bitcoin audit: transaction
authorization, contextual resource counting, correspondence of algorithms and wire
formats, historical consensus, a connected mining/network security experiment,
mining incentives, and operational node refinement. Component completion does not
mean the full objective is complete.

Work began 2026-09-21 at 13:28 UTC. The first work window closed at 16:00 UTC. Work resumed at 16:18 UTC with
new user cutoffs: finish in-flight work after 17:30 UTC and pause by 18:00 UTC.

| Obligation | Evidence needed | Initial state |
| --- | --- | --- |
| Script and signatures | Concrete interpreter, signature-message algorithms and verifiers; semantic and authorization proofs | Script callback; no complete interpreter |
| Resource counting | Concrete contextual counts against pinned consensus rules; connected block enforcement | Supplied sigop counter |
| Parsing and algorithms | General transaction/block completeness and specification correspondence | Header inverse and checked byte integrity; finite fixtures |
| History | Complete activation/exception rules and historical replay correspondence | Selected heights, simplified BIP30 checks |
| Network consensus | Resource-bounded adaptive mining, private trees and delivery in one experiment; settlement/security proofs | Node safety and separate IID race |
| Incentives | Actual mining utilities, strategy space and equilibrium/coalition analysis | No substantive Bitcoin game |
| Operational execution | Storage/undo, clock, recovery and networking refinements | Full replay and fixed admission clock |

All changes must retain the existing proved monetary invariants and explicitly
state unresolved correspondence obligations. No cryptographic hardness or network
security conclusion may be introduced as a correctness axiom.

## Contextual resource-counting increment

Implemented a concrete instruction decoder and legacy/P2SH/witness-v0 counter,
with explicit mainnet flag exceptions. The old arbitrary sigop callback is removed.
Proofs establish sufficient decoding/counting fuel, exact instruction-counting
semantics, agreement with accepted UTXO transitions, and block-limit enforcement.
The bundle now checks 43 requirements. Focused tests, full repository validation and the independent kernel recheck pass
(215 modules, 345 requirements, 8,881 safe declarations); this work does not complete Script or Taproot execution
budgets, and it does not discharge C++ correspondence.


Implementation commit: `594181b`. Evidence: `review/bitcoin-sigops-validation.txt`
and `review/bitcoin-sigops-kernel.txt`. The [open-obligations guide](BITCOIN_OPEN_OBLIGATIONS.md)
explains the remaining scope. The full objective is still active.


## General parser-completeness increment

`WireRoundtrip` proves transaction and block prefix parsing for representable
candidates, exact-decoder roundtrips under the byte cap, encoding injectivity,
and identical serialized/structured submission behavior. The bounds contain no
parser-success premise. The Bitcoin bundle now checks 50 requirements. The
independent Core byte/hash fixtures remain relevant correspondence tests; this
does not establish full C++ equivalence. Focused build, 54 Bitcoin regression theorems (69 audited declarations), independent
Core byte fixtures, node/race policy tests and the imported-proof kernel recheck
all pass. The kernel audit covers 8,979 safe production declarations. Evidence
is recorded in `review/bitcoin-parser-{kernel,regressions,integration,wire-tests}.txt`.
The subsequent full workflow, recorded below, also validates this parser increment.


## Script primitives and build isolation

Executable signed-magnitude numbers, numeric limits, truth conversion and
SHA-1/RIPEMD-160/HASH160 are implemented. Symbolic proofs cover numeric-reader
acceptance, unsigned magnitude roundtrips, signed-magnitude bounds, four-byte
operand bounds, arbitrary-length negative zero, and hash output widths.
The focused build and 25 independent hash vectors / 454 number cases pass.
The complete workflow now passes: 218 modules, 22 manifests, 352 requirements
(50 Bitcoin), and 9,049 safe production declarations. See
`review/bitcoin-primitives-validation.txt`. The independent kernel recheck also passes for all 9,049 safe
declarations, with imported-proof trust disabled; see
`review/bitcoin-primitives-kernel.txt`.

This is a component increment: the full Script interpreter, signature messages,
curve verifiers and end-to-end authorization are still missing. The secp256k1
primality reconstruction attempts did not complete and remain explicitly
unverified under `experiments/bitcoin-secp/`, outside production imports.

After reported terminal crashes, user-session logs confirmed OOM kills during
unbounded builds (9.3 GiB peaks). The resource runner now places each build tree
in a separate 2 GiB scope with no swap and two cores' CPU quota; Lean uses one
worker. Its memory-limit failure was tested in a small scope, with the outer
terminal surviving. See `review/build-resource-limits.txt` and `AGENTS.md`.
The full Bitcoin objective remains incomplete.


## Resumed work: concrete signatures and Script

`SigHash` implements legacy, BIP143 and BIP341/342 signature-message algorithms.
`Secp256k1` implements modular affine arithmetic, public-key/DER decoding and
concrete ECDSA/BIP340 verification, without a primality axiom or native certificate.
`SecpArithmetic.powMod_eq` proves binary modular exponentiation correct for every
base, exponent and modulus. Group-law and cryptographic security proofs remain
open; these computational verifiers do not establish unforgeability.

`ScriptMachine` and `ScriptVerify` implement instruction evaluation and legacy,
P2SH, witness-v0 and Taproot key/script spend paths, including upgrade behavior,
contextual signature budgets and optional policy flags. Every accepted instruction
has a proved combined-stack bound. The focused build passes. Independent tests
pass 500 Core sighashes, 19 BIP340 vectors, 48 frozen OpenSSL ECDSA checks, two
BIP143 examples, seven BIP341 sighashes, and all 1,212 Core Script acceptance cases.
Evidence: `review/bitcoin-signatures-tests.txt` and
`review/bitcoin-core-script-tests.txt`. Exact Core error codes are not compared.

Block-level wiring now passes the actual candidate hash and pre-spend UTXO to
`Concrete.primitives`. `ScriptSemantics` proves fuel-free execution equivalence,
stack bounds and semantic unspendability of pruned outputs; `Concrete` specializes
supply safety to every adaptive byte client of the concrete realization. The
Bitcoin bundle checks 57 requirements. A further theorem connects successful
nonempty tapscript CHECKSIG with a recognized 32-byte key to actual Schnorr
verification and exact 50-unit budget consumption. Nine additional kernel-checked regressions
and their 14 safe declarations passed the initial focused checkpoint. The final
audit adds a symbolic regression connecting SINGLE's exceptional constant digest
to absence of a hashing message in the preimage API. Fifteen independently generated transaction
fixtures pass through concrete signature/UTXO execution, including legacy, SegWit,
Taproot, amount/output tampering, replay rejection and fee accounting.

Focused integration build and tests pass; evidence is in
`review/bitcoin-concrete-build.txt`, `review/bitcoin-execution-regressions.txt` and
`review/bitcoin-concrete-tests.txt`. The complete workflow and independent kernel
recheck pass for 225 production modules, 359 requirements and 9,520 safe declarations;
see `review/bitcoin-concrete-validation.txt` and `review/bitcoin-concrete-kernel.txt`.
The full execution suite now has ten named regression theorems. Broader cryptographic correspondence,
historical/network/incentive/operational obligations remain open.


## Bounded primality reconstruction started before the final cutoff

The final in-flight attempt began at 17:27 UTC, before the 17:30 no-new-work cutoff.
`ModularCertificate` replaces expensive ordinary-power normalization with a
proved tail-recursive modular evaluator and explicit fuel bound. Its tactic
fails instead of falling back to unbounded ordinary-power calculation.
The full Lucas/Pratt chains for secp256k1's field and scalar moduli then passed
standalone kernel reconstruction and recursive audit under the same 2 GiB cap.

The result is integrated as `Secp256k1.p_prime` and `Secp256k1.n_prime`, proving primality of the actual executable constants.
The full validation and independent imported-proof kernel recheck pass for
227 production modules, 361 requirements (59 Bitcoin), and 9,798 safe declarations.
Evidence is in `review/bitcoin-primes-validation.txt` and
`review/bitcoin-primes-kernel.txt`. The generated indexes and source manifest
identify this final checked checkpoint. This finishes the
primality attempt already underway; it does not start curve/group, network or
incentive work after the cutoff.


The full Bitcoin objective remains incomplete. Outstanding work includes curve
cardinality/generator order and executable group correspondence, signature-security
arguments, all-input external algorithm correspondence, historical BIP30 behavior,
a connected adaptive mining/network experiment, incentives and operational node
refinement. No new component was started after 17:30 UTC. All in-flight work and
validation have finished within the final window; the remaining goal is subject
to the user's 18:00 UTC pause instruction.
