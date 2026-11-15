# Bitcoin implementation and proof review

Reviewed on 2026-09-21 against Bitcoin Core v30.0 commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`. The [guide](BITCOIN.md)
links the exact reference files and describes the supported commands.

This review distinguishes correctness **inside the Lean model**, tested
correspondence of concrete algorithms, and unfinished correspondence to Bitcoin.
It is not an independent external security assessment.

The [28 September audit](../audits/AUDIT_2026_09_28.md) records later findings and fixes,
including unsigned transaction versions in BIP68 and CSV.
The [29 September proof increment](../../review/bitcoin-proof-validation.md) adds
signed-number roundtrips and transaction-level Taproot key-path extraction.
The subsequent [mining increment](BITCOIN_MINING.md) connects finite candidate
trials to delivered chain-work growth under explicit finite coverage and complete
dissemination assumptions; common prefix and settlement remain open.

## Proof statements and assumptions

The bundle contains 71 named requirements. Its certificate and established
supply fact use zero external-premise dependencies. The deployment audit has
two separately bannable predicates on raw execution laws. Neither predicate
asserts the desired supply inequality or catch-up probability bound.

The node predicate requires full final-state law agreement with the evaluator
for every adaptive client, including rejection and replay. The mining predicate
requires agreement with a separate IID absorbing walk. A reference subject
proves joint satisfiability. This excludes contradictory premise packages but
does not establish either premise for a deployed application.

The closed proofs do not depend on SHA collision resistance, honest majority,
fair network delivery or correct signatures for **amount safety**. Arbitrarily
permissive scripts can authorize theft in the model, but they cannot bypass the
UTXO amount and coinbase checks. The bundle proves the recognized-key tapscript
verification/budget predicate and now extracts the concrete signature check from
an accepted native Taproot key-path transaction input. This is conditional on
active witness/Taproot flags and a unique UTXO. Cryptographic unforgeability is
not certified.

## Semantic checks

| Area | Review result |
| --- | --- |
| Subsidy | Integer satoshis, 210,000-block halvings, 64-shift guard, zero from halving 33. Prefix sums are proved bounded for every height, not merely a computed list of sample rewards. |
| Global cap | The chain's allowance is proved equal to its subsidy prefix minus the genesis subsidy. Replay derives the UTXO bound from transaction conservation and coinbase inequalities. The allowance is not a freely assumed invariant. `replay_exact_supply` refines the bound into an exact equality with per-block burns and unclaimed reward; it does not address coin identity. |
| Compact target | Sign and overflow use the post-shift mantissa, including small-exponent negative zero. Overflow values are retained as naturals and rejected, rather than treated as valid wrapped targets. Four independent Core retarget vectors pass. |
| Retarget | Mainnet interval 2016; last minus first timestamp spans 2015 gaps. Signed elapsed time is clamped to one-quarter/four-times two weeks, then integer division, powLimit and compact rounding apply. No testnet/signet/regtest mode is claimed. |
| Proof of work | The hash is computed by the selected header function, not a submitted `valid` flag. Required `nBits` is checked separately from claimed PoW. Actual genesis SHA256d and PoW are kernel-checked. |
| Inputs | 32-bit output indexes, null-input rejection, removal before output creation, available coins, 100-block coinbase maturity, the selected Script checker, aggregate money range and nonnegative fees. Duplicate input, replay and overspend regressions reject. |
| Script context | The generic interface receives height, parent MTP, candidate block hash and the pre-spend UTXO. The concrete checker derives the full ordered spent-output vector and uses the actual transaction, index and coin. This supplies all-input Taproot sighash context and historical flags. |
| Coinbase order | Coinbase outputs enter the UTXO before ordinary transactions, as in Core. A same-block spend fails maturity. Reward overpayment is checked after actual fees have been derived; underclaiming is allowed. |
| Locks | Absolute locks use strict comparison unless every sequence is final; BIP113 switches from block time to parent MTP at the mainnet CSV height. Relative locks use coin height or the preceding block's MTP, mask/type/disable bits and 512-second granularity. Boundary equality is tested. |
| Headers | Parent hash, required target, PoW, greater-than-MTP, admission-time future limit, mainnet minimum version heights and signed-Core-height range. The fixed future-time bound is a node admission parameter, not an eternal chain property. |
| Serialization | Explicit endianness and field widths, witness-excluding txid and witness serialization with marker/flag, CompactSize and 80-byte headers. Wire parsing rejects nonminimal counts, invalid witness records, out-of-range amounts and trailing data. Accepted bytes are checked against canonical serialization; a generic header roundtrip is proved. General transaction/block completeness is now proved for the explicit representable domain. |
| Merkle/witness | Odd-leaf duplication is distinguished from preexisting equal pairs. Witness commitments use a zero coinbase witness leaf, 32-byte reserved value and the last matching output. Commitment-free unexpected witness data is rejected. General algorithm/refinement proofs remain incomplete. |
| Fork choice | Entire branches replay from the anchor before work comparison. Invalid candidates cannot replace a tip. Most-work selection and delivery-order agreement on the maximum work are proved; tie agreement on a branch is not claimed. |
| Reorganization | Replaying a competing branch never starts from the orphaned tip's UTXO. The long demo spends a mature output on two different branches, rejects both spends together, and shows that the stronger branch removes the earlier payment. |
| Network | Any finite population of validating full nodes; arbitrary candidate delivery, suppression, reordering and duplication. The environment does not bypass the node verifier. Arbitrary memory corruption of those nodes is outside this model. |
| Connected mining growth | Actual candidate validation and network delivery imply work growth per successful discovery; a fresh finite-seed experiment derives a lower-tail bound under local finite-horizon coverage. Complete dissemination separates attempts. No adversarial hash-budget or concurrent bounded-delay refinement is claimed. |
| Isolated race probability | Every finite-horizon recurrence is derived from a normalized PMF of independently sampled winners. The bound follows from a harmonic function. A proved prefix/measure bridge extends it to the actual infinite hitting event; a separate positive lower bound prevents a false deterministic-finality interpretation. |

## Explicit incompleteness

The model is not extensionally equivalent to Bitcoin Core. Outstanding differences
include full specification/security proofs for the implemented Script and
signature/sighash rules, full C++ parser/encoder correspondence, historical BIP30 exceptions and complete activation
history. Core's syntactic unspendable-output pruning is now implemented, with exact
burn accounting and preserved output indexes. This still does not decide whether
every retained script is satisfiable. Natural cumulative work also omits Core's
256-bit wraparound
semantics. Retarget encoding has checked fixtures and arithmetic bounds, not a
machine-checked C++ equivalence theorem over every possible input.

The SHA256 implementation has genuine kernel-computed vectors and independent
runtime tests. That establishes those computations, not an all-message proof of
FIPS correspondence or cryptographic hardness. The wire service now decodes
arbitrary byte candidates before the replay verifier;
the concrete realization uses the implemented Script checker. The generic service
also admits other explicit implementations; amount safety is not an ownership proof.

Most significantly, the mining walk is not yet connected to the node/network
model. It assumes a known **actual** deficit, IID discoveries, fixed difficulty,
a single common honest branch and an aggregate attacker share below one-half.
It counts ties as success. The finite-horizon theorem now extends to the actual
infinite hitting event.
The extension proves prefix-law agreement and absorption on supported prefixes,
then uses continuity from below; no eventual-probability bound is assumed.
Observing six confirmations does
not by itself establish deficit six: the attacker may have accumulated hidden work.

No common-prefix, chain-growth, chain-quality, strategic mining optimality,
coalition-proof equilibrium or unconditional censorship-resistance theorem has
been proved. An indefinite partition can produce valid disagreeing tips; a valid
reorganization can reverse a payment. These are demonstrated boundaries rather
than absent proofs of true unconditional statements.

## Validation evidence

Focused build, 54 named base Bitcoin regressions (69 safe declarations), 28 Script
primitive/counting regressions and 19 concrete execution regressions, SHA256
padding vectors against Python hashlib, the actual genesis header, and the
100-block maturity/conflicting-spend demo pass. Both deployment policies accept
their matching package and reject the independently banned premise.

The full validation and imported-proof kernel recheck are recorded in
[the validation record](../../VALIDATION.md),
[full workflow output](../../review/validation.txt), and
[kernel recheck output](../../review/kernel.txt).
The source manifest and generated protocol/module catalogs identify the audited
inputs. Logical dependencies are limited to `propext`, `Classical.choice` and
`Quot.sound`; no added axiom, `sorry`, native-decision axiom, or handwritten unsafe
or partial implementation is used.

## Concrete Script and signature boundaries

| Area reviewed | Finding and evidence | Remaining boundary |
| --- | --- | --- |
| Block context | `connect` passes the candidate header hash through `executeTransactions`; the concrete checker uses height/hash flags and the pre-transaction UTXO. `spentOutputs` constructs the entire input-ordered output vector. | Historical BIP30 overwrite exceptions and full historical replay are still absent. |
| Script execution | The fuel-free `Evaluation` relation requires actual decoding and actual instruction transitions. Decoder progress supplies sufficient fuel. The stack-bound theorem requires the initial bound. | These theorems relate two descriptions of the Lean evaluator, not every C++ execution. |
| Upgrade behavior | OP_SUCCESS scanning precedes initial stack limits. Future key types retain their consensus upgrade behavior but pay the signature budget. | A claim that every accepted witness obeys ordinary execution stack limits would be false for upgrade paths; no such claim is made. |
| Recognized tapscript keys | A successful nonempty check with a 32-byte key entails the concrete Schnorr check and an exact 50-unit budget cost. The theorem is symbolic in the transaction, script, key and state. | It does not make a fresh valid signature impossible. Empty signatures and future key types have different specified behavior. |
| Taproot key-path transactions | Every accepted input has a successful checker call on a mature original coin. For a unique UTXO, native 32-byte v1 output and active witness/Taproot flags, a key-path spend entails the concrete Schnorr check on that transaction's sighash and ordered spent outputs, with or without a marked annex. | Other policies need their own extraction proofs. Hash-type semantics, cryptographic correspondence and unforgeability remain separate. Pre-activation and wrapped v1 upgrade paths are excluded. |
| Script numbers | Both signed-number roundtrip directions, encoder minimality/injectivity, uniqueness of minimal representations and exact encoded-operand length acceptance are proved for arbitrary integers/byte strings in the stated domain. | The reverse direction requires minimal bytes. Unbounded Lean integers are not arbitrary C++ machine integers; consensus operand limits remain explicit. |
| UTXO pruning | `verify_unspendable` rejects any unlocking data for leading-OP_RETURN or oversized locking scripts. The transaction accounting already separates pruned value from fees. | Retained outputs need not be satisfiable; pruning is not a general satisfiability decision procedure. |
| Legacy SINGLE API | The main signature-hash wrapper already returned constant one correctly. The exposed preimage helper previously constructed an artificial message for the exceptional case. It now returns `none`; a regression connects this to the unchanged constant digest. | This does not claim constant one is outside SHA256d's mathematical image. The algorithm simply hashes no message in this branch. |
| Signature arithmetic | The verifier uses explicit residues, public-key/range/curve checks and concrete ECDSA/Schnorr operations. Binary modular exponentiation is proved equal to mathematical modular exponentiation for every modulus. | Group laws, executable group correspondence, unforgeability and side-channel properties are not established by these results. The later bounded-certificate increment separately proves primality of both moduli. |
| Independent computation | Pinned Core/BIP vectors and OpenSSL/hashlib-generated fixtures exercise signatures and sighashes. Concrete UTXO integration checks amount/output mutations, fees and replay rejection. | Finite comparisons are not all-input correspondence proofs. Fixtures supply UTXOs; they do not establish historical chain acceptance. |
| Monetary safety | The generic proofs remain parametric; a theorem specializes them to every adaptive byte-level client of `Concrete.primitives`. | Monetary conservation does not establish ownership, settlement finality, network progress or mining incentives. |
| Logical trust | Every production module is explicitly imported by the umbrella. Recursive axiom auditing covers safe declarations and dependencies, including private helpers by defining module. | Native fixture execution additionally uses the compiler/runtime; cryptographic security is not a consequence of a successful computation. |

Both secp256k1 moduli have kernel-reconstructed primality proofs in
`SecpPrimes`, using the bounded evaluator in `ModularCertificate`. These do not
prove curve cardinality, generator order or executable group correspondence.
The [open-obligations guide](BITCOIN_OPEN_OBLIGATIONS.md) records the remaining
authorization, historical-consensus, mining/network and operational work.
