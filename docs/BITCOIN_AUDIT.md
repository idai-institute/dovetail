# Bitcoin implementation and proof review

Reviewed on 2026-09-21 against Bitcoin Core v30.0 commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`. The [guide](BITCOIN.md)
links the exact reference files and describes the supported commands.

This review distinguishes correctness **inside the Lean model**, tested
correspondence of concrete algorithms, and unfinished correspondence to Bitcoin.
It is not an independent external security assessment.

## Proof statements and assumptions

The bundle contains 59 named requirements. Its certificate and established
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
UTXO amount and coinbase checks. An end-to-end cryptographic ownership guarantee is not certified; the bundle
does prove the recognized-key tapscript verification and budget predicate.

## Semantic checks

| Area | Review result |
| --- | --- |
| Subsidy | Integer satoshis, 210,000-block halvings, 64-shift guard, zero from halving 33. Prefix sums are proved bounded for every height, not merely a computed list of sample rewards. |
| Global cap | The chain's allowance is proved equal to its subsidy prefix minus the genesis subsidy. Replay derives the UTXO bound from transaction conservation and coinbase inequalities. The allowance is not a freely assumed invariant. |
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
| Probability | Every finite-horizon recurrence is derived from a normalized PMF of independently sampled winners. The bound follows from a harmonic function. A proved prefix/measure bridge extends it to the actual infinite hitting event; a separate positive lower bound prevents a false deterministic-finality interpretation. |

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
primitive/counting regressions and ten concrete execution regressions, SHA256
padding vectors against Python hashlib, the actual genesis header, and the
100-block maturity/conflicting-spend demo pass. Both deployment policies accept
their matching package and reject the independently banned premise.

The full validation and imported-proof kernel recheck are recorded in
[the validation record](../VALIDATION.md),
[full workflow output](../review/bitcoin-primes-validation.txt), and
[kernel recheck output](../review/bitcoin-primes-kernel.txt).
The source manifest and generated protocol/module catalogs identify the audited
inputs. Logical dependencies are limited to `propext`, `Classical.choice` and
`Quot.sound`; no added axiom, `sorry`, native-decision axiom, or handwritten unsafe
or partial implementation is used.

## Next proof-development steps

1. Prove correspondence with the pinned C++ parser/encoder and strengthen specification
   and authorization proofs for the implemented Script/signature/sighash machine. Contextual legacy/P2SH/witness-v0
   sigop accounting is now concrete and connected to accepted UTXO execution.
2. Add a hash-query/mining model with resource-bounded adaptive coalition
   strategies, private block trees, explicit message delays and honest miners.
3. Prove the node's refinement into that model, then common prefix, growth and
   quality under explicit network and hash-power assumptions. Derive merchant
   settlement risk from its actual observation process.
4. Refine full replay into incremental chain storage/undo and persistent node
   execution; add economic payoffs only when their strategic model is explicit.

These require additional definitions and substantial proofs, rather than stronger
logical axioms. Dovetail's existing probabilistic, controller and temporal
foundations can host them; the connections have not been built in this extension.

### Continuation review

The wire decoder's byte-integrity guarantee comes from an executed canonical
re-encoding check. It is soundness, not an unproved claim of parser completeness.
A separate generic header roundtrip and bounded little-endian inverse are proved.
The fixture suite passes 120 Core transaction encodings and 10 testnet blocks,
with hashes/Merkle roots checked and 14 malformed streams rejected. None of these
checks establishes Script validity or historical mainnet acceptance.

The generic infinite-event theorem requires an absorbing predicate proved from
transition support. In Bitcoin's race the concrete zero transition supplies that
proof. The infinite process is constructed using the existing Ionescu–Tulcea
backend; its finite prefix and endpoint laws are proved to agree with PMF execution.
The external finite-endpoint-law package does not export the infinite claim,
because marginal equality alone would be insufficient. Network refinement is
still an explicit missing obligation.


### Contextual counting review

The new `ScriptSyntax` and `Sigops` modules replace the supplied counter. Decoder
progress and `count_specification` rule out undercounting through insufficient
fuel. `execution_sigops` connects the counting pass to actual accepted UTXO
transitions, including same-block dependent spends; `connect_sigop_limit` enforces
the concrete block limit. The new 22 focused regression theorems and all 36 safe
regression declarations pass, along with the complete repository validation and
independent kernel audit (8,881 safe production declarations). Taproot execution
budgets and Script authorization remain open. See [the explanation of remaining
obligations](BITCOIN_OPEN_OBLIGATIONS.md).


### Parser completeness review

`WireRoundtrip` proves general transaction and block prefix parsing, exact-decoder
roundtrips under the byte cap, and encoding injectivity. Its representability
premises are explicit input-count, vector-size and amount conditions, with no
parser-success premise. Legacy/witness handling is proved by cases on actual
witness presence; witness reconstruction restores all original input fields.
`submit_encoded` connects the serialized and structured node entry points.
The five additional regression theorems show representability of legacy and
witness fixtures, arbitrary-header mixed-block parsing, and exclusion of empty
inputs and overflowing amounts. This is a Lean encoder/parser correspondence
proof; equivalence with Bitcoin Core remains a separate obligation.


## Script-primitive increment and resource failures

`ScriptNumbers` adds signed-magnitude conversions, minimality checks, numeric
input limits and truth conversion. Its symbolic proofs establish the unsigned
magnitude inverse, exact reader acceptance, magnitude bounds, the four-byte
operand range, and arbitrary-length negative-zero behavior. `ScriptHash` adds
SHA-1, RIPEMD-160 and HASH160 with output-width proofs. Independent runtime
fixtures cover hash padding boundaries and signed-number representations.
These components do not constitute a complete Script machine or authorization
proof. Full signed-number inverse and external algorithm correspondence remain
open, alongside the previously documented Script/signature obligations.

Unverified secp256k1 primality reconstruction is preserved in
`experiments/bitcoin-secp/`, outside production imports and audit counts.
Terminal scopes recorded OOM kills during unbounded attempts; all subsequent
local proof work uses an enforced 2 GiB process-tree budget with no swap.
The wrapper's isolation check is recorded in `review/build-resource-limits.txt`.

The complete workflow and independent kernel recheck pass for this checkpoint:
218 production modules, 22 manifests, 352 requirements (50 Bitcoin), and 9,049
safe declarations. Evidence is in `review/bitcoin-primitives-validation.txt` and
`review/bitcoin-primitives-kernel.txt`. The generated module/protocol indexes
have been refreshed against the current source fingerprint.


## Concrete Script and signature increment

The production modules now contain concrete signature messages, curve arithmetic,
ECDSA/BIP340 verification, Script evaluation and spend-path selection. The full
block executor passes the candidate hash to select the historical flags, and
`Concrete.primitives` supplies actual spent outputs to signature verification.
The generic monetary proofs remain valid for every primitive implementation; the
concrete byte-service theorem explicitly specializes to this implementation.

New symbolic results establish modular exponentiation correctness, sufficient-fuel
execution equivalence, stack bounds and semantic unspendability of pruned outputs.
Independent Core and cryptographic fixture comparisons cover finite cases, not
all-input equivalence or unforgeability. The earlier descriptions of an unimplemented
interpreter describe previous checkpoints. Current unresolved work is listed in
[the open-obligations guide](BITCOIN_OPEN_OBLIGATIONS.md).


## Bounded primality-certificate reconstruction

The original expensive reconstruction path is superseded by `ModularCertificate`
and `SecpPrimes`. The helper proves its modular-power evaluator correct for every
modulus and accumulator under the explicit exponent/fuel bound. Kernel evaluation
then checks the complete Lucas/Pratt chains for the actual `p` and `n` constants.
The standalone reconstruction and recursive audit pass with imported-proof trust
disabled, inside the unchanged 2 GiB limit; see
[`bitcoin-bounded-primes-kernel.txt`](../review/bitcoin-bounded-primes-kernel.txt).

This discharges primality, not curve cardinality, generator order, group-operation
correspondence or signature unforgeability. The earlier unbounded attempts remain
archived as failed reconstruction methods, rather than unresolved arithmetic claims.


The final complete workflow and independent kernel recheck both pass: 227 production
modules, 361 requirement checks (59 Bitcoin), and 9,798 safe declarations. The
[validation record](../VALIDATION.md) links the full outputs and preserved earlier
checkpoints. The successful primality reconstruction finishes the attempt started
before the user's 17:30 cutoff; the broader objective remains incomplete.
