# Bitcoin consensus formalization

For a mathematical introduction with worked examples, read
[Bitcoin in Dovetail](BITCOIN_GUIDE.md), available as a
[37-page PDF](../../presentations/bitcoin-mathematical-guide.pdf).

This is an executable, partially realized Bitcoin consensus model with Lean
proofs. It is **not a verified Bitcoin Core implementation or a production node**.
The reference is Bitcoin Core v30.0, commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`. This pins semantics; it is not a
recommendation to install that release.

See [the remaining obligations](BITCOIN_OPEN_OBLIGATIONS.md) for a detailed
explanation of what incompleteness means for authorization, settlement and incentives.

The implementation is in [Consensus/Bitcoin](../../Dovetail/Consensus/Bitcoin/).
The older [Blockchain example](../../Dovetail/Examples/Blockchain.lean) is a
different authenticated-validator protocol.

## Deterministic rules and proofs

- [Arithmetic](../../Dovetail/Consensus/Bitcoin/Arithmetic.lean): integer satoshi
  subsidies, compact targets, target validation, proof-of-work comparison,
  cumulative-work contributions and mainnet retarget arithmetic.
- [Supply](../../Dovetail/Consensus/Bitcoin/Supply.lean): the finite sum of subsidies
  at **every height**, grouped into epochs. The scheduled maximum including
  genesis is 2,099,999,997,690,000 satoshis; subsidies are zero from height
  6,930,000 onward.
- [UTXO](../../Dovetail/Consensus/Bitcoin/UTXO.lean): actual ordered input removal,
  coinbase maturity, fees, amount bounds, fresh transaction identifiers, unique
  output keys, absolute locks and sequential dependent transactions. Successful
  transactions satisfy `balance(after) + fee + burnedValue(outputs) = balance(before)`.
- [Locks](../../Dovetail/Consensus/Bitcoin/Locks.lean): BIP68 relative height/time
  locks, disable/type bits, 512-second granularity, and BIP34 height encoding.
- [Chain](../../Dovetail/Consensus/Bitcoin/Chain.lean): parent linkage, required
  difficulty, median time, admission-time future bound, version heights,
  coinbase limits, body checks and full replay. The allowance is proved equal
  to the height-indexed subsidy schedule; it is not an arbitrary safety budget.
- [ForkChoice](../../Dovetail/Consensus/Bitcoin/ForkChoice.lean): validate then
  compare cumulative work, retain the incumbent on ties, and replay competing
  branches from genesis. Selected work never decreases; every valid received
  candidate's work is bounded by the final selection. Every adaptive DSL client
  preserves validated state and monetary safety. The same valid candidate
  multiset produces the same maximum work regardless of delivery order; equal-work
  branches can still disagree.
- [Network](../../Dovetail/Consensus/Bitcoin/Network.lean): any finite population of
  validating nodes, arbitrary candidate delivery, suppression, reordering and
  duplication. Every supported execution at every horizon obeys the global supply
  bound; no fairness or hash-majority premise is required for that theorem.
- [Encoding](../../Dovetail/Consensus/Bitcoin/Encoding.lean): SHA256d, 80-byte headers,
  CompactSize, normalized transactions, txid/wtxid, Merkle trees with mutation
  detection, BIP141 witness commitments and block weight.
- [Concrete execution](../../Dovetail/Consensus/Bitcoin/Concrete.lean): connects the
  executable Script and ECDSA/Schnorr verifier to actual spent outputs and
  height/block-hash flags. Legacy, P2SH, witness-v0 and Taproot spend paths use
  concrete signature-message algorithms; there is no signature callback in this realization.
- [Hash vectors](../../Dovetail/Consensus/Bitcoin/HashVectors.lean): kernel-computed
  SHA256(empty), the real genesis header hash, and its successful PoW check.
  These finite computations are not a full FIPS/Core correspondence theorem.

## Probability theorem

[MiningRace](../../Dovetail/Consensus/Bitcoin/MiningRace.lean) samples an actual PMF
of independent block winners. From deficit `z > 0`, an attacker win decreases
the deficit by one and an honest win increases it by one. Zero absorbs and
counts a tie as attacker success. For attacker share `q < 1/2`, every finite
horizon `t` satisfies

\[
  \Pr[\text{catch up within }t\mid Z_0=z]
  \le \left(\frac{q}{1-q}\right)^z.
\]

[InfiniteRace](../../Dovetail/Consensus/Bitcoin/InfiniteRace.lean) additionally proves
the same upper bound for **ever** catching up in an actual infinite path measure,
with lower bound `q^z`. The endpoint and finite hitting laws are proved equal to
the original PMF. This uses the new generic
[InfiniteEvents](../../Dovetail/InfiniteEvents.lean) bridge: supported finite prefixes
respect absorption, their measures match infinite-path cylinders, and continuity
from below transfers the bound to the countable union of hitting events.

The recurrence is derived from the PMF, and the bound is proved by induction
using a harmonic function. No assumption states the desired security bound.
There is also a lower bound `q^z` at horizon `z`, proving positive finite-margin
risk whenever `q > 0`. The coalition can contain any number of miners; its
**aggregate block-winning share**, not its identity count, is `q`.

This describes an isolated fixed-difficulty race with IID discoveries. It does
not establish a network common-prefix theorem, strategic mining optimality, or
the probability of reversing a merchant payment after observing six blocks.
The latter also requires modeling the attacker's hidden progress during those
observations. The race is not yet a refinement of the executable node model.

## Realization boundary

`Primitives` contains raw functions without correctness proofs. The concrete
`Encoding.realize` constructor fills hashing, serialization-dependent weight,
Merkle and witness operations. `Concrete.primitives` additionally supplies the
Script/signature checker. `Concrete.submitBytes` and `Wire.service Concrete.primitives now`
provide the concrete byte-level node entry points.
Amount safety holds for **every** instantiation, including permissive scripts.
That proves no inflation in the model; it does not establish authorization.
The concrete hashing code follows [FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)
and is tested against independent vectors. Hardness or random-oracle behavior of
SHA256 is not a proved consequence of implementing it.

| Missing or simplified part | Consequence |
| --- | --- |
| Script/signature specification and security proofs | Concrete execution and verifiers are implemented and fixture-tested; full curve/group and Core correspondence and end-to-end cryptographic authorization proofs remain open |
| Contextual legacy/P2SH/witness sigop counting | Implemented: instruction decoding, accurate and legacy counts, P2SH and witness-v0 costs, and evolving UTXO context. The checked limit uses this concrete counter. Taproot execution budgets are enforced separately by the concrete interpreter |
| Complete parser/encoder equivalence to Core | Wire decoding and checked canonical re-encoding are implemented; header, transaction and block completeness is proved for representable candidates; full Core correspondence is not |
| All historical activation/deployment rules and BIP30 exceptions | Not a complete validator for the historical mainnet chain; the fresh-ID rule deliberately has no historical exception |
| Core's syntactic pruning of unspendable outputs | Implemented: leading OP_RETURN or script length above 10,000 bytes. Original output indexes are preserved; burned value is tracked separately from fees in the conservation proofs |
| Core's candidate index and cumulative-work representation | Local ties retain the incumbent; work uses unbounded naturals rather than 256-bit accumulation |
| Download/orphan handling, incremental undo storage, moving clocks, persistence and P2P | Complete branches are replayed from genesis with a fixed admission-time bound |
| Adversarial hash queries, delays, honest mining and private competing trees in one experiment | No common-prefix, chain-growth or chain-quality theorem for the node/network model |
| Mining economics and adaptive strategy analysis | No selfish-mining threshold, coalition-proof equilibrium, or censorship-resistance claim |

The fixed-genesis replay is an executable reference implementation, not an
efficient Bitcoin full node. The library does not depend on a Bitcoin daemon or
submit anything to a live network. Existing Lean/mathlib dependencies suffice;
no new logical axioms or native-decision trust were introduced.

Dovetail's underlying logic can express the missing components. Completing them
requires concrete interpreters and cryptographic interfaces, a precise adversarial
mining/network experiment, and refinement/security proofs connecting the layers.
The IID race is currently a **separate experiment**, not a proved abstraction of
that network. Unconditional permanent finality and agreement under an indefinite
partition would be false targets, rather than missing Lean tactics.

## Connected finite mining growth

[`MiningGrowth`](../../Dovetail/Consensus/Bitcoin/MiningGrowth.lean) now connects
sampled block candidates to `connect`, branch replay and actual network delivery.
Given complete dissemination between attempts and finite-horizon candidate
coverage, it proves an exponential lower-tail bound on delivered chain work at
every node. It also preserves validation and the supply cap for every supported
outcome. See the [model, exact theorem and limitations](BITCOIN_MINING.md).
This does not yet connect the isolated catch-up race to network settlement.

## End-to-end example and assumptions

[Scenarios](../../Dovetail/Consensus/Bitcoin/Scenarios.lean) supplies an explicitly
synthetic hash backend for cheap adversarial executions. Small branches, tie
retention, excessive coinbase rejection, same-block maturity rejection, invalid
difficulty and partition disagreement are kernel-checked. `reorgProgram` is a
DSL client that submits one branch, submits a stronger competitor, then queries
the selected tip and UTXO. The all-client theorem applies to this program and
every other adaptive program over the same interface.

The compiled demo additionally constructs 100 accepted blocks so that its first
coinbase is mature. Alice's branch spends that output; Bob's conflicting branch
spends it differently and adds another block. Both branches validate separately;
a block attempting both spends is rejected. The stronger branch replaces Alice's
UTXO with Bob's. The long concrete trace is runtime-tested, while the generic
supply/validation proofs apply to every such execution. This trace uses synthetic
hashes and permissive scripts; the genesis calculation uses actual SHA256d.

The [71-requirement bundle](../../Dovetail/Examples/Bitcoin.lean) and
[typed audit](../../Dovetail/Examples/BitcoinAssumptions.lean) expose two independently
bannable packages:

- `node-evaluator-realization`: external execution agrees with the formal
  evaluator's complete final-state laws for every client.
- `isolated-minority-mining-model`: external race outcomes agree with the IID
  fixed-difficulty walk from a specified actual deficit. The inequality `q < 1/2`
  remains explicit in the conditional theorem.

These are predicates on raw execution laws, not Lean axioms. Neither states the
desired supply bound or probability inequality. A reference subject proves the
premises jointly satisfiable. External conformance remains a deployment obligation;
the closed model certificate has **zero external-premise dependencies**.

## Reference and validation

The [29 September proof increment](../../review/bitcoin-proof-validation.md) records
the additional six requirements and their focused checks. The
[full-workflow record](../../VALIDATION.md) covers that 264-module snapshot. The
subsequent [mining validation](../../review/bitcoin-mining-validation.md) records
five more requirements, the 267-module library audit and fresh kernel replay of
all three new mining modules. Each report states its own source fingerprint.

Primary reference functions: [pow.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/pow.cpp),
[arith_uint256.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/arith_uint256.cpp),
[chain.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/chain.cpp),
[tx_verify.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/consensus/tx_verify.cpp),
[validation.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/validation.cpp), and
[mainnet parameters](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/kernel/chainparams.cpp).
These were inspected as specifications; their correspondence to Lean is
reviewed manually, not proved by a C++ refinement theorem.

[Bitcoin regressions](../../tests/BitcoinRegressions.lean) include Core's four
published retarget fixtures, genesis target/work checks, invalid target cases,
maturity boundaries, duplicate inputs, replay, overpayment, failed scripts,
absolute/relative lock boundaries, BIP34 encoding, MTP, CompactSize and witness
rejection. The native test checks SHA padding boundaries against Python hashlib
and the maturity-respecting conflicting-spend trace. Run:

```sh
lake build Dovetail.Consensus.Bitcoin.ForkChoice Dovetail.Consensus.Bitcoin.MiningRace
lake env lean tests/BitcoinRegressions.lean
lake build bitcoin-demo
python3 tests/test_bitcoin.py
python3 scripts/dovetail.py check protocols/bitcoin-consensus.json --model-only
python3 scripts/dovetail.py check protocols/bitcoin-consensus.json \
  --strict-assumptions --claim deployment/conditional-catchup-bound \
  --allow-package isolated-minority-mining-model
```

Focused builds, kernel vectors and adversarial regressions pass. The final full
repository audit is recorded in [VALIDATION.md](../../VALIDATION.md). The detailed
Bitcoin rule comparison and proof review are in [the Bitcoin audit](BITCOIN_AUDIT.md).

### Burn accounting

`createOutputs` excludes outputs with a leading `OP_RETURN` or scripts longer
than 10,000 bytes, following Core's
[`IsUnspendable`](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/script/script.h#L571)
and [`AddCoin`](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/coins.cpp#L72).
An excluded output still occupies its original transaction output index.
For an accepted transaction the exact theorem is now

`balance(after) + fee + burnedValue(outputs) = balance(before)`.

For a block's transaction sequence, the same equality uses total fees and total
burned value. Coinbase insertion has its own burn accounting equality. A miner
cannot collect a burn as a fee: fees still subtract **all** output values from
input values. The global supply proofs continue to hold for the pruned ledger.
The pruning rule is syntactic; a retained coin need not have a satisfiable script.

Across a whole accepted branch, `replay_exact_supply` refines the supply cap into
an equality: the UTXO balance, plus value pruned as unspendable in every block,
plus reward that coinbases did not claim, plus the genesis subsidy, equals the
subsidy prefix at the chain's height. Burns are a function of the blocks alone;
each block's unclaimed reward (subsidy plus fees minus the coinbase claim) is
recorded by `replayAccounts`, which accepts exactly the chains of `replay`. This
is supply accounting, not coin identity: it does not show that one output is
never consumed twice.

### Serialized blocks and the DSL

[Wire.lean](../../Dovetail/Consensus/Bitcoin/Wire.lean) parses complete headers,
transactions and blocks. It checks minimal CompactSize widths, the 32 MiB vector
limit, fixed-width fields, amount range, witness flags and nonempty witness
records. Counts are bounded by available bytes before list allocation. Candidate
objects are capped at four million bytes. Transactions with empty input vectors
are rejected early; this decoder targets consensus candidates rather than Core's
ability to deserialize certain invalid transactions. It does not parse P2P framing.

The exact decoders reject suffix bytes and require canonical re-encoding to equal
the entire original byte string. `decodeTransaction_bytes` and `decodeBlock_bytes`
prove that accepted objects preserve those bytes. These soundness proofs use an
**executed equality check**. Separately, `littleValue_littleEndian` proves the
bounded integer inverse and `header_append` proves parsing completeness for every
header and every suffix without relying on the equality guard. General transaction/block parsing completeness is now proved for representable candidates in
[WireRoundtrip](../../Dovetail/Consensus/Bitcoin/WireRoundtrip.lean). Full Core equivalence remains open.

`Wire.api` accepts `.submit : List Bytes`, a chronological branch of serialized
blocks, and `.tip`. `Wire.service` decodes the branch and invokes the existing
replay/work verifier. `Wire.every_program_supply_cap` covers all adaptive clients
of this byte-level service. It can use the supplied `Concrete.primitives` realization
or another explicit `Primitives` implementation.

Run `lake build bitcoin-wire-demo` and `python3 tests/test_bitcoin_wire.py`.
The independent tests use 120 pinned Core transaction fixtures and 10 Core
**testnet** block fixtures, plus malformed inputs, txid/witness checks and hashes
checked against Python hashlib. They establish parsing and those computations,
not authorization or mainnet acceptance of the testnet blocks.

### Infinite law and deployment assumptions

`MiningRace.ever_catchup_bound` states
`infiniteRace q hq z everCatchup ≤ ENNReal.ofReal ((q.toReal / (1-q.toReal))^z)`
when `q.toReal < 1/2`, where `everCatchup = {path | ∃ t, path t = 0}`.
Its proof concerns the constructed infinite IID experiment. It does not merely
define “eventual probability” as a supremum of unrelated finite experiments.
The finite endpoints and finite hitting events are both connected to that measure.

The existing deployment race package describes **finite endpoint laws** and
exports a finite-horizon bound. It has deliberately not been used to infer the
new infinite-event guarantee for an external process: equal endpoint marginals
alone do not fix the joint path law or imply absorption. Applying the infinite
result externally needs a full path-law or suitable transition refinement.

### Contextual signature-operation accounting

`ScriptSyntax` decodes instructions and push lengths, recognizes script-hash and
witness templates, and computes the pinned Core mainnet flags, including its two
explicit Script-flag exception hashes. `Sigops` computes legacy, P2SH and
witness-v0 costs; it does not count opcode-valued bytes inside pushed data.
Malformed pushes end counting while retaining earlier charges. These rules track
[Core's counter](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/consensus/tx_verify.cpp#L99).

`count_specification` proves equivalence to an instruction-by-instruction counting
relation without a fuel bound. Decoder progress proves the executable fuel is
sufficient. `execution_sigops` proves that the separate counting pass charges each
accepted transaction against its actual pre-spend UTXO, including outputs created
earlier in the block. `connect_sigop_limit` proves that every accepted block's
concrete cost is at most 80,000. These are model proofs, not a machine-checked
translation of C++.

`tests/BitcoinScriptRegressions.lean` checks pushed opcode bytes, malformed pushes,
Core counting fixtures, native and wrapped witness programs, historical flag
boundaries and same-block dependent spends. Placeholder hashes and signatures
in counting fixtures do not establish authorization. The new flags currently
control both counting and the concrete Script checker; the candidate block hash
is passed through transaction execution to preserve the flag exceptions.


### General wire completeness and submission refinement

`TransactionRepresentable` requires nonempty inputs, vector/script/witness sizes
at most the decoder's 32 MiB vector limit, and output amounts within `maxMoney`.
`BlockRepresentable` requires a bounded transaction count and representable
transactions. Neither predicate mentions parser success. The prefix theorems
`transaction_append` and `block_append` consume every such object's serialization
and preserve an arbitrary suffix, covering both legacy and witness transactions.
For serialized objects at most four million bytes, `decodeTransaction_roundtrip`
and `decodeBlock_roundtrip` establish acceptance by the exact decoders. Encoding
is injective on this representable domain, independently of hash collisions.

`submit_encoded` proves that serialized representable branches produce exactly
the same node state and admission result as their structured submissions. These
results close parser completeness for the stated candidate domain. They do not
prove C++ implementation equivalence, Script validity, or cryptographic hardness.


### Script numbers and hash operations

[`ScriptNumbers`](../../Dovetail/Consensus/Bitcoin/ScriptNumbers.lean) implements
signed-magnitude byte encoding/decoding, truth conversion, minimal-encoding
checks, and a numeric reader parameterized by the permitted byte length and
minimality flag. Arithmetic operands normally allow four bytes; timelock checks
can read five. Negative zero is false even when the byte string exceeds either
numeric limit. Arithmetic results may occupy more bytes than a subsequent
numeric opcode accepts. Lean integers are unbounded here; this is not a proof
of C++ `int64_t` behavior for arbitrary inputs outside consensus operand bounds.

[`ScriptNumberRoundtrip`](../../Dovetail/Consensus/Bitcoin/ScriptNumberRoundtrip.lean)
proves signed encoding/decoding roundtrips for every integer, and the reverse
roundtrip for every minimal byte string. The encoder is injective and always
minimal; minimal representations of the same value are equal. Numeric parsing
of an encoded integer succeeds exactly when its byte length fits the selected
limit, with either minimality flag. Existing proofs cover signed-magnitude bounds
(including the four-byte operand range) and negative zero at arbitrary lengths.
Boundary regressions check sign extension, minimality, timelock-sized numbers,
deferred overflow and normalization of nonminimal negative zero.

[`ScriptHash`](../../Dovetail/Consensus/Bitcoin/ScriptHash.lean) supplies executable
SHA-1, RIPEMD-160 and HASH160, the last defined as RIPEMD-160 of SHA-256. It proves
that each returns 20 bytes. The fixture driver accepts `script-hash` and
`script-number` requests; `tests/test_bitcoin_script_primitives.py` compares the
hashes with Python's independent hash library across padding boundaries and
checks signed-magnitude cases with Python integer conversions. These runtime
comparisons are finite evidence, not all-input algorithm equivalence proofs.
No hash-hardness claim or signature authorization follows from these operations.
They are used by the concrete Script interpreter described below.

Both secp256k1 moduli have kernel-checked primality proofs, described below.
Use the [resource-limited runner](../DEVELOPMENT.md#build-resource-limits) for proof work.


### Concrete spending and its proof boundary

`SigHash` constructs legacy, BIP143 and BIP341/342 signature messages. This includes
legacy SINGLE's exceptional digest (the preimage helper returns `none` when
no message is hashed), ANYONECANPAY, legacy FindAndDelete and
code-separator handling, witness input amounts, Taproot annexes, leaf hashes and
code-separator positions. `Secp256k1` decodes keys/signatures and executes ECDSA and
BIP340 verification. `SecpArithmetic.powMod_eq` proves its binary exponentiation
computes `a ^ exponent % modulus` for every modulus, including composite ones.
No primality or unforgeability premise is inserted into that arithmetic theorem.

`ScriptMachine` gives instruction execution; `ScriptVerify` selects legacy, P2SH,
witness-v0 and Taproot key/script paths. Stack heads are stack tops. Consensus
flags and optional relay-policy flags are distinct. Tapscript checks signature
budgets, minimal IF, OP_SUCCESS and future key/leaf-version behavior. `Concrete`
connects this verifier to the evolving UTXO and actual candidate block hash.

`ScriptSemantics.Evaluation c script bytes initial final` is a fuel-free relation:
a step must decode the next instruction, execute it successfully and continue on
the remaining bytes; termination requires closed conditionals. `runFuel_iff`
proves equivalence with executable evaluation when `bytes.length ≤ fuel`.
`Evaluation.stack_bound` proves the combined main/alt stack limit, given the
initial bound. `verify_unspendable` proves that leading-OP_RETURN and oversized
locking scripts cannot verify, justifying syntactic UTXO pruning semantically.
`tapscript_signature_checked` proves that a successful nonempty CHECKSIG with a
recognized 32-byte key both passes the concrete Schnorr check and consumes exactly
50 budget units. Future key types are explicitly outside this predicate; a regression
shows they still pay the budget even though their signatures have upgrade semantics.
`Concrete.every_program_supply` specializes monetary safety to every adaptive
byte-level DSL client of the concrete realization.

[`TransactionAuthorization`](../../Dovetail/Consensus/Bitcoin/TransactionAuthorization.lean)
proves that every input of an accepted transaction was checked against a mature
coin in the pre-spend UTXO at its actual input index. For a native 32-byte
Taproot output, a key-path witness and active witness/Taproot flags, acceptance
entails an empty unlocking script and the concrete Schnorr predicate on the
actual transaction's signature hash and ordered spent outputs. The UTXO must
have unique outpoints; both optional-annex cases are covered. The signature hash
uses the signature's selected hash type, so this does not assert commitment to
every field for every hash type. See [BIP341's key-path rules](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#script-validation-rules).
This proves enforcement of the implemented predicate. Unforgeability and
all-input correspondence with the cryptographic specifications remain open.

Independent tests compare 500 Core legacy sighashes, 19 BIP340 vectors, 48 frozen
OpenSSL ECDSA checks, two BIP143 examples, seven BIP341 sighashes and all 1,212 Core
Script acceptance/rejection scenarios. Additional independently signed legacy,
witness-v0 and Taproot transactions run through concrete UTXO execution, including
output/amount tampering, fee accounting and replay rejection. The fixture generator
uses disclosed test keys and supplied UTXO contexts; this is not historical replay.
Exact Core error-code correspondence is not checked.

These are semantic theorems and finite independent tests of executable definitions.
The curve/group correspondence, cryptographic authorization experiment, full
hash/sighash/Script specification correspondence and historical exceptions remain
separate obligations. See [the remaining work](BITCOIN_OPEN_OBLIGATIONS.md).


### Primality certificates

[`ModularCertificate`](../../Dovetail/Consensus/Bitcoin/ModularCertificate.lean)
implements a tail-recursive modular-power evaluator. For `e < 2^fuel`, its
correctness theorem proves

\[
\operatorname{powerFuel}(fuel,m,acc,a,e) = (acc\,a^e)\bmod m.
\]

The certificate tactic evaluates this bounded computation in Lean's kernel;
it has no fallback that constructs enormous ordinary powers.
[`SecpPrimes`](../../Dovetail/Consensus/Bitcoin/SecpPrimes.lean) reconstructs
Lucas/Pratt certificates for the actual `Secp256k1.p` and `Secp256k1.n` constants.
These close primality of both moduli. Their certificate data is attributed to the
Apache-2.0 source recorded in the module and third-party notice; no native-decision
proof or primality axiom is imported. The bundle now includes 71 requirements.

Primality of `n` alone is not a proof that the curve or generator has order `n`.
Curve cardinality, group-operation correspondence and cryptographic unforgeability
remain distinct obligations.
