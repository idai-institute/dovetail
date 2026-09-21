# Bitcoin consensus formalization

This is an executable, partially realized Bitcoin consensus model with Lean
proofs. It is **not a verified Bitcoin Core implementation or a production node**.
The reference is Bitcoin Core v30.0, commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`. This pins semantics; it is not a
recommendation to install that release.

The implementation is in [Consensus/Bitcoin](../Dovetail/Consensus/Bitcoin/).
The older [Blockchain example](../Dovetail/Examples/Blockchain.lean) is a
different authenticated-validator protocol.

## Deterministic rules and proofs

- [Arithmetic](../Dovetail/Consensus/Bitcoin/Arithmetic.lean): integer satoshi
  subsidies, compact targets, target validation, proof-of-work comparison,
  cumulative-work contributions and mainnet retarget arithmetic.
- [Supply](../Dovetail/Consensus/Bitcoin/Supply.lean): the finite sum of subsidies
  at **every height**, grouped into epochs. The scheduled maximum including
  genesis is 2,099,999,997,690,000 satoshis; subsidies are zero from height
  6,930,000 onward.
- [UTXO](../Dovetail/Consensus/Bitcoin/UTXO.lean): actual ordered input removal,
  coinbase maturity, fees, amount bounds, fresh transaction identifiers, unique
  output keys, absolute locks and sequential dependent transactions. Successful
  transactions satisfy `balance(after) + fee = balance(before)`.
- [Locks](../Dovetail/Consensus/Bitcoin/Locks.lean): BIP68 relative height/time
  locks, disable/type bits, 512-second granularity, and BIP34 height encoding.
- [Chain](../Dovetail/Consensus/Bitcoin/Chain.lean): parent linkage, required
  difficulty, median time, admission-time future bound, version heights,
  coinbase limits, body checks and full replay. The allowance is proved equal
  to the height-indexed subsidy schedule; it is not an arbitrary safety budget.
- [ForkChoice](../Dovetail/Consensus/Bitcoin/ForkChoice.lean): validate then
  compare cumulative work, retain the incumbent on ties, and replay competing
  branches from genesis. Selected work never decreases; every valid received
  candidate's work is bounded by the final selection. Every adaptive DSL client
  preserves validated state and monetary safety.

## Probability theorem

[MiningRace](../Dovetail/Consensus/Bitcoin/MiningRace.lean) samples an actual PMF
of independent block winners. From deficit `z > 0`, an attacker win decreases
the deficit by one and an honest win increases it by one. Zero absorbs and
counts a tie as attacker success. For attacker share `q < 1/2`, every finite
horizon `t` satisfies

\[
  \Pr[\text{catch up within }t\mid Z_0=z]
  \le \left(\frac{q}{1-q}\right)^z.
\]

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

`Primitives` contains raw functions, without embedded proofs, for header and
transaction hashing, Merkle roots, Bitcoin Script/signature evaluation,
serialization-dependent block weight/sigop counting, and witness commitments.
These functions define which blocks the modeled node accepts. Amount safety
is proved for **every** such instantiation, including permissive script checks;
authorization and equivalence to Bitcoin Core are not thereby established.

Still missing: the complete byte parser/serializer and canonicality checks;
SHA256d, ECDSA/Schnorr and script realization; all historical consensus
exceptions (including BIP30 exceptions and soft-fork deployment details);
network/storage code; and a probabilistic network model linking hash queries,
delay, forks and attacker scheduling to common prefix, chain growth and chain
quality. No permanent deterministic finality, unconditional availability,
privacy, or coalition-proof economic equilibrium is claimed.

The current local tie policy is explicit; it does not reproduce every Bitcoin
Core candidate-ordering and invalidation detail. The service captures a fixed
admission-time clock bound and accepts complete candidate branches; block
download, orphan queues, incremental undo storage and moving clocks are not
implemented. Natural monetary amounts model decoded nonnegative values; an
adapter must reject negative and out-of-range wire integers.

## Reference and validation

Primary reference functions: [pow.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/pow.cpp),
[arith_uint256.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/arith_uint256.cpp),
[chain.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/chain.cpp),
[tx_verify.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/consensus/tx_verify.cpp),
[validation.cpp](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/validation.cpp), and
[mainnet parameters](https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/kernel/chainparams.cpp).
These were inspected as specifications; their correspondence to Lean is
reviewed manually, not proved by a C++ refinement theorem.

[Bitcoin regressions](../tests/BitcoinRegressions.lean) include Core's four
published retarget fixtures, genesis target/work checks, invalid target cases,
maturity boundaries, duplicate inputs, replay, overpayment, failed scripts and
strict absolute lock boundaries. Run:

```sh
lake build Dovetail.Consensus.Bitcoin.ForkChoice Dovetail.Consensus.Bitcoin.MiningRace
lake env lean tests/BitcoinRegressions.lean
```

Integration, additional adversarial scenarios and the full repository audit
are being completed. Focused build and regression results are recorded in the
implementation commits; this paragraph will be replaced by the final audit.
