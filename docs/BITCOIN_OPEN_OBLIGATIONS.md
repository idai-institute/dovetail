# What remains incomplete in the Bitcoin development

This describes the model after concrete Script/signature execution and block-context wiring. The
[audit](BITCOIN_AUDIT.md) records the implemented rules and evidence. An open
obligation is not a theorem accepted using an unfinished proof: the audited
certificate only claims the properties that have actually been proved.

## Transaction authorization

`Concrete.primitives` supplies an executable Script checker, using the actual
transaction, input index, pre-spend UTXO and candidate block hash. Legacy, P2SH,
witness-v0 and Taproot spend paths, legacy/BIP143/BIP341 signature messages,
ECDSA/Schnorr checks, historical flags and execution budgets are implemented.
The general `Primitives` interface remains available for other realizations;
using a permissive callback there still gives monetary safety without ownership.

The implementation passes the pinned Core Script acceptance/rejection scenarios
and independent signature fixtures. A fuel-free instruction relation is proved
equivalent to the executable evaluator when supplied sufficient fuel. Stack bounds,
semantic unspendability of pruned outputs, and modular exponentiation correctness
are proved. None of these establishes unforgeability or universal Core equivalence.

What remains is substantial: prove that executable affine arithmetic implements
the intended elliptic-curve group and that verifiers and sighashes agree with their
specifications for every input. Both secp256k1 moduli now have closed primality proofs in `SecpPrimes`.
`ModularCertificate` supplies a proved, bounded modular-power evaluator for their
Lucas/Pratt certificates. Curve cardinality, the generator's order and the
correspondence between executable operations and the mathematical group remain
open. The concrete verifier does not depend on a primality axiom.

`transaction_checked_input` in
[`TransactionAuthorization`](../Dovetail/Consensus/Bitcoin/TransactionAuthorization.lean)
now connects every input
of a successful transaction to a mature coin in its original UTXO and the
successful checker call at that input's actual index. With a unique UTXO, active
witness/Taproot flags, a native 32-byte witness-v1 program and a key-path witness,
`Script.transaction_keyPath_authorized` extracts the concrete Schnorr predicate
on the signature hash of that same transaction and its ordered spent outputs.
It covers both an absent annex and a marked annex, and proves the unlocking
script is empty. The signature's hash type controls which fields are committed;
the theorem does not assert that every hash type commits every field.

Authorization extraction for other output policies remains open. An adversary's
inability to produce a fresh valid signature needs an explicit cryptographic
experiment and security assumptions or reduction. Some valid policies
deliberately allow anyone to spend,
and future Taproot key/leaf versions have specified upgrade behavior. No universal
single-owner property can be inferred from a general Script checker.

`ScriptNumberRoundtrip` now proves both signed-number roundtrip directions:
decoding an encoded arbitrary integer recovers its value, and re-encoding a
decoded minimal byte string recovers its bytes. It also proves encoder
injectivity, minimality, uniqueness of minimal representations, and that a
fresh encoding passes the numeric reader exactly when it fits the length limit.
All-input hash-standard correspondence remains open. Runtime acceptance/rejection
tests do not prove exact Core error-code
classification, performance bounds, or resistance to implementation side channels.

## Algorithm and serialization correspondence

For a successfully decoded transaction or block, we prove that serialization
recovers the exact input bytes. The decoder actually checks that equality. We
also have a general header roundtrip theorem independent of this guard.

General transaction/block parsing completeness is now proved for representable
candidates: inputs are nonempty, vector and payload lengths fit the decoder's
limits, and output amounts fit the monetary range. Prefix parsing preserves any
suffix; exact decoding roundtrips under the four-million-byte cap. Encoding is
injective on that domain. A further theorem proves identical node state and
admission results for serialized and structured submissions.

Those results connect the Lean encoder and parser. Agreement with every relevant
Bitcoin Core serialization/deserialization behavior is still a separate
correspondence task; unrestricted Lean objects outside the stated bounds need
not be accepted.

Likewise, independent SHA256 and retarget fixtures test concrete computations.
They do not establish agreement with FIPS or Core for every input. General
algorithm specifications and refinement proofs remain open. Cryptographic
hardness is separate from algorithm correspondence.

## Historical consensus

The model implements selected mainnet activation heights and now includes Core's
two explicit Script-flag exception hashes. It does not reproduce all historical
acceptance behavior. In particular, the fresh-transaction-ID rule has no BIP30
historical exceptions. Handling those cases requires reproducing their UTXO
overwrite effects while preserving correct monetary accounting.

Other representation differences include unbounded natural cumulative work in
place of Core's 256-bit representation. A theorem about our arithmetic cannot
silently be treated as a theorem about wrapping arithmetic. The current model is
not a complete historical-mainnet validator or a verified C++ implementation.

## Mining, network behavior and settlement

Three developments exist. The connected growth result below does not yet refine the isolated catch-up race:

- Validating nodes accept delivered branches only after replay and select greater
  cumulative work. Monetary safety holds under arbitrary candidate delivery,
  suppression, reordering and duplication.
- A connected finite experiment samples candidates on actual node tips, calls
  `connect`, and delivers discovered branches using the existing network transition.
  Under complete dissemination between attempts and a finite local candidate-coverage
  premise, it proves a lower-tail bound for delivered chain work at every node.
  The [mining growth guide](BITCOIN_MINING.md) states the model and bound precisely.
- An isolated mining experiment independently samples each block winner, with
  aggregate attacker share `q`, fixed difficulty and a common honest branch.
  From actual deficit `z`, zero is absorbing and reaching a tie counts as success.

For `q < 1/2`, the second development proves

\[
  \Pr[\exists t,\; Z_t=0]
    \le \left(\frac{q}{1-q}\right)^z.
\]

This is a theorem about an actual infinite path measure. The finite-prefix law,
absorption and transfer to the infinite hitting event are already proved. The
remaining gap is its relationship to mining and network execution.

The connected experiment permits adaptive memory, candidate construction and
rushing branch deliveries, but it does not charge adversarial messages to a
hash-query budget or implement a consistent random oracle. Complete dissemination
between attempts is stronger than bounded-delay concurrent mining. Those refinements,
private block-tree reachability and hash-resource constraints remain to be defined
and connected to common-prefix and settlement arguments. Merely adding
an assumption that the desired common-prefix or settlement bound holds would
leave the main task unproved.

Observed confirmations are also different from actual deficit. In a
fixed-difficulty illustration, an honest branch six blocks beyond a fork and a
hidden attacking branch five blocks beyond that fork differ by one block. A
merchant observing the six honest blocks does not know the hidden branch is
empty. Settlement analysis must model that observation and hidden progress.

The main missing network properties are:

- **Common prefix:** after removing a specified number of recent blocks, an
  honest node's earlier chain is a prefix of another honest node's later chain,
  except with a bounded failure probability.
- **Chain growth:** a finite, fully disseminated epoch model now has a delivered
  work lower-tail theorem. Growth over real time with concurrent mining, bounded
  message delays and concrete hash-resource assumptions remains open. It does
  not imply a chain-length rate without a per-block upper work bound.
- **Chain quality:** sufficiently long chain segments have a proved bound on
  adversarial contributions under the selected model.

No unconditional agreement under indefinite partition or permanent finality
claim is intended. Checked partition and reorganization examples already show
why those unconditional statements would be false in the current model.

## Mining incentives and coalitions

An attacker having minority block-winning share is a resource condition, not an
equilibrium theorem. It does not establish that miners prefer honest publication
or that a coalition cannot improve its payoff by withholding blocks.

A substantive mining game still needs strategy spaces and payoffs derived from
execution: accepted rewards and fees, mining costs, orphaned work, and the scope
of any external gains. Honest-mining optimality, selfish-mining results and
coalition resistance can then be investigated for that game. They cannot be
promised for every environment or utility function. Dovetail has general game and
coalition definitions, but they have not been instantiated and proved for this
Bitcoin development.

## Operational execution

The reference node replays complete candidate branches from genesis with a fixed
admission clock. It does not yet have a refinement to incremental block storage,
undo records, persistent recovery, moving clocks, orphan handling or P2P execution.
These are necessary for a verified deployed node. They are less central to the
present theoretical-protocol target, provided the execution abstraction remains
explicit.

## Assumptions and the trusted boundary

The model certificate has no external-premise dependencies. Its audited logical
dependencies are the permitted Lean foundations `propext`, `Classical.choice`
and `Quot.sound`, with no added correctness axioms or unfinished proof terms.

Deployment arguments use two separately bannable assumption packages: agreement
with the node evaluator's execution laws, and agreement with the isolated mining
experiment's finite endpoint laws. These are typed predicates, not new Lean
axioms. A reference subject establishes their joint satisfiability; a deployed
system still has to establish conformance.

The finite-endpoint package does not export the infinite-event theorem for an
external process. Endpoint marginals alone do not determine a joint path law or
prove absorption. Nor does either package close the missing network-to-race
connection or establish cryptographic unforgeability for Bitcoin Script.
