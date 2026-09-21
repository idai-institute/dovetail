# What remains incomplete in the Bitcoin development

This describes the model after the contextual sigop-counting, parser-completeness, and Script-primitive increments. The
[audit](BITCOIN_AUDIT.md) records the implemented rules and evidence. An open
obligation is not a theorem accepted using an unfinished proof: the audited
certificate only claims the properties that have actually been proved.

## Transaction authorization

The UTXO executor supplies the transaction, input index and actual spent coin to a
Script checker. The outer checker also receives the pre-transaction UTXO, height
and parent median time. The checker remains a function parameter.

For example, a checker that always returns true permits an unauthorized transfer
of an existing coin. The amount-conservation proof still holds: theft need not
create money. Thus the proved supply cap does not imply that only the owner can
spend an output. Outputs are governed by scripts, which can express conditions
other than a single owner's signature.

Closing this gap requires the Script machine, legacy/P2SH/SegWit/Taproot spending
rules, exact signature-message construction, and concrete ECDSA/Schnorr checking.
Authorization properties then need to be stated for particular output policies.
Cryptographic unforgeability is a further security assumption or reduction in an
explicit adversary experiment; implementing a verifier does not prove it.

Instruction decoding and contextual legacy/P2SH/witness-v0 sigop counting are now
implemented. Counting follows actual accepted UTXO transitions, and accepted
blocks satisfy the concrete limit. This does not execute scripts or implement
Taproot's separate execution budget. The computed historical flags currently
control counting; they must also reach the completed Script interpreter.

Signed-magnitude numbers, truth conversion and SHA-1/RIPEMD-160/HASH160 are now
available as executable components, with numeric bounds and hash-width proofs.
They do not close this authorization gap. Full signed-number roundtrips and
all-input hash-standard correspondence remain open. The secp256k1 prime
certificate attempts remain unverified experiments outside the audited library;
no curve or signature verifier is obtained from them.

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

Two developments exist, with no proved refinement connecting them:

- Validating nodes accept delivered branches only after replay and select greater
  cumulative work. Monetary safety holds under arbitrary candidate delivery,
  suppression, reordering and duplication.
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

A connected experiment must include bounded hash queries, honest mining,
adaptive coalition strategies, private block trees and message delivery. It must
derive the relevant probabilistic behavior from those definitions. Merely adding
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
- **Chain growth:** honest chains gain a specified amount of length or work over
  an interval, under explicit resource and delivery assumptions.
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
connection or establish Bitcoin Script authorization.
