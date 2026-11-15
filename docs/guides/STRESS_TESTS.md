# Twenty protocol stress tests

This suite integrates the earlier executable exploration into the original Lean project.
Every numbered topic below has Lean definitions and checked theorems. The JavaScript
explorer remains useful for finding witnesses, comparing variants and collecting counts.
Its assertions are not part of Lean's trusted proof base.

The useful outcome is a collection of **positive claims, counterexamples and explicit
assumptions**, rather than twenty protocols all passing the same checklist. The suite
also adds the five approved framework extensions; see [EXTENSIONS.md](../theory/EXTENSIONS.md).

## How a requirement flows through Dovetail

1. Declare players or economic principals, types and information, permitted transitions,
   the environment's capabilities, primitives, utilities and the desired outcome.
2. Specify a property as a Lean proposition. Include the scheduler, corruption,
   synchrony and cryptographic assumptions in its quantifiers or premises.
3. Construct a candidate protocol. The finite examples expose actual successor functions;
   the game examples expose outcome/payoff functions and every admissible report.
4. Search outside the kernel for a strategy, invariant, ranking function or counterexample.
5. Check the proposed certificate in Lean and apply a general soundness theorem.
6. Package the theorem together with its assumptions and the precise model it concerns.

For example, the idempotent-RPC requirement is “each logical request causes at most one
effect, even across arbitrary delivery order and crash/recovery.” `rpcNext` describes
both delivery and crash transitions. Its atomic variant updates the effect and durable
marker together. An untrusted explorer proposes four states. `ExplicitMachine.check`
checks initial-state membership, successor closure and the actual `rpcSafe` predicate.
`certificate` proves the check returns true; `all_executions` then proves safety for
**arbitrarily long executions**, and `all_arena_strategies` applies it to the original
`Arena.run` semantics. The split-write variant instead has a checked bad prefix.

The JSON [coverage catalog](../../stress/coverage.json) is a navigation/requirements manifest.
It is not a verified compiler from natural-language requirements to Lean propositions.

## Quick index

| # | Example | Main Lean result | Boundary exposed |
|---|---|---|---|
| 1 | Four-player assurance | Conservation, refunds, bounded decisions, Nash/IR, coalition payoff bound, pure SPE outcome | Nash alone allows failure to coordinate |
| 2 | Vickrey auction | Finite DSIC, IR, efficient allocation; randomized unilateral report bound | A two-player coalition lowers the price |
| 3 | Posted-price trade | Dominant acceptance rule and IR | Profitable trade can be missed |
| 4 | Commit-reveal beacon | Fair four-coin XOR; penalty ≥2 makes reveal optimal, >2 makes it strict | Weak incentives can still permit bias |
| 5 | Congestion routing | Potential descent, exact pure-equilibrium characterization | Weak implementation does not imply full implementation |
| 6 | Token ring | Mutual exclusion; every periodic permutation finishes by step 41 | Unfair scheduling can stall forever |
| 7 | Concurrent increment | CAS state/return invariant; lost-update counterexample | State correctness is weaker than a full linearizability proof |
| 8 | Two-phase commit | Decision agreement, reachable blocking state | Local timeout abort can conflict with commit |
| 9 | Idempotent RPC | At-most-once effects under atomic persistence | Effect/marker split permits replay after crash |
| 10 | G-counter CRDT | Valid updates, quiescent merge, generic semilattice laws | Forged snapshots create fictitious increments |
| 11 | Fork-consistent log | General authenticated-prefix no-join theorem | Divergent branches need not converge |
| 12 | Leader election | Exact finite tail and almost-sure termination of the infinite law | Support-compatible nontermination is possible |
| 13 | Four-validator blockchain | Conditional authenticated broadcast agreement, quorum bound, ledger conservation | BFT does not imply profitable-ordering resistance |
| 14 | HTTPS, ideal 1-RTT model | Matching server token, name/nonce binding, record sequence invariant | Omitting hostname verification admits another server |
| 15 | HTTPS early data | Local-cache replay counterexample; shared atomic dedup invariant | Per-instance caches do not provide global uniqueness |
| 16 | One-time pad | Equality of actual PMF observations, alternative openings, fresh-pair privacy | Pad reuse produces distinguishable laws |
| 17 | 2-of-3 Shamir | One-share PMF privacy and two-share reconstruction over F5 | Reconstruction does not authenticate shares |
| 18 | Randomized response | Event-level DP for one, two and three releases | Reusing the one-release privacy budget fails |
| 19 | TEE wallet | Authentic rollback counterexample; guarded-store invariant | Sealing does not provide freshness or atomicity |
| 20 | Sybil subsidy | Profitable identity creation and unique finite pure equilibrium | Strategic players must be principals, not identities |

## 1. Sequential assurance

**Requirements.** Four principals each own 10 and value successful provision at 16.
The project costs 40. Require conservation, complete refunds on abort, atomic settlement,
termination within four decision rounds, honest Nash equilibrium, IR and resistance to
profitable coalitions. Also ask whether *every* equilibrium funds the project.

**Representation.** The original `Examples/Assurance.lean` is preserved: a compressed
escrow state, four sequential opportunities to pledge, decline or time out, normalized
arena transitions, private observation-based controllers and terminal utility.

**Proofs.** Existing invariant and deterministic-execution bridges establish the ledger
and honest-run properties. A uniform payoff upper bound covers every PMF of outcomes,
including correlated coalition distributions. The reduced pure extensive form has a
subgame-perfect profile exactly when all four pledge.

**Limit.** All-decline is also Nash. Full implementation of provision therefore depends
on the solution concept. The pure SPE result is not a theorem about arbitrary beliefs,
mixed sequential equilibria or malicious participation. The bound counts decision
rounds, not network latency.

## 2. Vickrey auction

**Requirements.** Four bidders; values and bids are 0, 1, 2 or 3. Allocate to the highest
bidder with lowest-index tie breaking and charge the highest losing bid. Require DSIC,
truthful IR and efficiency; test coalition resistance.

**Representation.** `Vickrey.winner`, `price` and `utility` calculate the actual outcome.
`RationalGame` allows exact finite certificates, and `toReal` connects to the existing
strategic-game definitions. `OneShot` embeds simultaneous reports and atomic settlement
in the original arena; `Integration.auction_execution` proves the utility-law connection.

**Proofs.** `dominant_truthful` quantifies over own values, all opponent reports, player
indices, ties and every misreport. `truthful_real_nash`, `individual_rational` and
`efficient` follow/check the corresponding requirements. `auction_randomized_truthful`
uses linearity to cover arbitrary randomized own reports.

**Counterexample.** Values/reports `(3,2,1,0)` give the winner utility 1. Joint reports
`(3,0,1,0)` raise it to 2 without hurting bidder 1. Thus the coalition obtains a Pareto
and transferable gain; an internal side payment can make both strictly better off.
The bounded value domain is explicit for these original `Vickrey` theorems. The newer
`AuctionMechanism` module separately supplies symbolic arbitrary-size, natural-currency
theorems and a bridge to the finite implementation.

**Operational repair.** `AuctionReports`, `Auction`, `AuctionAccounting` and
`AuctionControllers` add an ideal single-session admission service. Each authenticated
bidder has two submission opportunities; its first valid report binds. Retries, aborts,
malformed actions and silence cannot overwrite a report. Missing reports are abstention,
so an empty auction has no winner. Settlement occurs at the third enabled service step,
is final, and its derived-wallet accounting identity totals twelve units including
the seller. Materialized server balances have separate invariants.

`arena_settlement` connects deterministic contingent plans to the arena. `executePair`
uses actual substrate transitions; `actual_second_view` verifies the local information
used by arbitrary-memory controllers. `controller_reduction` connects their outcome law
to plans, and `private_memory_bound` bounds expected utility for every resulting action-pair
law. These proofs assume the declared two-opportunity service schedule and quasilinear
terminal utility; they do not cover side channels, submission fees, concurrent sessions,
or adversarial scheduling without a separate model. General `runCoalition` composition
is not the theorem being claimed by this specialized controller execution. Later modules
`AuctionPrivacy` and `AuctionIncentives` connect those guarantees to actual coalition runs.
`AuctionDisclosure`, `AuctionProcesses` and `AuctionRealization` now additionally connect
full-lifetime transcript/memory simulation, independent participant programs and a durable
reference server. `AuctionEnvironment` and `AuctionCosts` add explicit bounded-availability
and fee/holding-cost results, with outage and positive-fee participation counterexamples.
The default expanded certificate checks 34 requirements; see [the auction guide](AUCTION_PIPELINE.md)
for its typed physical-platform obligations and executable demonstration.

## 3. Posted-price bilateral trade

**Requirements.** Buyer value and seller cost range over 0..4; the posted price is 2.
Both choose accept/reject. Require dominant truthful acceptance, voluntary participation
and no negative honest utility; test efficiency.

**Representation.** `PostedPrice.utility` executes trade only if both accept. The buyer
gets `v−2` and the seller `2−c`; otherwise both get zero. The truthful rule is `v≥2` and
`c≤2`. Transfers balance by the mechanism's construction.

**Proofs.** `dominant` quantifies over both values, both opponents' choices and deviations.
`individual_rational` and `truthful_nash` are checked separately.

**Counterexample.** With value 1 and cost 0, gains from trade are positive but the buyer
rejects the price. Incentive compatibility and IR do not establish efficiency.

## 4. Commit-reveal beacon

**Requirements.** Four fair private bits are committed, then revealed and XORed. Analyze
the last revealer, who sees the XOR it would produce and may abort. Abort gives default
output zero. The actor values output zero at 2 and pays penalty D for aborting.

**Representation.** `xorCoins` is the four-coin computation. `output` and `utility` form
the last-revealer continuation game. Binding commitments, receipt of prior reveals and
collectability of the penalty are substrate assumptions.

**Proofs.** `honest_coin_counts` and `honest_unbiased` check the actual uniform PMF's fair
XOR. `reveal_optimal` proves the pointwise incentive inequality for every D≥2, XOR and
abort choice. `reveal_strict` proves strict preference for D>2.

**Counterexamples.** Without a penalty, aborting exactly when XOR is one forces output
zero and improves utility. At D=2 this biased decision is still optimal on XOR-one
histories. Equilibrium existence alone therefore does not fully implement unbiasedness.
The JavaScript suite additionally enumerates all 65,536 last-revealer policies. Other
external values, multi-party abort coalitions or unavailable slashing require new games.

## 5. Congestion routing

**Requirements.** Four routers choose A or B. A's latency is its load; B's is 3. Require
termination of strict-improvement dynamics, equilibrium existence and low social cost.

**Representation.** A profile is four Booleans. Utilities are negative latency and the
integer potential is `k(k+1)/2 + 3(4−k)`, where k is A's load.

**Proofs.** `improvement_decreases` checks every profile, actor and deviation.
`Integration.congestion_equilibria` characterizes equilibria by k=2 or k=3. Good and bad
equilibrium witnesses cost 10 and 12. `weak_implementation` and `not_full_implementation`
use the new explicit implementation specification, with Nash as its solution concept.

**Limit.** Potential descent governs enabled strict improvements. It does not force a
scheduler to choose an improvement, and it does not guarantee social optimality.

## 6. Token-ring mutual exclusion

**Requirements.** Four nodes request the critical section once. Require one token,
mutual exclusion and eventual service under a specified scheduler.

**Representation.** State has token bits, critical-section bits and completion bits.
Scheduling a node either enters, exits, passes the token or stutters. The state space
is a list-based Lean type; its reachable closure has 15 states.

**Proofs.** The finite certificate checks the actual ring transition function, then
proves its invariant for all executions and arbitrary arena schedulers. The supplementary
`ProgressCases.all_periodic_orders_finish` checks every bijection of the four nodes:
repeating any such order completes all requests by step 41.

**Counterexample.** Scheduling node 1 in the initial state does nothing. Repeating that
choice forever violates service. The explorer also exhibits simultaneous critical
sections when the initial state contains duplicate tokens. The invariant assumes the
specified one-token initial state.

## 7. Concurrent fetch-and-increment

**Requirements.** Two clients increment a shared cell initially zero. Require the memory
value to equal the number of completed operations and, when both finish, returned old
values to be exactly 0 and 1.

**Representation.** Each client has a program counter, cached read and return register.
The CAS variant reads, attempts compare-and-swap and retries if another client changed
the cell. The unsafe variant separates the read from an unconditional write.

**Proofs.** `CAS.certificate` checks 14 states. All-time state/return correctness follows.
`LostUpdate.counterexample_valid` checks “read 0; read 1; write 0; write 1,” ending with
memory 1 and duplicate returned zeros.

**Limit.** This invariant is not labeled a complete proof of `Linearizable` or strong
linearizability. Those need operation-history matching, real-time order and a causal
witness selection. The new `strongLinearization_of_events` rule supports that next
layer; no general compiler from this CAS program to its history witness is asserted.

## 8. Two-phase commit

**Requirements.** Two participants may prepare and then receive a coordinator's commit
or abort. Require no participant to commit while another aborts. Test termination with
permanent coordinator crashes and test local timeout handling.

**Representation.** Participants have unprepared/prepared/committed/aborted states;
the coordinator stores its decision and crash status. Crashed coordinators cannot send
further deliveries. The safe reachable closure contains 34 states.

**Proofs.** `TwoPC.all_executions` establishes agreement. `reachable_block` checks a path
to both participants prepared and the coordinator crashed, with no further enabled
transitions. Stuttering then prevents resolution forever.

**Counterexample.** The timeout variant allows a prepared participant to abort after
another received commit. Its five-step bad prefix is checked against the Lean transition
function. Agreement is distinct from instantaneous visibility or nonblocking commit.

## 9. Idempotent RPC

**Requirements.** Two request IDs may be retried arbitrarily and the server may crash.
Require each ID's externally visible effect count to stay at most one.

**Representation.** Durable `seen` bits and effect counts are separate from a volatile
pending-marker index. Atomic processing changes effect and durable marker together;
split processing exposes a crash window.

**Proofs.** The atomic model has four reachable states and an all-execution safety proof.
The split model has a checked “deliver; crash; deliver” counterexample.

**Limit.** This is at-most-once effect safety. Eventual delivery, successful processing,
response retrieval and an arbitrary external payment system need additional assumptions.
Calling a handler idempotent does not make its nontransactional effects atomic.

## 10. G-counter CRDT

**Requirements.** Two replicas each increment their own component once and merge by
componentwise maximum. Require no invented increments, monotonicity, idempotence and
convergence after exchanging final states.

**Representation.** The finite model stores both vectors and actual increment flags.
The nine-state certificate rules out any component exceeding the corresponding actual
increment count. `merge` also defines maximum over an arbitrary index type and unbounded
natural-number components.

**Proofs.** `merge_idempotent`, `merge_commutative`, `merge_associative` and
`merge_monotone` are general proofs, independent of the finite two-replica bound.
`quiescent_merge` checks that joining the two reachable vectors yields the actual flags.

**Counterexample.** A forged vector `(99,99)` violates validity. CRDT algebra alone does
not provide Byzantine update validity. Convergence requires communication; an absent
merge cannot be inferred from the algebraic laws.

## 11. Fork-consistent audit log

**Requirements.** A server can fork clients' logs but must not silently rejoin divergent
histories at a shared authenticated operation.

**Representation.** `binding id` gives the entire inclusive prefix authenticated by an
operation ID. `BoundLog` requires every occurrence to match that binding.

**Proofs.** `no_join` is generic in IDs, clients and log lengths: if both views contain
the same operation, their inclusive prefixes equal the same binding. Concrete valid
views `[a,c]` and `[b,d]` demonstrate that divergence is allowed. An unbound `[a]` versus
`[b,a]` witness refutes no-join.

**Limit.** Collision resistance, signature authenticity and uniqueness of an operation's
binding are primitive realization obligations. Detectability upon comparing views does
not ensure the clients will compare, or that the service will converge.

## 12. Randomized leader election

**Requirements.** Four players flip independent fair coins each round; exactly one head
elects that player. Require eventual election almost surely and an explicit failure
probability after t rounds.

**Representation.** `elect` computes the actual four-coin outcome. The state is no leader
or a fixed elected leader; successful states are absorbing. `rounds` iterates PMF bind,
and `finite_rounds` identifies it with the common execution construction.

**Proofs.** The one-round weights are `(12,1,1,1,1)` out of 16. `failure_after` proves
`P(no leader at t)=(3/4)^t` for every natural t. `almost_sure_termination` uses the new
finite/infinite marginal theorem and a limit argument to prove that perpetual failure
has measure zero in the **constructed infinite execution measure**.

**Limit.** Every finite all-failure prefix has positive probability; therefore universal
support-path termination would be wrong. Expected waiting time 4 follows mathematically
from the tail formula and the stopping-time tail-sum identity; this example does not
claim a completed Lean proof identifying that expectation with a stopping-time integral.

## 13. Synchronous four-validator blockchain

**Requirements.** Analyze two-round authenticated broadcast at one height with four
validators and at most one static Byzantine actor; combine agreed blocks with a small
ledger. Require agreement, honest-value validity, replay rejection and conservation.
Test whether these imply resistance to profitable block ordering.

**Representation.** If proposer 0 is faulty, the other three are honest. It may send
arbitrary subsets of two proposal values in round 1. An honest relay signs only a value
it actually received. `Chain` binds height, value and ordered signers. `received` permits
arbitrarily many injected chains; `Authentic` validates causal signature provenance.
`Reliable` requires every actual honest relay to reach every honest observer on time.
Each observer computes a seen-set from its own first-round receipt and received chains,
then decides the sole value or an empty default.

**Proofs.** `seen_equals_union` derives equality of accepted sets from delivery and
provenance; `byzantine_agreement` follows. `honest_validity_without_relays` shows that
an honestly authenticated first-round value remains the result even if later relays
are missing. Wrong-height and late single-signature chains are rejected. The separate
`four_validator_quorums` proves honest intersection for size-three certificates with
at most one fault. `quorum_certificate_unique` exposes the further honest-vote uniqueness
premise needed to infer certificate agreement. The one-output ledger preserves total
value under **arbitrarily long lists of blocks** and rejects already-spent output replays.

**Counterexamples.** Two faulty identities can cover the entire intersection of two
size-three quorums. Missing timely relays or accepting a late proposer-only message can
break agreement in the exploratory mutants. A feasible proposal change raises two
principals' modeled utilities from `(1,1)` to `(4,3)` while both proposed blocks remain
valid and all recipients can agree. That profitable deviation is checked in Lean.

**Limit.** This is a synchronous authenticated-broadcast/ledger abstraction, with ideal
signature provenance and explicit delivery premises. It is not a full HotStuff,
Tendermint, Ethereum or Bitcoin implementation, a partial-synchrony view-change proof,
or a computational signature-security theorem. Quorum counting does not replace the
honest-locking invariant. Economic conclusions depend on the declared external values.

## 14. HTTPS: ideal 1-RTT channel

**Requirements.** The client targets a particular bank name and application protocol.
Require a matching authenticated server transcript and accept records only in the
correct session, direction, key epoch and sequence.

**Representation.** A small certificate registry distinguishes the bank's trusted key,
a different trusted server and an untrusted bank-name certificate. Ideal CertificateVerify
and Finished tokens bind key, nonce and ALPN. Records carry explicit context and sequence
fields; invalid/out-of-order input closes the connection.

**Proofs.** `matching_server_run` checks all 588 handshake combinations; successful tokens
match the bank's key, current nonce and required application protocol. `honest_acceptance`
and `changed_nonce_rejected` are separate statements. `TLSRecords` checks the six-state
closure and proves the accepted sequence always equals `range next`.

`HTTPS.matching_prior_server_event` (module `HTTPSCorrespondence`)
adds the missing chronological statement: every client commit has a matching server-run
event in its strict prior list prefix. The transition checks ideal issued-token provenance.
This is noninjective correspondence; replay prevention or handshake/record composition
requires additional proofs. The earlier `matching_server_run` is only token equality.

**Counterexample.** Removing hostname checking accepts a valid certificate belonging to
the other server. Trusting a CA-signed certificate and authenticating the intended service
are distinct requirements.

**Limit.** Tokens are ideal provenance objects; records have an ideal validity bit.
The suite does not implement TLS key derivation, AEAD, certificate path validation,
HTTP parsing, certificate revocation or an executable browser. It proves no real-world
TLS confidentiality, forward secrecy or parser security.

## 15. HTTPS: replicated early-data replay

**Requirements.** An early-data request may be replayed to either of two server instances.
Require at most one application effect across the replicas.

**Representation.** The local-cache model stores one seen bit per instance. The repaired
model checks the shared seen state and performs deduplication and the effect atomically.

**Proofs.** `EarlyDataReplay.counterexample_valid` delivers the same request to both
instances and obtains two effects. `EarlyDataDedup` proves the repaired invariant for
all schedules over its three-state reachable closure.

**Limit.** Shared lookup followed by a separate effect is insufficient; the model's
atomic transition is a real implementation obligation. Another acceptable protocol
specification is to restrict early data to replay-safe application operations.

## 16. One-time pad

**Requirements.** Encrypt a two-bit message with a uniform fresh two-bit key. Require
perfect observation privacy, plausible alternative plaintext openings, and composition
across two encryptions. Test key reuse.

**Representation.** Encryption is bitwise XOR. `Sampling.law` maps the uniform finite
seed PMF through the actual encryption function.

**Proofs.** Exact fibre counts imply equality of message-indexed ciphertext PMFs in
`perfect_privacy`; `fresh_pair_privacy` proves the corresponding independent-key result.
`alternative_opening` constructs a key for every alternative message and ciphertext.
`reuse_disjoint` and `reuse_leaks` prove distinguishability with a reused key.

**Limit.** The alternate-opening claim concerns ciphertext-only views; it does not imply
coercion resistance after keys are exposed. OTP encryption alone supplies no message
integrity, source authentication or general deniable communication.

## 17. Threshold secret sharing

**Requirements.** Use degree-one Shamir sharing over F5, with three coordinates 1,2,3.
Require perfect privacy for one observed share and reconstruction from any two distinct
coordinates. Test malicious shares.

**Representation.** `share(s,a,x)=s+a*x` with uniform slope a, using mathlib's `ZMod 5`
field. Reconstruction interpolates the constant coefficient from two shares.

**Proofs.** `one_share_fibres` and `one_share_privacy` connect finite counts to actual PMF
privacy. `two_share_reconstruction` checks distinct coordinates and proves the field
identity algebraically. A changed share can reconstruct a different secret.

**Limit.** Two colluding shareholders are meant to learn the secret. The construction is
not verifiable secret sharing or robust reconstruction in the presence of bad shares.

## 18. Differentially private randomized response

**Requirements.** Report the input bit with probability 3/4 and its complement with
probability 1/4. Require privacy for every output event; track the budget across releases.

**Representation.** A four-element uniform seed implements the sampler. Product seeds
implement independent pairs and triples of releases.

**Proofs.** `Sampling.event_bound` lifts pointwise likelihood inequalities to all events.
`differential_privacy`, `two_release_privacy` and `three_release_privacy` establish
(log 3,0), (log 9,0) and (log 27,0) privacy using the original DP definition. Exact counts
show the original factor-three bound fails for the event of two matching outputs.

**Limit.** These are fixed independent repetitions. The suite does not assert a general
adaptive DP composition/accountant theorem, privacy amplification or private utility
optimization.

## 19. TEE-backed wallet

**Requirements.** Protected code starts with one spendable unit. The host can restore
old authentic sealed state. Require at most one payment receipt even after rollback or
cloning, and identify the primitive strength needed for the repair.

**Representation.** State separates balance, sealed version, external version and
released receipts. `TEERollback` allows authentic rollback without an external guard.
`TEEDurable` requires a global atomic compare-and-advance before a receipt is released.
`Primitives.Hardware` separately exposes stateful sealing and version-register interfaces.

**Proofs.** A checked “spend; restore; spend” prefix produces two receipts with sealing
alone. The guarded three-state model satisfies the receipt invariant.
`restore_authentic` proves that restoration can preserve authenticity while
`authentic_rollback` demonstrates loss of freshness. `duplicate_claim_rejected` proves
that two operations using the same expected version cannot both advance the store.

**Limit.** The register must have global scope across clones, bind the relevant state or
its authenticated digest, and gate receipt release atomically. A separate counter check
and increment leaves a race; the JavaScript suite finds it. None of these assumptions
is inferred from the phrase “runs in a TEE.” Host denial of service, side channels,
attestation verification and physical hardware realization remain outside these proofs.

## 20. Sybil subsidy sharing

**Requirements.** Two economic principals may each create 1..4 identities. A pot of 12 is
split equally per identity; every additional identity costs 1. Require honest identity
counts to be incentive compatible and determine the actual equilibrium.

**Representation.** Each principal's strategy is an identity count. Utility aggregates
all its identities' rewards before subtracting creation costs. `Ownership` separately
maps active identities to economic principals and defines who controls each identity.

**Proofs.** One identity each gives utility 6. Creating a second identity against one
opponent identity gives utility 7. `unique_sybil_equilibrium` checks that three identities
each is the unique pure equilibrium in this bounded game, with utility 4 each.
`Ownership.total_reward` proves that attribution to principals preserves total rewards.

**Limit.** Per-identity coalition bounds can miss one actor controlling many aliases.
The example bounds identity creation and fixes its cost; it is not a claim that arbitrary
permissionless protocols have this equilibrium.

## Interpreting the finite exploration counts

Eight positive finite transition certificates cover 88 listed states in total:
15 ring, 14 CAS, 34 2PC, 4 RPC, 9 G-counter, 6 records, 3 early-data repair and 3 TEE repair.
Five bad-prefix certificates use the corresponding unsafe transition variants.
Their explored graph sizes are additional diagnostics, not proof assumptions.

The graphs have explicit deadlock self-loops; `ExplicitMachine.Step` also admits stuttering.
Positive soundness quantifies over every time, rather than stopping at the search depth.
Graph `safe` flags are never trusted by Lean: the checker recomputes the predicate on
structured states and checks the Lean successor function for closure.

`node stress/suite.js` reproduces the exploratory results. `python
stress/generate_certificates.py` checks that generated Lean state lists and witnesses
match the cached graphs. Only `lake build` and `Audit.lean` establish the formal proof
status. A change to a model or specification requires those checks to run again.
