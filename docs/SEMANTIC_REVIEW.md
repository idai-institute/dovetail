# Semantic review against the original formalization

Reviewed on 2026-09-20 against [ORIGINAL_FORMALIZATION.md](ORIGINAL_FORMALIZATION.md),
not against the implementation's own coverage claims. The original note is the primary
statement of intent; README, STRESS_TESTS, and EXTENSIONS are secondary descriptions.

## Repair status

The findings below record the **pre-repair review** of the 59-module baseline. They are
retained to explain the bugs and scope gaps; descriptions of the old definitions are
not descriptions of the repaired API. The current implementation adds:

| Finding | Repair and checked evidence |
|---|---|
| R1 | Unique ordered event positions, sequential-client well-formedness, strict pending completion, and response-preserving history extensions. Regression rejects tied timestamps and accepts a sequential write/read. Concrete history projections still need their own well-formedness proofs. |
| R2 | Nonempty environment classes in operational correctness/privacy contracts and a shared `OperationalContext`. Empty-environment regression. |
| R3 | Agreement compares decisions across different times. Changed-decision regression. |
| R4 | Atomicity connects effects to commit and excludes both effects and commit after abort. The weaker predicate is named `AllOrNoneEffects`. Abort regression. |
| R5 | Blame depends on available evidence, must be sound, and violations must eventually yield published blame. Unpublished-evidence regression. Causal responsibility remains a separate interface. |
| R6 | Arbitrary-memory active coalition runs and observable laws, iterative step couplings, and a prefix-to-infinite-law uniqueness theorem. Probing regression demonstrates rejection of a protocol that leaks only on attack. Full-transcript privacy requires transcript-valued observations or full prefix laws. |
| R7 | Bayesian IC and interim IR derive conditional utility from a declared prior and actual game payoff, with supported types and summability. Approximate IC-to-IR theorem and a losing-policy regression. |
| R8 | Stateful local and pooled coalition controllers, with a dedicated universal-path Byzantine contract; separate private, query and reply tapes in the executable machine. Private-tape preservation regression. |
| R9 | `Examples/Auction*` adds binding admission, retries, malformed/silent/abstaining actions, an explicit close, optional allocation, wallets and atomic settlement, with operational payoff/dominance proofs and randomized arbitrary-memory unilateral bounds for the specified service schedule. The later pipeline adds symbolic arbitrary-size mechanism proofs, local programs, full-lifetime disclosure simulation and a durable reference-server realization. Physical platform contracts remain external. |
| R10 | `HTTPSCorrespondence` models chronological server/client events and proves a prior matching server event for every accepted client commit. Forgery and positive-handshake regressions. |

Additional proof rules cover integrated drift bounds on actual first-completion time,
detection/deposit enforcement, and Bellman certificates tied to actual game deviations.
The drift rule requires an integrated inequality; the Bellman bridge requires an explicit
representation of every deviation. Neither automatically extracts those premises from
arbitrary protocol code.

Current regression command:

```sh
lake env lean tests/SemanticRegressions.lean
```

The old seven witnesses and their original output are preserved under `review/` as
historical evidence. `legacy-counterexamples.lean.txt` intentionally targets the old API
and is not a current compilation target. Regression proofs are included in full validation
and have their own dependency-closure axiom audit.

This remains a partial formalization of the broad original design: there is no universal
synthesizer, physical primitive realization, or automatic proof that all modeled
environments/utility assumptions hold in deployment.
The protocol-pipeline follow-up additionally connects typed service programs, channel
execution, composition, service refinement and costs; arbitrary-memory auction privacy
and actual-run incentives; continuous infinite kernels and regular conditioning; finite
belief-based sequential contracts; failure coupling and adaptive pure DP; and the CAS
example's operation histories. See [PROTOCOL_PIPELINE.md](PROTOCOL_PIPELINE.md) for exact
statements and scope. Automatic protocol/proof generation is intentionally agent work. The subsequent
[auction pipeline](AUCTION_PIPELINE.md) supplies independent resumable programs,
controller/coalition execution realization, symbolic second-price proofs, complete
transcript simulation through disclosure, durable commit/recovery, timed/cost results
and typed conditional deployment arguments. The executable reference storage is simulated
in memory; it is not a proof of a particular physical storage or payment system.

The original coverage and module tables below describe the baseline; the repair table
above supersedes their missing-feature entries where explicitly stated. See
[READINESS.md](READINESS.md) for the current assessment.

## Findings requiring semantic decisions or repairs

### R1 — High: history linearizability does not preserve process order without extra assumptions

**Specification:** §4 requires a sequential explanation preserving each process's history
and real-time precedence. **Code:** `Properties/Histories.lean:26–61`, inherited by
`Online.lean`'s linearization interfaces.

`WellFormed` checks unique operation IDs and invocation ≤ response. It does not require
sequential per-client invocation/response histories. `RespectsRealTime` only constrains
pairs with `returned < invoked`. There is no separate per-client order constraint and
no requirement that timestamps faithfully encode the total order of source events.

The checked `tied_timestamps_allow_reordering` witness supplies one client's write of
true followed in the operation list by a read returning false. All timestamps are zero.
The predicate accepts it by choosing read-before-write. If those records represent a
sequential client executing both calls in one clock tick, the stale read should fail.
If timestamps are intended as unique event positions instead, the current well-formedness
predicate should reject this input, but does not. The list itself is currently treated
as records, not as a preserved per-process event sequence.

**Repair:** represent ordered invocation/response events and derive records, or add
faithful event-order/per-client sequencing requirements and prove the projection from
concrete executions satisfies them. Do not simply change `<` to `≤`: that can introduce
self-precedence for zero-duration calls. Both strong-linearization interfaces need the
repaired underlying history semantics.

### R2 — High: operational contracts can be certified with no environments

**Specification:** §4 explicitly requires environmental assumptions to be satisfiable.
**Code:** `Properties/Protocol.lean:11–16,44–54`.

`Context` requires `environments_nonempty`, but `ByzantineCorrect` and
`FiniteConfidentiality` accept a bare environment set instead of that context. With the
empty set, even a correctness predicate that is constantly false passes. The checked
`empty_environments_certify_everything` witness proves this for every arena and honest
profile. This does not refute any existing example; it exposes a vacuous public API.

**Repair:** provide a context-bound contract API or require a nonempty admissible class
in the public contract. For more general trace contracts, distinguish conditional
implication from a realizability claim and include a feasible execution when claiming
the latter. `Primitives.Realizes` already follows this discipline.

### R3 — Medium: Agreement is only a simultaneous-state predicate

**Specification:** §4 says honest decisions for the same instance agree.
**Code:** `Properties/Trace.lean:21–24`.

The predicate compares players at one time `t`. It permits everyone to decide false
and then everyone to decide true for the same instance. It also permits one decision
to disappear before a conflicting decision appears. The first case is demonstrated by
`agreement_allows_changed_decisions`.

**Repair:** compare decision events across times for an explicit instance key, or pair
same-time agreement with proved persistence/irrevocability of decision records and prove
the implication to cross-time agreement. Existing absorbing examples are not refuted by
this finding; the generic predicate is insufficient on its own.

### R4 — Medium: Atomicity does not connect effects to commit/abort outcomes

**Specification:** §4 requires abstract all-or-nothing effects and absence of committed
effects from aborted transactions. **Code:** `Properties/Trace.lean:89–97`.

`Atomicity` only says every participant has an effect or none does at each instant.
It has no committed/aborted argument. A permanently aborted transaction with effects at
every participant satisfies it, as `atomicity_allows_effects_after_abort` demonstrates.
`TransactionResolution` and `ExclusiveResolution` do not relate decisions to effects
either, so adding those predicates alone does not close the gap.

**Repair:** retain the existing predicate as an explicitly named all-or-none visibility
condition and add an outcome-linked transaction contract. Specify which effects are
committed and observable, require abort to imply no committed effects, and use a
refinement if physical effect visibility is distributed. The assurance example has its
own explicit refund/settlement theorems and is stronger than this generic predicate.

### R5 — Medium: Accountability has no enforced eventual publication or evidence link

**Specification:** §4 requires violations eventually to yield appropriate blame.
**Code:** `Properties/Trace.lean:70–76`.

`blamed` is an arbitrary function from an entire infinite trace to a set of players.
The condition checks soundness and nonemptiness, but does not require a finite time,
published evidence, an observer, or an implementable verifier. A trace-level oracle can
name a faulty party even though the system never publishes anything; this is checked in
`accountability_without_published_blame`.

The source comment says blame must come from actual observations. That is a modeling
obligation, not a theorem or required certificate. If callers define `blamed` as the
union of verified blame events, nonemptiness can supply a time witness; that connection
must actually be supplied.

**Repair:** define evidence-derived blame events, prove no false blame, and state
violation-to-eventual-blame with its observation and timing conditions. Keep the current
trace-level condition as a weaker interface if useful.

### R6 — High integration gap: privacy does not cover the original active observer model

**Specification:** §6 quantifies over the same admissible coalition attack and environment
on both sides, fixes the observer's own inputs, and compares its complete retained view.
§7.4 derives execution privacy from initial and step couplings.
**Code:** `Properties/Protocol.lean:49–54`, `Properties/Privacy.lean:11–37,52–78`.

`FiniteConfidentiality` runs only the supplied honest profile. It quantifies environments,
but not attacker replacements or coalition controllers. It can express passive privacy
for a chosen projection. It does not establish privacy against a player who sends a
probe, changes messages, or aborts adaptively. An arena can be quiet under the honest
action while an allowed alternative action reveals a secret.

The generic equality/distance definitions are appropriate for an already constructed
view law. `privacy_of_coupling` correctly proves equal observations for an already supplied
coupling of complete distributions. It does not construct execution couplings from an
initial relation and preserved step couplings, or prove full observable-path equality.
The OTP, Shamir, and randomized-response examples are valid distribution-level examples,
not instances of a general interactive privacy theorem.

**Repair:** add coalition-indexed finite/infinite execution and complete-view laws,
admissibility and equal-own-input/public-information conditions, then prove the iterative
coupling rule and its release/leakage-aware variants. Keep the honest-profile predicate
clearly labeled as a restricted case.

### R7 — High integration gap: Bayesian contracts can be unrelated to the game's actual payoff

**Specification:** §§2.5 and 5.1 derive utilities from executions and interim utilities
from a declared prior or beliefs. **Code:** `GameTheory.lean:109–130`,
`Probability.lean:19–31`, and `Properties/Protocol.lean:11–16`.

`BayesianIC` and `InterimIR` accept an arbitrary `interim` function. No field or premise
connects it to `BayesianGame.payoff`, the prior, or an execution law. Giving every policy
interim value zero certifies any policy, including a strictly suboptimal one in the
actual game. `arbitrary_interim_can_certify_bad_policy` checks that observation.
The docstring acknowledges the caller's obligation, so this is an unchecked semantic
interface rather than an invalid inequality theorem.

`posterior` correctly constructs a supported-type conditional PMF, but nothing connects
it to these contracts. `finiteGame` does correctly derive finite fixed-type payoffs from
arena execution, with summability, and is a useful starting point. There is no corresponding
integrated Bayesian/infinite-game context constructor.

**Repair:** derive interim utilities from the prior and integrable payoff, or bundle the
supplied function with a proved equation to that construction. Add approximate Bayesian
IC and the matching approximate IR theorem from §5.2. Use the same environment policy
for baseline and deviation, as the original note requires.

### R8 — High scope gap: unrestricted private-memory deviations are not supplied automatically

**Specification:** §§2.2–2.3 allow arbitrary deviator memory and require views to retain
observations, actions and retained randomness. **Code:** `Core.lean:51–101`,
`Resources.lean:19–59`, `Interactive.lean:13–21`.

An `Arena.Strategy` has no private state parameter: it is a function of own type and the
chosen view. The arena designer can encode recall in that view, but no well-formedness
certificate or generic construction checks this. A current-state/Unit view restricts
strategies to behavior with no additional retained history, even if a physical adversary
could remember previous observations. Resampling from identical views is not arbitrary
stateful control. This does not invalidate the assurance reduction, where each player
has one meaningful decision, or the one-shot examples.

The explicit oracle machine has a more concrete restriction: every query serializes the
entire tape, and the reply replaces the entire tape. There is no separate private work
tape and query/response buffer. `query_erases_work_tape` checks that different stored bits
are erased by the same reply; the oracle has also received them as query input. Apart
from finite control, arbitrary local data cannot simply be retained privately across
calls. Protected **oracle** state persists, which is a different requirement.

The extension guide correctly disclaims equivalence to standard PPT, but this machine
class must not be substituted silently for the original arbitrary-memory attacker.
**Repair:** give behavioral views a proved perfect-recall construction where required,
and add private controller state or separate work/query/response tapes with a costed
semantics and an appropriate expressiveness/embedding theorem.

### R9 — High completeness gap: the specified auction protocol is only a reporting game

**Specification:** §8 and the first target in §11 require admission, abstention, a close
event, settlement, seller credit, replay guards, and timing/privacy contracts.
**Code:** `Examples/Vickrey.lean`, `OneShot.lean`, `Examples/Integration.lean:12–32`.

The finite Vickrey allocation, payment and report-stage dominance theorem match the
bounded reporting game. The arena records `some profile` on its first round and freezes
that state; utility is then the original game payoff. This is an honest mathematical
embedding of reports, not the specified auction/settlement machine.

There is no explicit nonparticipation action, empty-participant no-sale state, admission
window, seller/escrow balances, request identifiers, close/service timing, or pre-release
view theorem. `PrivateType` is Unit in the generic one-shot arena; valuation profiles are
external parameters to a different game instance. Bidding zero is not generally identical
to abstaining: with all zero bids it can still allocate the item to the first bidder.

**Repair:** build the bounded auction as a typed operational machine with those actions
and state fields; derive its payoff game; prove report-stage reduction/deviation coverage
and the requested conservation, finality, replay, progress, outside-option and privacy
contracts. The existing DSIC proof is reusable within that construction.

### R10 — Medium claim gap: the HTTPS theorem checks token equality, not a prior server event

**Specification:** §4 authentication requires a matching authorized peer event with
identity/session/context; STRESS_TESTS §14 requests an authenticated server transcript.
**Code:** `Examples/HTTPS.lean:19–38`.

The token registry is a constant enumeration containing bank tokens for both Boolean
nonces. `matching_server_run` concludes bank-key/ALPN and token equality. It does not
quantify over server executions, emission times, issuance history, or the generic
`Authentication` predicate. Calling the registry an ideal provenance assumption is
reasonable, but no checked connection shows a matching server event precedes acceptance.
The model also intentionally omits cryptographic transcript/key-derivation details.

**Repair:** name the existing theorem as a token-binding/filter result, or add a stateful
issuance/event semantics and prove the correspondence theorem under the ideal signing
contract. This is a missing ideal-model connection, before considering real TLS.

## Original-design coverage, including acknowledged missing work

The note contains architectural proposals as well as mathematical results. Missing
proposals below are not presented as false Lean theorems.

| Original section | Assessment |
|---|---|
| §1, arena/protocol/context/contract separation | Arena and recommendation exist; context is thin and not the common source of most contracts. |
| §2.1 discrete arena | Normalized PMF transitions, explicit events/actions and type-dependent initialization match. Countability is required at infinite-law use sites rather than on every arena; this is a reasonable generalization. |
| §2.2 channel machines | FIFO queues, permissions, product state and independent product steps exist. No channel-machine language/interpreter, port linking/hiding, or general compilation to arenas. |
| §2.3 observations and runs | View-based choices and separate scheduler view match; arbitrary recall needs R8. Finite/infinite marginals are connected correctly. Absorbing termination remains a model obligation. |
| §2.4 coalitions | Independent sampling and a pooled correlated one-step kernel exist. A reusable iterated coalition execution/game constructor is missing; `CoalitionModel.payoff` remains externally supplied. |
| §2.5 utility/resources | Summability/integrability safeguards are correct. No integrated context-to-infinite/Bayesian payoff construction or general resource-vector/cost refinement. |
| §3 contracts and quantifiers | Shallow proposition interfaces and solution concepts are appropriate. A unified admissibility/feasibility layer is incomplete; R2 applies. |
| §4 traditional properties | Most are useful predicates; R1–R5 identify important missing conditions. Censorship is plain request `LeadsTo`, stronger than persistent-eligibility progress if requests can become ineligible. Idempotence is the deterministic whole-state special case, not observation/distribution equivalence. |
| §5.1–5.2 incentives and IR | Nash, epsilon-Nash, dominance, ex-post IC and Nash-to-IR align. Bayesian semantics and approximate Bayesian-to-IR integration remain incomplete (R7). |
| §5.3 coalitions and mixed faults | The distinct gain inequalities and per-member-to-sum implication align. `KTResilient` depends on a supplied fault-indexed game; it does not construct fixed Byzantine behavior or add honest-party immunity/harm bounds. |
| §5.4 additional concepts | Weak/full implementation and principal ownership exist. Belief-based sequential equilibrium, correlated-equilibrium construction, price-of-anarchy, general griefing, fair allocation and utility-uncertainty contracts are not implemented as a connected suite. |
| §6 privacy | Distributional privacy, distance, DP, negligible advantage and possibilistic deniability match their restricted meanings. Active execution/privacy and release-aware guarantees require R6. Public facts in deniability remain a caller obligation. |
| §7.1 invariants | Finite-support/all-path invariance is correct. No packaged theorem deriving the almost-sure invariant in `infiniteRun`, though the marginal infrastructure supports it. |
| §7.2 expected drift completion | Not implemented. Natural rankings and geometric tail bounds are useful different rules; the stopping-time expectation/drift theorem is missing. |
| §7.3 Bellman best response | Correct bound for the supplied finite decision problem. No derived player-deviation MDP with information/memory preservation, initial expectation and resulting arena epsilon-Nash certificate. |
| §7.4 stepwise coupling | Only the terminal-distribution observation lemma is present; iterative and infinite-path coupling, and cumulative failure bounds, are missing. |
| §7.5 incentive refinement | The epsilon + deviation-error + honest-error inequality is implemented faithfully. Admissible causal back-translation and context alignment must still be established by concrete refinements. |
| §7.6 economic enforcement | General detection/deposit rule is missing. Beacon's deterministic last-revealer penalty inequality is a special case. |
| §8 auction | Correct bounded reporting game; operational target missing (R9). |
| §9.1 extensive-form equivalence | No general finite perfect-recall game embedding/converse or strategy/outcome/deviation correspondence theorem. One-shot embedding is narrower. |
| §9.2–9.3 automation | Sound finite invariant/counterexample and sampling certificates exist. No synthesis engine, verified frontend, or solver translation; explicitly acknowledged. |
| §10 composition | Safety simulation, progress clocks, utility-error refinement, experiment wrapping and transitivity exist. No verified open composition language/interpreter or general compositional preservation across those properties. |
| §11 initial target | Some building blocks and instances exist; not an integrated implementation of the proposed first target. |

## Review of all twenty example topics

“Aligned” here means the actual theorem matches its bounded model and qualifications,
not that a production protocol or unrestricted version has been verified.

| Topic / modules | Assessment |
|---|---|
| Assurance | Aligned for fixed ideal escrow, no fees, specified timeout semantics and reduced pure decisions. Conservation is true by the compressed state representation. The pure execution/payoff bridge is proved. Continuation games are manually supplied and plausible; a general extensive-form correspondence is not proved. The arbitrary-PMF payoff upper bound safely overapproximates feasible coalitions. |
| Vickrey / Integration | Correct finite dominance, IR, allocation and coalition witness; R9 limits the operational claim. Randomized report bound follows from linearity, not a general multi-round deviation theorem. |
| PostedPrice | Acceptance rules, quasilinear utilities, dominance, IR and missed trade match the fixed-price finite game. Balance is implicit in utility formulas, not a ledger theorem. |
| Beacon | Correct uniform four-bit XOR and pointwise last-revealer inequalities. Commit/reveal traffic, multi-actor aborts and enforceable slashing are not implemented. |
| Congestion / Integration | Correct finite costs, potential decrease, pure equilibria and weak/full distinction. No assembled dynamics-to-termination theorem; descent plus a progress premise would supply it. |
| TokenRing / ProgressCases | Correct all-time safety for fixed four-node transition rules and specified initial token. Periodic-bijection completion is checked, not general fair-scheduler liveness or Byzantine-node correctness. |
| CAS / LostUpdate | Correct invariant and bad prefix for two modeled operations. Full operation-history linearizability is absent and should use R1's repair. |
| TwoPC / TwoPCTimeout / ProgressCases | Correct no-conflicting-terminal-decisions invariant and timeout witness. Crash stops coordinator transitions permanently; this does not model all in-flight delivery/recovery behavior of a full 2PC implementation. |
| AtomicRPC / SplitRPC | Correct two-ID at-most-once invariant and crash-window witness. Success/liveness and response recovery are outside the claim. |
| GCounter / ProgressCases | Correct finite no-invented-increment certificate and generic componentwise-max algebra. Quiescent join is checked; no general temporal eventual-delivery convergence theorem is packaged. |
| ForkLog | Correct no-join consequence of a single authenticated prefix binding per ID. It does not establish binding realization, full legal client histories or liveness. |
| LeaderElection | Correct finite tail and actual infinite-law zero probability of perpetual failure. `nonterminating_support_path` states positive mass at each finite horizon, not directly a theorem that a particular path satisfies `Temporal.Execution`; the absorbing/failure transition model supports the intended example. |
| Blockchain | Correct conditional union-of-relays agreement, quorum counting and ledger conservation. The principal broadcast theorem fixes proposer 0 as the possibly faulty party; honest-proposer behavior is a separate premise/theorem, not one all-fault-set arena result. The ordering game and ledger/broadcast are not connected by a Lean execution/payoff refinement. |
| HTTPS / TLSRecords | Token filtering and sequence invariant are correct under ideal validity; R10 limits authentication. Handshake and record certificates are separate, without a session-key/handshake-to-record composition theorem. |
| EarlyDataReplay / EarlyDataDedup | Correct two-instance witness and atomic shared-marker repair. No implementation of the shared atomic transaction is implied. |
| OneTimePad | Correct two-bit observation distributions, fresh-pair composition, alternate key and reuse witness. Ciphertext-only deniability, not state-disclosure resistance. |
| Shamir | Correct F5 one-share privacy and two-distinct-share reconstruction, plus unauthenticated-share witness. No robust/VSS claim. |
| RandomizedResponse | Correct event-level (log 3,0), (log 9,0), (log 27,0) bounds for fixed independent repetitions. No adaptive accountant claim. |
| TEERollback / TEEDurable | Correct one-wallet rollback witness and atomic version-guard invariant. Multiple clone local states are not explicit in this machine; standalone duplicate-claim rejection does not replace a refinement from a concrete multi-clone implementation. No atomic-store-to-wallet refinement is proved. |
| Sybil / Integration | Correct bounded principal-count game and pure equilibrium. Concrete ownership example is separate from the reward-count game; no execution-level identity-creation/reward bridge. |

The finite certificate machinery itself is sound for its successor functions: initial
membership, closure, safety and bad-prefix transition checks are substantive. The
zero-player arena embedding places nondeterminism in a fully state-observing scheduler.
That is useful for universal safety; it is not an information-preserving strategic or
privacy abstraction of multiple distributed agents. Stuttering closure is explicit.

## Remaining modules and extension checks

- `Prelude`, `Finite`, `Certificates`, `FiniteGame`, `Sampling`, and `Utility`: imports,
  finite-state certificates, rational-to-real payoffs, finite sampler probabilities,
  utility expectation/error bounds, and randomized pure-deviation averaging align with
  their statements. No hidden native-decision axiom is needed.
- `Probability`, `InfiniteBridge`, and `KernelArena`: normalized PMF/measure semantics,
  countable-history marginals, and continuous finite-horizon plants match their scope.
  The continuous plant is not yet a multi-agent private-information infinite-game backend.
- `Temporal`, `Progress`, `Bellman`, and `Refinement`: the stated arithmetic, induction,
  progress, simulation and error-transport arguments align. Their substantive progress,
  model-reduction and deviation-representation premises remain user obligations.
- `Online`: future coverage correctly excludes infinite concrete stalling. Prefix-consistent
  witness interfaces and event filtering are useful; they inherit R1 and do not prove
  probability/strategy preservation by themselves.
- `Primitives/Interface`, `Emulation`, `AtomicStore`, `Hardware`: simulator-before-context
  order, triangle-error composition, admissible wrapping, snapshot membership and atomic
  version checks align. These are ideal contracts. Sealing accepts a plaintext `Value`
  as the restore selector and leaks snapshot-membership success, not an opaque ciphertext
  handle; do not infer confidential sealing from authenticity/rollback results.
- `Principals`: reward aggregation and equilibrium-based implementation conditions align.
  `AdmissibleChange` preserves outsiders' existing IDs but permits a coalition to assign
  its own existing ID to an outsider without consent. Decide whether ownership transfer
  is intended before using it as an identity-creation attack model.
- `Resources`, `Computational`, `Interactive`: normalized finite-code experiments and
  worst-case budget obligations are meaningful for their particular machine. R8 prevents
  treating them as a demonstrated model of all conventional private-memory adversaries.

## Recommended repair order

1. Repair and regression-test the history/property contracts (R1–R5); clearly distinguish
   weak interfaces from the complete contracts in the original note.
2. Introduce a context-bound operational contract layer: admissible environments,
   fault/coalition deviations, recall, prior, outside options and derived utilities/views.
3. Complete one end-to-end bounded auction from §8, using the existing reporting theorem
   only after proving the strategic reduction and all modeled deviation cases.
4. Derive Bayesian utilities, active-observer privacy and iterative coupling from that
   common semantics; add counterexamples for omitted attacks and forgotten information.
5. Extend private-memory machines and composition, then discharge the missing drift,
   Bellman-to-equilibrium and enforcement proof rules as required by actual examples.

## External definitions checked

The original note is the project authority. Primary references were consulted only to
check the relevant standard concepts: [Herlihy–Wing, §2](https://cs.brown.edu/people/mph/HerlihyW90/p463-herlihy.pdf)
uses ordered invocation/response histories and per-process equivalence;
[task-PIOAs](https://groups.csail.mit.edu/tds/papers/Lynch/JCSS-task-PIOA.pdf) explicitly
address scheduler information leaks; [Golab–Higham–Woelfel](https://arxiv.org/abs/1103.4690)
motivates stronger preservation for randomized concurrent computation; and
[RFC 8446](https://www.rfc-editor.org/rfc/rfc8446.html) specifies the actual TLS handshake
and record mechanisms beyond the token model. None supplies a missing Lean bridge.
