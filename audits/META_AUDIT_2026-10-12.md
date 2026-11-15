# Meta-audit of Dovetail audits — 2026-10-12

The audits identify useful specification risks, but several of their strongest
accusations are wrong, already addressed, or arguments for a different model.
**I would keep the concrete boundary witnesses, change most proposed framework
rewrites into explicit contracts and optional adapters, and drop the unsupported
claims that existing proofs are vacuous or impossible.** The audits themselves
need corrections before they become an implementation backlog.

This includes criticism of both local property reviews, including my independent
recheck. A checked counterexample establishes exactly its formal statement; it
does not automatically establish the audit's interpretation or severity.

A documented limitation is not automatically acceptable either. If the intended
use needs real transfers, post-interaction secrecy, or adversarial participation,
an accurately labeled theorem that omits those behaviors is insufficient for
that use. The decision is then to supply the missing model/bridge or narrow the
application claim, not merely add a disclaimer and keep claiming success.

## Scope and evidence

Reviewed against working tree based on
`f1d131d9ba6f2dbfc84a998e47f8ec70d9428952`, including the uncommitted economic-risk
development. Unrelated edits were preserved. The Google document is the saved
2026-10-12 snapshot, not a claim about subsequent edits.

| Input | Treatment |
| --- | --- |
| [Original property review](PROPERTY_REVIEW_2026-10-12.md) | Every numbered finding, general-issue group, and recommended priority reconsidered below. |
| [Independent semantics recheck](PROPERTY_SEMANTICS_RECHECK_2026-10-12.md) and [its witnesses](PropertySemanticsChecks.lean) | All 15 findings reconsidered, including limitations of their evidence. |
| [Google overview tab](google-doc-audits-2026-10-12/01-overview.md) and [repository audit guide](../docs/DOVETAIL_AUDIT.md) | Audit criteria and claim catalog reviewed; assignments and traffic-light colors are not verification evidence. |
| [Google Audit tab](google-doc-audits-2026-10-12/02-audit.md) | Each substantive proposed change adjudicated in section 3. |
| [Gab's audit tab](google-doc-audits-2026-10-12/03-audit-gab-in-progress.md) | All 16 issue rows, five structural proposals, and additional failure-mode claims adjudicated. |
| [September 28 audit](../docs/AUDIT_2026_09_28.md), [verification consolidation](../docs/VERIFICATION.md), [October 1 follow-up](../review/audit-followup-2026-10-01.md), [extension validation](../docs/AUDIT_EXTENSION_VALIDATION.md) | Historical fixes and remaining boundaries distinguished from current defects. |
| [Bitcoin audit](../docs/BITCOIN_AUDIT.md), [proof validation](../review/bitcoin-proof-validation.md), [mining validation](../review/bitcoin-mining-validation.md), [stablecoin validation](../review/stablecoin-validation.md), [review index](../review/README.md) | Reviewed claims and evidence scope; their recorded checks were not rerun wholesale. |
| [Economic-risk audits](../docs/ECONOMIC_RISK_AUDITS.md) | Reviewed mathematical/deployment distinctions and reporting coverage. No new verification of live deployments or market observations. |
| Historical reports retained at `c0ee316` | Read `docs/SEMANTIC_REVIEW.md`, both `docs/DEEP_AUDIT_2026-09-{20,21}.md`, and `review/bitcoin-script-semantic-review.md` using `git show`; assessed as historical reports, not current API descriptions. |

This is a meta-audit of those reports and their actionable assertions, not a new
line-by-line audit of every production module. Raw build logs are supporting
evidence, not additional independent reviews. Experiments are not promoted into
production results. The Google tab's linked `angelo-audit` branch witnesses were
not available through the attempted web reads; their existence or compilation
is not assumed. The exclusivity example can be assessed directly from the local
definition and the previously compiled reversal witness.

**Verdicts:** **Keep** means retain the finding or adopt the proposed action;
**Drop** means reject that claim/action, while preserving the original report;
**Change** means keep the underlying concern but replace its diagnosis or remedy
with the narrower one stated here. These are decisions, not counts of defects.

## 1. What I would actually do

| Priority | Decision | Concrete action and acceptance criterion |
| --- | --- | --- |
| First | **Keep corrections to the audits themselves.** | Correct the conservation, bribery, probability, complexity, Assurance, and Bitcoin assertions below. A finding must identify the exact proposition, caller, omitted behavior, and whether the complete bundle still accepts it. |
| Next | **Change “prevent vacuous privacy” into a requester-owned promise.** | Pin observer ports/transcript, protected input pairs, coalitions, activation semantics, and required times before choosing a candidate. Demonstrate at least one relevant post-interaction alternative and reject a leaking candidate on that same request. Do not universally ban the empty coalition or time zero. |
| Next | **Keep deviation-coverage obligations.** | For each operational use of a generic coalition/Bayesian/refinement schema, provide a map from the intended attacks to the model and prove payoff/observation agreement. Merely making the deviation type inhabited is insufficient. |
| Next | **Change the temporal rewrite into a separate complete transaction contract.** | Combine statewise effects, persistent outcomes, uniqueness, resolution, and application-specific validity. If physical effects are staged, prove an observation/refinement relation to atomic visible effects. Reject abort-then-commit and partial-visible-settlement witnesses. |
| Next | **Keep the concrete naming and utility corrections.** | Distinguish a price-band premise from executable no-arbitrage; convergence from update delivery; general ex-post equilibrium from DSIC; zero-normalized IR from an explicit outside option; participant welfare from allocation welfare. |
| Then | **Keep small integration improvements.** | Add input/history-indexed safety and Byzantine adapters and a step-to-finality lemma where a real caller benefits. Reuse existing transcript, sequential-game, probability, and refinement infrastructure before adding another abstraction. |
| Then | **Change implementation-gap findings into specific bridge projects.** | Identify the missing source-to-model, storage, payment, market-liquidity, or cryptographic obligation for the intended application. Record whether a bridge already exists. Do not require every small example to become a complete deployment model. |

I would **not** start by deleting unused predicates, replacing arbitrary `Prop`
requirements with a closed taxonomy, requiring subgame perfection everywhere,
or merging every execution model into one denotation. None of those changes
directly repairs the demonstrated specification mismatches.

## 2. The most consequential errors in the audits

### Conservation: a valid criticism of an abstract identity became an invalid blanket claim

**Change Google Safety and Gab 4–5.** The abstract auction's
`Auction.conservation` holds for every compressed state, so it cannot by itself
test an independently implemented debit/credit routine. Calling its
arbitrary-memory corollary a second, stronger accounting proof would exaggerate
its contribution. The same qualification applies to other derived ledgers.

But [AuctionServer](../Dovetail/Examples/AuctionServer.lean) has separate ledger
fields, actual debit/credit updates in `applyRecord`, `apply_consistent`, replay
induction, and `ledger_conservation`. There is also explicit prepare/commit,
crash, and recovery behavior. The claim that the auction has no transition that
moves assets overlooks this layer. A wrong-recipient or double-charge change
does not automatically preserve the existing consistency proof. Its physical
durable append and actual payment rail still require realization evidence.

Likewise, `refund + payment = escrow` alone does not establish nonnegative
refunds. **Keep that distinction. Drop the claim that negative refunds pass the
whole existing certificate.** [Combinatorial.Result][combinatorial] carries
nonnegative and bounded-payment proofs. The [combinatorial bundle][auctionbundle]
also requires escrow solvency; [shared infrastructure][sharedbundle] requires
funded, nonnegative charges. A positive-bound `payment = 2 * bound` mutation
cannot satisfy those obligations. The new witness checks this directly for
`Result 1 1 1`.

Conservation is also not recipient authorization, exactly-once settlement, or
progress: even a real transfer invariant may permit balanced double transfers
or no transfers. Review these separate properties instead of expecting one
total-balance equation to establish all of them.

### Coalition resistance: the imported audit accidentally promises protection against bribery

**Drop Gab's coalition failure-mode assertion that the cost-sharing and lottery
GSP theorems rule out the illustrated side-payment attack.** Main no-Pareto-gain
claims use utilities without those transfers. Stronger transferable reporting
claims restrict the coalition to truthful beneficiaries.
[CostSharing.Scenarios][costscenarios] and
[FragmentFunding.Scenarios][fragmentscenarios] explicitly prove side-transfer
attacks; the [shared-infrastructure bundle][sharedbundle] even includes
`boundary/side-payments-enable-collusion`. This is a dangerous overstatement in
an audit intended to detect overstatements.

**Drop Gab 8's “every profile” inference.** Assurance compares every deviation
against `allJoin`, whose payoff is 6. It does not give every baseline payoff 6.
The actual `outcomeCoalitions.NoMemberGain 4 allDecline` is false, as the new
checked witness establishes. An upper bound over all outcome distributions is
a valid, strong argument, albeit an easy and unusually cooperative example.
Keep the suggestion to add an example with costly, conflicting coalition choices
if the goal is to exercise a harder reduction.

### Probability and complexity infrastructure already exists

**Drop Gab 13's impossibility claims.** [Probability][probability] defines
`AlmostSure`, `ProbabilityAtLeast`, and `infiniteRun`;
[InfiniteBridge][infinitebridge] connects arena finite laws;
[PathLaw][pathlaw] proves path-law and measurable-event transport.
[Verification][verification] already has `FiniteProbability`, and arbitrary
Lean propositions can be requirements. A law-level property is expressible
even when a particular support-path adapter cannot express it directly.

**Drop the assertion that all resource bounds are fixed-instance results.**
`Sealed.two_rounds` is parameterized by `n`.
[ReliableBroadcast.Guarantees][rbcguarantees] proves
`honestTransmissions C s ≤ 2 * n * n + n` for symbolic `n`.
The lack of a caller of the named `ComplexityBound` wrapper does not erase that
family of bounds. Keep the distinction between honest multicast slots, total
network traffic, abstract rounds, and physical time/work.

Useful follow-up: connect an actual randomized protocol and scheduler to the
existing law-level API, with measurability and a stated fairness probability.
This is integration work, not invention of a missing probability semantics.

### Proposed temporal fixes must be audited too

**Change the termination proposal.** Replacing `Eventually done` by
`EventuallyAlways done` establishes eventual stability, but still permits
`done` at time 0, not-done at time 1, and done forever after time 2. The new Lean
witness checks exactly this. If the requirement is “once complete, never undo
completion,” require persistence from **every** completion, plus eventual
completion. An absorbing `done` predicate gives the desired implication without
changing every existing use of `Termination`.

**Change the proposed `AtomicSafety + CommitCompletion` replacement.** It
allows participant A's effect to become visible before participant B's:
commit is true throughout, A's effect holds from time 0, B's from time 1, and
neither effect disappears. All proposed stability, justification, durability,
and completion conditions hold, but all-or-none visible effects fail at time 0.
That can be a useful staged implementation contract; it does not replace atomic
visibility without a hiding/refinement argument. Durable effects also need a
careful interpretation: a permanent “transfer applied” record is different from
a balance that future valid transactions may change.

**Keep the compact statewise formula as an optional simplification.** The new
witness proves its equivalence to current `Atomicity`, including empty
participant sets. This removes redundant conjuncts; it supplies no new guarantee.

## 3. Decisions on the Google “Audit” tab

| Suggestion or claim | Verdict | What I would retain or replace it with |
| --- | --- | --- |
| Remove trace-level `Safety` because examples use `Model.Safety`. | **Drop** | A predicate on a trace and a quantified assertion over generated executions serve different purposes. Low direct usage is not evidence of a wrong definition. |
| `Always safe` does not express all history-dependent safety on a fixed small state space. Add `HistorySafety`. | **Keep** | Add an input/history-indexed adapter where needed; [arena histories][core] already retain actions, events, and states. An external output absent from the model must first be represented; a history predicate cannot recover an unmodeled channel. |
| Replace safety by arbitrary `SafetyUnder Adm`. | **Change** | Offer it as a low-level conditional schema, accompanied by admitted-run witnesses and an execution/controller coverage bridge for operational claims. `Adm := False` would reintroduce the very vacuity the audits criticize. |
| Sealed auction conservation cannot detect a faulty implementation. | **Change** | True of the abstract derived-ledger equation alone. Review the existing explicit server ledger and its consistency theorem before requesting a new one; see section 2. |
| Same-state agreement proves cross-time agreement inadequately. | **Change** | Keep the distinction and persistence bridge. Drop the implication that current cross-time broadcast/quorum results are absent: the [trace predicate][trace] is cross-time and production protocols prove stronger conclusions separately. |
| A fixed honest set is “broken”; use `honestAt`. | **Change** | Static faults are a coherent model. For adaptive claims choose the intended semantics: honest at each decision, never corrupted, or another condition. An adapter over the adaptive world's corruption state is useful; `honestAt` alone does not choose the security property. |
| Replace `Termination` by `EventuallyAlways`, optionally add quiescence. | **Change** | Keep optional eventual-stability/quiescence predicates; require persistence explicitly for irreversible completion. Global quiescence is not required for a service or broadcast whose participants can finish while other activity continues. |
| Add `finality_of_step`, uniqueness, and frozen-state bridges. | **Keep** | Small useful lemmas. Finality plus per-key uniqueness excludes conflicting durable outcomes. A frozen-state bridge must start when the relevant finalization occurs, not merely assert eventual global freezing. |
| Rewrite `agreement_of_persistence` and restate broadcast finality using the catalog predicate. | **Change** | Add a bridge/corollary if it reduces duplication. Preserve the convenient local-step premise. A definitionally equal restatement improves navigation; do not count it as an additional independent guarantee. |
| Why retain noninjective authentication? | **Drop deletion** | Authentication and injective authentication answer different questions. Use injectivity or explicit replay/deduplication when one authorized event must justify at most one effect. Ordinary authentication need not promise that. |
| All-or-none means abort restores the original state. | **Drop** | The definition constrains selected effect predicates; it does not assert equality to a pre-transaction state. Restoration, compensation, and unrelated state changes need their own specification. |
| Simplify atomicity; add stable decisions and completion. | **Change** | Keep the equivalent simplification if helpful and add a complete bundle. Do not replace atomic visibility with staged effects without a refinement, as explained above. |
| Abort-all and never-started runs must fail generic atomicity. | **Change** | These are validity/progress/nonvacuity questions. Define when valid eligible transactions must commit and when abort is justified. `Startable` only proves existential triggering; `JustifiedAbort` with an unconstrained reason can still accept everything. |
| `ExclusiveResolution` is broken; replace by cross-time `ExclusiveOutcome`. | **Change** | Keep pointwise exclusivity as a building block and offer the stronger cross-time property or derive it from exclusivity plus stable outcomes. Cross-time exclusion alone still allows a commit to disappear without an abort. Use unique transaction identities if requests can recur. |
| Multiple DSIC/ExPostIC/Nash definitions should be consolidated. | **Change** | Keep useful bridge theorems and explicit relationships. Preserve different quantifier scopes: dominance, ex-post Nash, Bayesian IC, and actual-run incentives are not interchangeable. |
| `FullImplementation` has an arbitrary equilibrium predicate. | **Drop as a defect** | Parameterizing the solution concept is useful and the definition also requires equilibrium existence. Pin the actual solution concept in the request; do not silently replace the abstraction with Nash. |
| Finite-horizon Nash and very broad coalition models need scope review. | **Keep** | Name the payoff horizon, intended deviations, and representation theorem. Add stronger continuation incentives only for applications that require them. |

## 4. Decisions on all 16 Gab issue rows

| Row | Verdict | Assessment and actionable replacement |
| --- | --- | --- |
| 1: bounded VCG types exclude budget-constrained bidders | **Change** | Keep explicit domain/utility disclosure. A public valuation bound and a bidder's private liquidity constraint are different concepts. The current bounded, funded, quasilinear model is coherent and its substrate already says so. If budget constraints are intended, add them to types, feasible payments, and utilities; do not treat a utility outside the model as a counterexample to its DSIC theorem. |
| 2: budgeting restart is `rfl` | **Change** | Correctly identifies an assumed atomic durable treasury boundary. [PB Protocol][pbprotocol] explicitly says this, has actual cash/credit/paid fields, and proves transition invariants and replay rejection. Keep a storage-realization task for recovery claims; drop “no replay” and “no theorem about anything.” A short proof is not itself a defect. |
| 3: collateral frontier contradicted by falling AMM prices | **Change** | Keep the missing liquidity-to-retention bridge. Falling average price does not contradict a conservative uniform lower bound over a specified liquidation range. The example violating `retention = 0.9` violates the premise; it does not refute the theorem. Derive the bound from depth, quantity, fees, and support availability before applying the frontier to that pool. |
| 4: all conservation wrappers are vacuous | **Change** | Distinguish accounting identities from transition preservation and recipient correctness. The blanket auction conclusion is contradicted by `AuctionServer.apply_consistent`; Assurance openly documents its compressed ledger. See section 2. |
| 5: negative refunds still receive a certificate | **Change** | Keep “conservation alone is insufficient.” Drop the whole-bundle mutation claim: payment bounds and solvency are additional obligations, including bounds inside `Combinatorial.Result`. |
| 6: empty coalition deviation type | **Keep, with a stronger remedy** | The generic schema really admits empty attack spaces. Require coverage of the intended operational attacks and correct payoff interpretation, not merely `Nonempty`; a single harmless deviation would still be inadequate. Keep restricted attack classes when explicitly intended. |
| 7: memory incentives reduce to one-shot reports, hence vacuous | **Drop the diagnosis; change the follow-up** | Reduction from all controller attacks to effective reports is valuable evidence that retries, later messages, randomness, and memory do not create extra profitable behavior. Keep a multi-stage case study to exercise a different attack surface; do not discard the sealed-mechanism proof. |
| 8: Assurance's coalition result holds at every profile | **Drop** | It holds against the saturated `allJoin` baseline, not arbitrary baselines. The new witness rejects `allDecline` for the actual coalition model. Add a less cooperative example for breadth, not to repair this theorem. |
| 9: zero outside option and unused context field | **Change** | Keep an explicit-outside-option adapter and a participation/abstention bridge. Drop “generic IR is never used”: `Assurance.honest_ir` uses it. Entry costs can be represented in the supplied utility; the current utility omits them. The unused `outside` field is an integration/naming concern, not an inability to express costs anywhere. |
| 10: pure equilibrium and implementation claims | **Change** | Keep exact pure/mixed/behavioral scope labels and check a mixed extension when the application needs it. [Sequential][sequential] already supports PMF-valued behavioral policies. The generic game type can also have randomized strategies. A pure uniqueness theorem is not a full mixed-strategy theorem. Drop the audit's unsupported reassurance that this is always harmless because preferences are strict; mixed/contingent uniqueness needs its own argument. |
| 11: Nash permits noncredible threats | **Change** | True of Nash, and not a defect in its definition. Use existing ranked-game or information-set sequential interfaces for continuation claims and prove their link to execution. State-indexed strategies can retain history in the state; a general arena-to-extensive-form bridge is additional work. |
| 12: static coalition; honest behavior cannot use observations/history | **Change** | Drop the latter assertion: `Arena.Strategy` explicitly receives views, which may contain local history; controller/process interfaces also exist. Keep adaptive corruption/leakage-budget questions. A fixed centralized coalition can already simulate delayed participation of members in its fixed union, within the same observations/budget. Competing coalitions or different corruption budgets require a separate scope argument, not a blanket impossibility claim. |
| 13: no probability of trace events, randomized requirements, or general bounds | **Drop; retain integration work** | Existing probability/path-law APIs and symbolic bounds refute the absolute claims. Support-compatible paths and almost-sure claims remain different; choose the quantifier and prove the scheduler law rather than asserting all support paths terminate. |
| 14: generic welfare is wrong for VCG | **Change** | The bidder-payoff sum can differ from total allocation value when seller revenue is omitted. This is a real risk of using the wrong objective. `Efficient` correctly optimizes its declared welfare; VCG's allocation theorem does not claim efficiency for that different objective. Add an explicit planner objective or include the operator when appropriate. |
| 15: `no_deficit` names have different meanings | **Change, low priority** | A sum-equals-price identity is more precisely a payment-total identity. Whether that is budget balance depends on whose receipts/costs are represented. Equality plus nonnegative price may imply no deficit; rename for clarity, not because a stronger equality makes an invalid inequality proof. |
| 16: trusted sealed service lacks cryptographic realization | **Keep as an explicit boundary** | No cryptographic/wire equivalence follows merely from ideal-service privacy. Retain the qualification already in the code. Recognize the durable auction's real reference-server refinement while keeping authentication, physical storage, and payment implementation obligations separate. |

### Additional failure-mode assertions

- **Keep** empty-deviation, noncredible-threat, pure-versus-mixed, weak-versus-strong
  fairness, and stale-outside-option examples as tests of claim boundaries.
  Do not call them counterexamples to a theorem whose stated scope excludes them.
- **Drop** “entry cost has nowhere to go,” “GSP rules out bribes,” “all bounds say
  nothing at `n = 5`,” and “no randomized property can be a requirement.” Their
  proposed diagnoses are contradicted by the interfaces or existing theorems.
- **Change** mutations of abstract transitions into precise mutation tests of
  the complete implementation/refinement/bundle. “One identity remains true”
  does not imply “the certificate still issues.”
- **Keep** the weak/strong fairness distinction, but **change** the report of a
  585,453-state external run to unvalidated supporting evidence here. The imported
  tab supplies no locally rerun artifact establishing that count. Fair-task
  selection and its relationship to protocol steps are the review obligation.
- **Change** the AMM numerical scenario into a checked premise failure and a
  request for an executable-retention bound. “A position at ratio 1.2 is insolvent
  at 50% liquidation” also needs an explicit liability/payout scenario; a sale
  proceeds calculation alone does not establish that full claim.

### The five proposed structural remedies

| Proposal | Verdict | Preferred form |
| --- | --- | --- |
| Closed typed requirement classes and per-class vacuity checks | **Change substantially** | Optional constructors and metadata can improve review. Keep arbitrary `Prop` for extensibility, along with requester-owned specifications. A fixed shape still admits `safe := True`, a constant observer, or the wrong utility. Per-class checks catch specified degeneracies; they cannot guarantee semantic adequacy. |
| Type-level assumption audit | **Change substantially** | Produce a reviewed manifest of type domains, trusted transitions, observer ports, utility/costs, schedules, time horizons, and size parameters. Do not pretend every constant is a domain premise or that an automatic list establishes completeness or deployment truth. |
| Honest controllers, arena SPE, mixed profiles everywhere | **Change** | Reuse existing controllers, process compilation, ranked games, and `FiniteExtensive`. Prove targeted execution/strategy/recall bridges. Select the equilibrium notion required by the application; do not turn all Nash claims into SPE claims. |
| Add probability operator, scheduler fairness, family-indexed costs | **Change** | Reuse existing probability and bound APIs. Add concrete integrations. “Fair environment” must specify pathwise versus almost-sure fairness and have a feasible witness; restricting environments to an empty set is not progress. |
| One denotation for every model | **Drop as a prerequisite; keep precise bridges** | A federation of proved refinements can be sound and useful. Require the particular law, observer, deviation, cost, or economic bridge needed by the claimed composition. A single huge model does not make incorrect observations or assumptions correct. |

## 5. Meta-audit of the independent semantics recheck

| Finding | Verdict | Correction to my earlier recommendation or severity |
| --- | --- | --- |
| A1: snapshot privacy misses inactive-round correlations | **Change and narrow** | Equal marginals are insufficient for a full retained transcript. The finite XOR witness proves that fact, not a compiled counterexample arena to every adapter. Exploitability depends on whether inactive observations are actually available to the intended adversary and on what the declared view already retains. Keep transcript adapters for that promise; do not report a current certificate failure. |
| A2: time-zero-only release policy | **Keep the witness; change the framing** | The guards exclude some degeneracies but do not guarantee an application-useful promise. Time-zero protection can be a legitimate deliberately narrow contract. Require requester-selected post-interaction coverage when that is intended, not a universal ban on time zero or empty coalitions. |
| A3: different confidentiality horizons | **Change to API/reporting consistency** | The context horizon is explicit data, so “silent” overstates the concealment. Keep clear bounded/all-time names and avoid conflating payoff and privacy horizons where they differ. Different scopes are not automatically a privacy bug. |
| A4: Byzantine property lacks an input argument | **Keep as an additive adapter** | An input/history-indexed signature is useful. Existing arbitrary requirements can state input validity, and state may already encode inputs. Drop any inference that the framework cannot express validity at all. |
| A5: evidence can certify future whole-trace events | **Keep conditionally** | Add past/prefix-bounded evidence for receipts and causal blame; retain whole-trace soundness when certifying a whole-trace claim is intended. Do not silently change all evidence semantics to `Once`. |
| B1: no-arbitrage is a price-band premise | **Keep** | Concrete documentation/scope correction. Either use a price/profit-bound name or prove a link to feasible mint/redeem trades with fees and availability. The algebra is valid and not universally true. |
| B2: Assurance certificates are closed facts | **Change to a design boundary** | The extraction witness is correct. Subject-indexed conditional arguments already express meaningful deployment claims, and dependency sets are conservative declarations rather than claimed minimal logical dependencies. Keep model/deployment separation; do not replace the mechanism without an actual subject-dependent-certificate requirement. |
| B3: ExPostIC listed under DSIC | **Keep** | Generic ex-post equilibrium does not quantify arbitrary opponent strategies. A direct-report bridge requires the appropriate coverage and utility assumptions; surjectivity alone does not settle interdependent-value cases. Current sealed dominance definitions have the right stronger quantifiers. |
| B4: zero-based IR | **Keep, medium for reuse** | Add a named outside-option specialization/adapter. Abstention is a strategy; an outside option is a benchmark. They agree only with a payoff theorem. Current zero-normalized examples are not refuted merely by choosing another benchmark. |
| C1: deviation completeness | **Keep** | Stronger evidence than just inhabitedness. Require coverage of the intended attacks, which may deliberately be resource restricted, rather than forcing every abstract replacement profile into every threat model. |
| C2: eventual consistency | **Keep, change migration plan** | Name the existing guarantee eventual permanent agreement, or retain an alias with explicit documentation. Add separately update-validity/delivery and quiescent convergence or strong-convergence conditions. Do not impose one application-specific “standard” on every replication model. |
| C3: atomicity/finality building blocks | **Keep at low priority** | The source already separates these concerns. A complete settlement bundle and bridge lemmas are useful; the witnesses show non-implication, not broken primitive definitions. |
| C4: trace-identifiable counterfactual blame | **Keep** | Same traces must determine the same minimal repair sets for an exact trace-only classifier. Keep identifiability as a model obligation or explicitly enrich observations/offer weaker classifications. Do not delete a satisfiable definition. |
| C5: narrow finance/reconfiguration/mining models | **Change to catalog scope** | Keep parameterized generalization only where reuse needs it. The two-holder run, finite handover, and conditional finite-horizon mining results can be useful as stated. No automatic medium-severity defect follows from being small. |
| C6: schema/adapter/scenario distinction | **Keep** | Label these separately, link actual users and boundary examples, and distinguish production proofs from audit witnesses. Counts of names and aliases are not counts of independent guarantees. |

## 6. Decisions on the original property review

This report should not be used as an unfiltered task list. Its “verified” label
meant source reading, not compilation, and several “verified” conclusions were
incorrect. Preserve it as a dated artifact with this meta-audit as the decision
record.

### Numbered findings A1–A19

| Finding | Verdict | Disposition |
| --- | --- | --- |
| A1: counterfactual accountability is unsatisfiable/unused | **Drop the headline; change to identifiability** | `tests/AuditRegressions.lean` has a positive classifier. The original copying-player example incorrectly lists `{2}` as a repair even though player 1 still violates. The corrected distinction is minimal repairs `{1}` versus `{1,2}` in the two behaviors. Use recheck C4. |
| A2: empty-coalition privacy holds for every model | **Drop the universal claim** | Activation dependent on hidden history can affect retained memory even with empty input/view tuples. Do not require nonempty coalitions globally. Use the time-zero witness and application coverage review instead. |
| A3: adaptive time-zero privacy | **Keep with scope qualification** | Correct witness; replace generic nonempty-coalition advice with required observation/time coverage. |
| A4: utility-bounded confidentiality | **Change** | Explicit scope/naming issue, not proof that all privacy claims are too short. See recheck A3. |
| A5: marginal observation privacy | **Change** | Valid transcript warning under the intended retained-observation model; not a demonstrated failure of current always-enabled certificates. |
| A6: Assurance dependency reports cannot be meaningful | **Drop** | Closed certificates and conditional subject arguments are different. Conservative dependency policies need not report minimal logical necessity. Keep clear model/deployment reporting. |
| A7: NoArbitrage is a tautology | **Drop that wording; keep the mismatch** | A restrictive pair of inequalities is not true of every price. The useful issue is the absent executable-trade derivation. |
| A8: Terra run is dominant, not a coordination game | **Change** | Correct characterization, already explicit in `exit_dominant`. Keep as a scoped two-holder run witness. Add a multiple-equilibrium run model only if that is a desired research question. |
| A9: IR uses zero | **Keep, qualified** | Keep explicit-outside-option adapter; don't remove zero-normalized IR. |
| A10: Bitcoin has no chain-level conservation | **Drop** | `Chain.execution_conservation`, coinbase accounting, and scheduled-supply links already exist. A final supply bound alone need not imply ownership/exact history; that does not establish that the actual executor accepts duplicate spends. Preserve distinct remaining ownership/history obligations. |
| A11: handover never exercises new committee | **Change** | Old-quorum intersection drives the agreement proof and the old committee is not retired. This is an explicitly limited transition, not generic Byzantine reconfiguration. A guard unused by one invariant proof can still constrain the permitted handover. |
| A12: mining-growth premises unrealistic/impossible | **Change** | Keep concrete sampler coverage as an open obligation. `quarter_rate` is a conditional specialization; `chainwork_lower_tail` is general. A per-hash success estimate is not automatically the failure probability of the caller's candidate-producing trial. Do not call the generic theorem impossible under every intended instantiation. |
| A13: empty/untied coalition deviations | **Keep with coverage remedy** | Operational representation plus payoff agreement, not mandatory unrestricted replacement profiles. |
| A14: free full-implementation/interim functions | **Change** | Keep the algebraic schemas, distinguish them from derived [Bayesian](../Dovetail/Bayesian.lean) semantics, and pin the equilibrium/payoff in application requests. |
| A15: missing input parameter and disabled faults | **Change** | Add input-indexed adapter. Activation is a threat-model choice; idle attacks are legitimate for some properties. For a Byzantine claim intended to allow always-active attacks, require that scope explicitly rather than globally forcing every schedule active. |
| A16: no distributed implementation can satisfy atomicity | **Drop impossibility; keep refinement obligation** | Atomic visible effects are a legitimate abstraction. Statewise atomicity does not by itself establish stable resolution, as already documented. |
| A17: eventual consistency wrong in both directions | **Change** | Correctly identifies mismatch with update delivery/quiescent convergence. Keep permanent agreement as a useful predicate with a precise name. Ongoing writes do not make it unsatisfiable for every model, only incompatible with examples such as continuously lagged replicas. |
| A18: smaller gaps | **Mixed** | Individual decisions below; this group should not be promoted as uniformly verified. |
| A19: economic results true by construction | **Change** | Simple definitions/identities can encode meaningful assumptions or exact accounting. Keep review of source-to-model fidelity, inference limits, and valuation conventions; drop proof-length or cancellation as a universal defect test. See section 8. |

### Every A18 subfinding

| Subfinding | Verdict | Reason/action |
| --- | --- | --- |
| Whole-trace `EvidenceSound` | **Change** | Add causal receipt variant when needed, retaining the whole-trace claim interface. |
| Evidence has no holder/verifier | **Keep as a coverage extension** | Specify verifier/holder observations for transferable evidence; do not assume a global evidence predicate establishes that stronger property. |
| `Freshness` creation time external | **Change** | A trusted timestamp may legitimately be supplied externally. Bind it to issuance/trace evidence when the application claims observed creation. |
| Fairness takes state predicates | **Change** | Use state-augmented actions or transition/trace adapters. This is a representation choice, not an incorrect fairness implication. |
| Process-game deviations have fixed memory type | **Keep as scope label** | The [process-game](../Dovetail/Protocol/ProcessGame.lean) theorem is relative to that strategy type. Do not identify it with universal-memory Nash without a coverage argument. |
| Service-game observer projects away concrete state | **Change** | [Projected utility transport](../Dovetail/Protocol/Game.lean) is valid for that observer. Independently intended costs/leaks need an observer-preservation theorem; the existence of [OpenRefinement](../Dovetail/Protocol/OpenRefinement.lean) does not invalidate the restricted theorem. |
| Always-active `Incentive` has unused idle behavior | **Drop as substantive defect** | Minor API redundancy; a guard deliberately keeps deviations enabled. |
| Impossible quorum threshold still proves agreement | **Change** | Safety can hold without progress. Keep feasibility/progress witnesses when claiming consensus service; don't strengthen every agreement predicate to require a decision. |
| Endogenous demand contract nearly circular | **Change** | The conditional solvency implication is valid; external demand/shock admissibility is the substantive boundary. `shares` do affect state/accounting, but no realistic dilution-to-demand feedback follows automatically. |
| Balanced coalition transfers cancel | **Drop as defect** | Cancellation is exactly why an aggregate bound rules out aggregate improvement under zero-sum transfers. Keep the served-member restriction and distinguish aggregate from individual guarantees. |
| Recovery receives imply retransmission | **Change** | A durable mailbox that receives while a process is down is a legitimate assumption. It does not by itself model a retransmission protocol. Clarify the storage/network boundary. |
| Fair-run witness requires Encodable payloads | **Change** | Distinguish a generic liveness implication from the domain of the supplied fair-run construction. Missing a general witness is not a proof that all other domains have no fair runs. Require an appropriate witness for an instantiated service. |
| Sealing leaks guesses; version store stall unmodeled | **Keep boundaries, change severity** | The membership leak already has retained boundary regressions and the primitive is explicitly integrity-only. A no-op interference step can represent a stutter in an enclosing execution, but primitive invocation alone supplies no adversarial wall-clock availability guarantee. |
| One response can satisfy multiple identical requests | **Change** | Correct for repeated occurrences sharing a key. Use occurrence IDs/injective matching if each request must cause a distinct reply; polling one idempotent operation may intentionally share a result. |
| Pendle discounts versus maturity value | **Keep as valuation-convention review** | State the valuation date, debt accrual, units, and executable redemption convention. Do not pronounce the inequality invalid solely because it compares a current oracle with a maturity-recovery scenario. |

### General issues B1–B6 and the “too generic/specific” lists

| Group | Verdict | Disposition |
| --- | --- | --- |
| B1: unused definitions imply no satisfiable model | **Drop the inference; change the action** | Textual use counts miss equivalent formulations, specialized bridges, and tests. Counterfactual accountability already has a positive witness. Publish usage/example coverage if helpful; do not require deletion or a mirror test for every simple alias. |
| B2: aliases and overclaiming names | **Change** | Keep precise semantics: keyed eventual response is not ordering fairness; eventual completion is not irreversible completion. Price-band naming merits a fix. Reconfiguration deserves scope labeling. Drop “clockTransport is circular”: its deterministic delayed-law construction proves the advertised transport. |
| B3: inconsistent guards | **Change** | Review each intended quantifier. Different coalition sizes/fault bounds and `Set`/`Finset` representations need not be unified. A negative epsilon IR inequality can be a stronger margin claim, not a soundness error. Use a nonnegative slack type only when the API promises slack. |
| B4: duplicate definitions | **Change** | Keep low-cost equivalence/adapter lemmas where clients benefit. Do not treat snapshot versus cross-time agreement or specialized versus symbolic mechanisms as identical just from similar formulas. The list does not justify wholesale deduplication. |
| B5: docstring/code mismatches | **Mixed** | Drop missing-error-bound accusation: [Emulation](../Dovetail/Primitives/Emulation.lean) has `error_nonnegative`. An error of 1 is weak, not invalid. Keep explicit query-only semantics for `boundedError`; it need not use every budget coordinate. RBC conformance is an execution-model connection, not an assumed agreement theorem. Arbitrary requirement propositions are intentional; pin their model connection in reviewed requests. |
| B6: missing financial catalog/manifest entries | **Keep, low priority** | Fraxlend, Vesu, Huma, and Midas are imported models missing from the results table. Fraxlend has a bundle but no manifest in the current tree. List their different coverage states; do not silently give all four certificate status. |
| Free `faulty`, observers, runs, admissibility | **Keep as instantiation obligations** | Reject degenerate choices in the application request. Do not remove reusable mathematical parameters; [computational privacy](../Dovetail/Privacy/Computational.lean) already supplies a substantive machine-class adapter. |
| Fixed four-node/scenario witnesses | **Change** | Preserve boundary examples; generalize only the dimensions needed for reuse. Closed examples are weak evidence for a universal positive claim but can be decisive counterexamples to one. |
| Placeholder point priors | **Keep as future-use warning** | Point priors do not weaken existing all-type ex-post guarantees. Review them before reusing the setup for supported-type or Bayesian claims. |

The original proposed priority list therefore changes substantially: **drop**
mandatory nonempty coalitions, deleting counterfactual accountability, removing
Assurance, and adding already-existing Bitcoin conservation. **Keep** coalition
coverage and better property documentation. **Change** blanket nonvacuity and
generalization projects into the targeted work in section 1.

## 7. Historical audits: retain fixes, retire stale open findings

| Report | Keep | Drop or change |
| --- | --- | --- |
| Historical `SEMANTIC_REVIEW.md`, R1–R10 | The specific before/after counterexamples for history order, empty environments, cross-time agreement, outcome-linked atomicity, published evidence, active privacy, actual Bayesian utilities, memory, operational auction, and prior-event authentication. | Drop treating the pre-repair descriptions as the current API. Its repair table explicitly supersedes them. Remaining source/observer/implementation bridges must be assessed on current code. Historical bare proof commands must be wrapped in the current limiter if reproduced. |
| September 20 deep audit A1–A3 | Default-network scheduler recall/activation boundary; module-origin auditing; documentation freshness. Keep hardware leakage, code-replacement, and auction-scope qualifications. | Module-origin auditing is implemented. Stateful async execution exists separately, so a default-network restriction is not a framework-wide impossibility. Change the historical claim that `lean -t0` rechecks imported proofs: September 28 established the need for explicit proof-body replay. |
| September 21 deep audit V1/V2/R1/C1 | Structural metadata decoding, isolated backend, input fingerprints, and transparent package composition; preserve exploit regressions. | Mark repaired, not newly open. “No kernel bypass found” describes that review's result, not absence of a bypass; the later skipped-kernel-check exploit demonstrates the distinction. |
| Historical Bitcoin Script review | Exact distinction between evaluator correspondence, computed fixtures, authorization extraction, cryptographic hardness, and deployed/Core equivalence. | Preserve subsequent primality corrections and do not present obsolete missing-proof entries as current. Prime moduli still do not alone prove all curve/security claims. |
| September 28 repository audit | Proof-body replay, unsigned-version and DER-overflow regressions, and expanded provenance are concrete, evidence-backed corrections. | Do not present historical pass counts/fingerprints as today's tree. “No further defect found” is not an assurance of semantic completeness. No new full verifier exploit audit was performed here. |
| October 1 follow-up | Requester-owned specs, default-deny policies, nonempty runs/triggers, memory incentives, operational continuation games, repair-based accountability, and renaming the KT schema. | These are implemented mitigations, not a reason to call semantic adequacy automatic. Retain precise inspection-versus-replay and scoped-versus-full validation distinctions. |
| Extension audit/validation | Shared threat contexts, retained inactive observations, open ports, progress/law refinements, executable fragment, and reviewed privacy packages. | Change any reading of “reviewed” as a proof of useful application scope. The time-zero policy witness remains compatible with these packages' limited nonvacuity guards. Random scheduler laws, physical RNGs, ports, and extraction boundaries remain explicit. |
| Current Bitcoin audit and mining validation | Monetary safety versus ownership/finality; generic versus concrete primitives; finite sampling coverage versus actual hashing; network partitions and valid reorgs. | The absolute sentence “No ... chain-growth ... theorem” should distinguish the now-existing conditional finite-epoch chainwork-growth theorem from standard concurrent-network security. The separate IID catch-up walk is still not that network theorem. |
| Stablecoin/proof/mining validation records | Versioned scope, source fingerprints, distinct axiom and kernel checks, and honest reporting of which workflow ran. | Do not aggregate overlapping dependency counts into theorem counts or promote focused replays to whole-library replay. These records support logical checking, not market/deployment equivalence. |

The overview tab and repository audit guide have the right criterion:
**an explicit, accurate limitation is not by itself a formal defect**. Apply it
consistently to their own rankings. In particular, the guide's DSIC list should
qualify general `ExPostIC`, and statements that a generic predicate “is used”
should distinguish direct instantiation from a protocol-specific equivalent
statement. The ten highlighted proofs otherwise need their accompanying
boundaries to remain attached when quoted.

## 8. Economic-risk audits and the criticism of “proofs by construction”

**Keep** the mathematical stress models and their boundary inequalities.
**Drop** the idea that an `rfl` proof, cancellation, or a specially chosen
witness is automatically useless. **Change** “mechanism/current exposure
confirmed” into a statement whose evidence level is explicit: source-model
implication, source correspondence, dated deployment observation, reachable
transaction, or realized loss. The first does not establish the others.

The economic-risk document already supplies many of these qualifications, but
its results table sometimes makes a stronger live claim than the local Lean
artifact can support by itself. In particular, “current hidden insolvency” needs
dated account state, executable proceeds, and a valuation convention; a chosen
thin-pool marginal price is not automatically final recovery or a realizable
large sale. This meta-audit does not verify those external facts.

| Model/report | Keep | Change or drop |
| --- | --- | --- |
| E-Pay | Conditional liquidation-profit/break-even inequalities. | Keep matching deployment, sale execution, rounding and fees as unestablished here; don't call every live liquidation loss-making without those premises. |
| StableBase | Repayment moves debt away from a strict activation threshold. | `repayment_only_path_stays_bootstrap` is an endpoint monotonicity implication, not an execution-path model. Rename accordingly or add a transition induction. Drop unconditional permanent-deadlock wording. |
| JuiceDollar | Exact reserve-loss/profit equality with capacity conditions. | Preserve ordering/emergency-action and actual bridge-capacity obligations; an algebraic path need not be executable now. |
| Goldfinch | The `qL/T` loss allocation comparison. | Keep cash, checkpoint ordering, pending loss, and source/rounding correspondence conditions. “Strongest finding” is an assessment, not a proved ranking of deployed exploitability. |
| Clearpool | Feasible withdrawal to warning and its liquidity arithmetic. | An arbitrary net-worth input shows independence of the warning test, not borrower solvency in reality. Preserve warning/default distinction and the cure interval. |
| Wildcat | Reserve-shortfall and exact cure amount. | Preserve positive penalized-time and eventual-payment conditions. Drop inference of profitable extraction from a mere delinquency trigger. |
| Maple | Gross-versus-recovery price gap and leverage threshold. | Setting debt equal to the borrow limit legitimately constructs a counterexample. It does not establish existence of such an account or a reachable draw in deployment. |
| USD3/Pendle | Junior-buffer loss propagation and conditional non-recourse draw incentive. | State present/maturity valuation and debt accrual conventions. Oracle independence is assumed in the model and must match the source; it is not established by the ignored `_recovery` argument. |
| sUSDv | Conditional propagation of an unreported recovery loss through the chosen wrapper model. | Keep allocation size, report latency, fees, and executable recovery as independent inputs. Do not equate a stress value with a measured present loss. |
| ynRWAx | Conditional oracle/exit mismatch and liquidation-profit inequality. | Require dated deployment/account/quote evidence for “current” claims; preserve size-dependent price impact and final redemption uncertainty. |
| fxSAVE/Pendle | NAV sensitivity and direct-feed versus time-only-feed distinction. | Fix the same-time/unit valuation convention; source correspondence and fixed-composition assumptions must remain visible. |
| Agua | Loss-insensitive virtual-price model and LLTV buffer. | Ignoring recovery in the definition captures an assumption, not evidence that every real update path ignores it. Verify the source and update interval separately. |
| Morini | Stale stored-answer interval and conservative LLTV threshold. | Preserve report timing and recovery as conditional inputs. Don't read the severe witness as a probability estimate. |
| EUTBL/eurSAFO | Leverage thresholds and permissioned-transfer reachability conditions. | The Boolean gate does not establish that no approved liquidator exists or a pause is active. Keep actor permissions and live state separate. |
| Fraxlend/Vesu/Huma/Midas | Keep the scoped arithmetic/identity models for reference. | Repair catalog coverage and distinguish imported module, bundle, manifest, and validation status. Identity updates need a source-model justification, not longer algebraic proofs. |

An oracle-healthy conjunct at `debt = borrowLimit` is intentionally easy; the
counterexample's useful content is the simultaneous **positive shortfall** and
the assumptions allowing that position. Conversely, naming an identity
“recovery invariant” does not prove the modeled oracle accurately represents
the deployed code. Both observations belong in the review.

## 9. Validation and how to use this decision record

Added [MetaAuditChecks.lean](MetaAuditChecks.lean) with four focused checks:

1. Eventual stability permits an earlier completion reversal.
2. The proposed compact atomicity formula is equivalent to the current formula,
   including empty participant sets.
3. Assurance's actual coalition model does not resist all deviations at the
   `allDecline` baseline.
4. An overcharge of 2 cannot inhabit the existing combinatorial result with
   escrow bound 1.

Both commands passed, sequentially under the repository's default 2 GiB
process-tree limiter:

```sh
python3 scripts/resource_limited_run.py -- lake build Dovetail.Examples.Assurance Dovetail.Mechanisms.Combinatorial.Protocol
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/MetaAuditChecks.lean
```

The focused dependency build completed with existing linter warnings. The final
witness check reported: `Meta-audit witness axiom audit passed for 5 declarations.`
Those declarations include generated/supporting entries; there are four named
assertions above. Only `propext`, `Classical.choice`, and `Quot.sound` were
permitted in their recursively collected dependencies. This is not an independent
replay of all imported proof bodies.

All local Markdown link targets in this report were checked to exist. These
audit witnesses are separate from production modules and proof counts.
The earlier semantic witnesses remain evidence for their exact statements,
including their explicitly limited finite privacy table.

No production definitions, requirements, or historical audit contents were
changed for this meta-audit. A full library/kernel/CLI rerun and live economic
deployment audit were not performed. Read “Keep” as a recommended action or
retained scoped result, not a claim that that action has already been implemented.

[trace]: ../Dovetail/Properties/Trace.lean
[core]: ../Dovetail/Core.lean
[verification]: ../Dovetail/Protocol/Verification.lean
[combinatorial]: ../Dovetail/Mechanisms/Combinatorial/Protocol.lean
[auctionbundle]: ../Dovetail/Examples/CombinatorialAuction.lean
[sharedbundle]: ../Dovetail/Examples/SharedInfrastructure.lean
[costscenarios]: ../Dovetail/Mechanisms/CostSharing/Scenarios.lean
[fragmentscenarios]: ../Dovetail/Mechanisms/FragmentFunding/Scenarios.lean
[probability]: ../Dovetail/Probability.lean
[infinitebridge]: ../Dovetail/InfiniteBridge.lean
[pathlaw]: ../Dovetail/Refinement/PathLaw.lean
[rbcguarantees]: ../Dovetail/Consensus/ReliableBroadcast/Guarantees.lean
[pbprotocol]: ../Dovetail/Institutions/ParticipatoryBudgeting/Protocol.lean
[sequential]: ../Dovetail/Sequential.lean
