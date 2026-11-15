# Second-order meta-audit — 2026-10-12

This audits every report in `audits/`, including the
[meta-audit](META_AUDIT_2026-10-12.md) that adjudicated the others.

**The meta-audit is reliable as an index of what exists in the code, but less
reliable as a judge of what other reviewers claimed.** Its two Lean witnesses
reproduce and its links resolve. Most of its factual corrections hold against the
source. However, seven of its verdicts should change. In most of those it
refutes a stronger paraphrase than the reviewer wrote, and in one (Gab row 8)
its own Lean witness supports the reviewer it overruled. Two more verdicts stand
but rest on wrong evidence. It also treats as unavailable a set of external
witnesses that could be fetched. All 12 of those witnesses compile against the
current tree.

The meta-audit says a finding must "identify the exact proposition". Sections
2 and 6 apply that standard to the meta-audit itself.

## Scope and evidence

Reviewed on 2026-10-12 against the same working tree: `f1d131d` plus the
uncommitted economic-risk work.

| Input | Treatment |
| --- | --- |
| [Meta-audit](META_AUDIT_2026-10-12.md) and [its witnesses](MetaAuditChecks.lean) | Every verdict row checked for (a) whether it represents the source claim accurately and (b) whether its cited evidence exists and says what it claims. Witnesses rerun. |
| [Property review](PROPERTY_REVIEW_2026-10-12.md) | Findings re-checked wherever the meta-audit overruled them or the evidence was disputed. |
| [Semantics recheck](PROPERTY_SEMANTICS_RECHECK_2026-10-12.md) and [its witnesses](PropertySemanticsChecks.lean) | Every finding's evidence re-checked; witnesses rerun. |
| [Google tabs](google-doc-audits-2026-10-12/README.md) | All three re-read. The live document was compared word by word against the import (see P6). |
| `angelo-audit` branch, commit `8d84bc9` (2026-10-09) | Fetched read-only through the authenticated GitHub API. All 12 Lean files were compiled against the current tree; see section 5. |

Method: about 70 contested factual claims were checked against source in four
read-only passes, by area. Every claim that changes a verdict below was then
re-read in the main pass. The new [witness file](SecondOrderAuditChecks.lean)
checks in Lean what the meta-audit argued only in prose, plus the two disputed
readings that its existing witnesses do not settle.

**Labels:**
- **Revise** means the meta-audit's verdict should change.
- **Correct evidence** means the verdict stands but its stated reason is wrong or incomplete.
- **Upheld** means it was confirmed against source.

## 1. Verdicts that should change, and two that rest on wrong evidence

| Item | Meta-audit | Revised | Evidence |
| --- | --- | --- | --- |
| Gab row 8: Assurance coalition theorems | **Drop** | **Change.** Keep Gab's substantive point: the `CoalitionModel` verdict follows from a global payoff bound and ignores what a coalition can actually do. Drop the literal "every profile" wording and "evidence of nothing". | `outcomeCoalitions` gives every coalition `Deviation := PMF State`, its docstring says "even includes distributions no feasible coalition can induce" ([Assurance](../Dovetail/Examples/Assurance.lean):233–251), and the proof is `honest_payoff` plus `randomized_payoff_bounded`. New witness `assurance_coalition_model_ignores_capability`: `allDecline` is Nash, yet the coalition model rejects it at bound `k = 1`, using a singleton that "deviates" to a funded outcome it cannot reach. The meta-audit's own `allDecline` witness has the same cause, so it supports Gab rather than refuting him. The meta-audit's description of this proof as "a valid, strong argument" holds for "valid" only: the argument works only because `allJoin` attains the global maximum. |
| Gab row 5: escrow conservation | **Drop** the "whole-bundle" claim | **Change.** Gab made no whole-bundle claim. He wrote "only `payment_bounded`/`solvent` would fail." Gab is right about one requirement and wrong about the other. | CombinatorialAuction `payments/escrow-conservation` (`CombinatorialAuction.lean`:35) is an identity that holds for every payment vector. New witness `escrow_identity_any_payments`. SharedInfrastructure `funding/refunds-plus-cost-equals-escrow` (`SharedInfrastructure.lean`:37) uses `totalCost`. Given the identity, it is equivalent to exact cost recovery (new witness `refunds_plus_cost_iff_cost_recovery`), so the `p := 2·bound` mutation makes it false. The meta-audit's `Result 1 1 1` witness is valid but refutes a claim nobody made. |
| Google Audit tab: agreement under adaptive corruption | **Change** ("A fixed honest set is 'broken'") | **Keep, with the adapter as the remedy.** | The paraphrase drops the source's qualifier: "looks broken **for adaptive honest cases**", and "the property is correct when the faulty nodes are fixed in advance". The cited gap is real. `Request.Safety` gives its invariant only `w.state` (`AdaptiveThreat.lean`:200–203), and `Machine.step` never receives the corrupted set (:33). Expressing honest-at-decision agreement therefore requires a hand-written `Prop` over `World`. The branch witness `Agreement.lean` compiles and proves `no_static_honest`. |
| Original review A6: Assurance dependency reports | **Drop** | **Change.** Use the same decision as the meta-audit's own row for recheck B2: a closed certificate is a design boundary. | All A6 facts hold. All 10 `Assurance` instances use `certificateDependencies := []`. The module docstring says "Proof-connected dependency reports" (`Protocol/Assurance.lean`:4). The meta-audit rejects A6 in section 6 while keeping the same issue as recheck B2 in section 5. Only the headline "cannot be meaningful" is too strong, because `Argument.conclusion` is subject-indexed. |
| Original review A10: Bitcoin conservation | **Drop**; priority list calls conservation "already-existing" | **Change.** Drop "only per-transaction conservation exists". Keep "no chain-level no-double-spend or exact chain-level accounting theorem". | `execution_conservation` (`Chain.lean`:105) is an equality over **one block's** transaction list. At chain level, `replay_monetary` and `replay_supply_cap` (:269, :312) prove only `Monetary` (`balance ≤ allowance`). No chain-level no-double-spend theorem exists. The recheck's correction #4 states this accurately; the meta-audit's summary is broader than either the recheck or the code. |
| Gab row 13: probability | **Drop; retain integration work** | **Change.** Keep the descriptive gap. Drop the claims that something "cannot be expressed" and the undercount of standalone chains. | The API exists, as the meta-audit says. But `ProbabilityAtLeast` and `FiniteProbability` have no uses, and no requirement states `AlmostSure` or a path-law event about a protocol's own arena. `almost_sure_termination` (`LeaderElection.lean`:57) is in no bundle. Gab is wrong that "no failure-probability property can be a requirement": `mining/finite-query-chainwork-lower-tail` (`Examples/Bitcoin.lean`:34) is a certified finite-law failure bound. His "one standalone chain" also omits the IID mining race (:183). |
| Gab row 12: honest strategies | **Drop** "history-dependent honest behaviour is excluded" | **Change.** The claim is false in principle. In practice, certified honest profiles have no private memory and see only what the current state records. | Views are functions of the full history (`Core.lean`:61), so the meta-audit is right in principle. But the certificate layer's honest slot is `Model.honest : arena.Profile` (`Verification.lean`:16), with no private memory, while deviators get `Memory`. Every concrete arena's `observe` projects the current state or returns a constant. Controller and process interfaces exist but cannot fill a certified honest slot, so citing them does not answer the row. |
| Gab row 2: budgeting restart | **Change**; "drop 'no replay' and 'no theorem about anything'" | **Correct evidence; Gab's diagnosis stands.** | "No theorem about anything" is not in Gab's text. "Replay" changes meaning between the two reports. Gab means crash-log replay, which is absent: there is no crash model. `replay_rejected` (`PB/Protocol.lean`:122) rejects duplicate payment requests. The meta-audit is right that the module discloses an atomic durable treasury (:4–6) and proves real payment invariants. |
| Gab row 4: derived-ledger conservation | **Change** | **Correct evidence.** | Gab scoped the claim to specific certificates, not "the auction has no transition that moves assets". For counter-evidence the meta-audit cites `apply_consistent`, which is not a certified requirement. The certified one is `server/materialized-ledger-conservation` (`AuctionComplete.lean`:56). That statement is a sum equal to 12, proved from `replay_consistent` and the derived `Auction.conservation`. A wrong-recipient mutation of `applyRecord` would leave the statement **true**, while a double charge would make it false. The `crash_preserves`/`recover_preserves` lemmas are `rfl` (`AuctionServer.lean`:111–112). Seven use-case conservation requirements are identities over outcome values, not even states (for example `BandwidthMarket.lean`:43). Gab was underweighted there. |

Smaller evidence corrections, with the verdicts unchanged:

- **Gab row 1.** The certified rebuttal is stronger than the one the meta-audit
  gave: `theory/unbounded-bundle-DSIC` certifies dominance over unbounded `ℚ`
  valuations (`CombinatorialAuction.lean`:18). Budget constraints remain
  unmodeled.
- **Gab row 9.** Gab is literally wrong that the generic IR is never used. But
  `honest_ir` uses it with outside option 0 (`Assurance.lean`:210), which
  supports Gab's point. All 13 `OperationalContext` constructions set
  `outside := 0`, not "ten" as Gab wrote; the count is 12 at HEAD.
- **Original review B5.** The `Emulation` field is `nonnegative`
  (`Emulation.lean`:60); there is no `error_nonnegative`.
- **Complexity.** The meta-audit's symbolic-`n` exemplar,
  `quadratic_transmission_bound`, has no reachability hypothesis and holds for
  every state. It bounds slot capacity, not traffic in an execution. Of Gab's
  list, only `termination_within_four` is genuinely fixed.
- **Gab row 3.** Gab's numbers are correct. The ratio-1.2 insolvency claim
  follows under the natural reading: break-even needs an average price of at
  least 0.833. The theorem is still inapplicable, not refuted, as the
  meta-audit says.

## 2. Process findings about the meta-audit

**P1. It treated available evidence as unavailable.** The `angelo-audit`
witnesses were readable with the repository's own authenticated `gh`. The
meta-audit says its "attempted web reads" failed and assumes nothing about
them. Section 5 shows they would have confirmed most of its section 3 and
strengthened two rows it weakened.

**P2. It reviewed its own work.** The meta-audit calls the recheck "my
independent recheck". It gives the recheck's 15 findings 0 Drops, compared
with 3 of Gab's 16 rows and 9 rows of the original review. The changes it
makes to the recheck (A1, A2, B2) mostly restate qualifications the recheck
already contained. This pass found the recheck's facts accurate apart from one
line reference (A4 cites `ThreatContext.lean`:42; the definitions are at 38
and 43). The verdicts on the recheck therefore stand, but those rows should be
labeled as self-review.

**P3. It refuted stronger paraphrases than the reviewers wrote.** This affects
Gab rows 2, 5 and 8 and the Google agreement row (section 1). The defect is the
one the meta-audit criticizes in others. Future decision rows should quote the
adjudicated sentence.

**P4. It treats a broken proof as a failed certificate.** "A wrong-recipient
change does not automatically preserve the existing consistency proof" is about
proof scripts. A certificate is its statement. A mutation test asks whether the
statement becomes false, and here it does not.

**P5. It leaves some claims unadjudicated.** Gab's "Issues by property"
statement that Assurance's unique-SPE result is "hand-stated" is not addressed,
and it is wrong. `SPE` is `extensive.SubgamePerfect` over an extensive form
built from the real transition (`Assurance.lean`:333–405). The welfare row (b)
(equal treatment of the (10, 1) and (5, 5) equilibria) is not addressed. The
original review's request to keep `ContinuationNash`/`KTIncentiveBound` out of
the guarantees list is not addressed either. None of these is consequential.

**P6. The record is reproducible and the snapshot is current.**
- Both witness files reproduce: 5 and 28 declarations, with standard axioms only.
- All local links resolve: 39 in the meta-audit, 42 in the recheck.
- The Google document was modified at 16:11 UTC, after the 10:06 snapshot. The
  current text matches the import word for word, apart from equation rendering
  and a truncated final sentence in the fetch. Comments were not compared.

**P7. The import README leaves a count unexplained.** The tabs total 824
paragraphs (279 + 357 + 188), but the cross-check reports 659 matching
paragraphs. The formatted export has about 160 empty block elements, so the
check probably skipped blank paragraphs. The README should say so.

## 3. Upheld meta-audit corrections

These were confirmed against source. The reviewer's claim is wrong as stated
unless noted.

- **Original review A1.** The repair example is wrong: `{2}` is not a repair.
  An exact positive classifier exists (`tests/AuditRegressions.lean`:74). The
  recheck's `{1}` versus `{1,2}` obstruction is correct.
- **Original review A2.** The universal claim fails because
  `active : Hist → Bool` reads the global history (`ThreatContext.lean`:15). An
  empty coalition's memory changes only on active rounds
  (`Controllers.lean`:63–64), and that memory is observed. This is a
  source-level argument only; no witness exists.
- **Original review A7.** `NoArbitrage` is not a tautology. The missing
  executable-trade bridge is real: the docstring and `STABLECOINS.md` describe a
  derivation that the definition does not contain.
- **Original review A16.** The impossibility claim overstates; this is a scope
  issue. **A18 Endogenous:** `shares` is read (`Endogenous.lean`:41).
  **B2:** `clockTransport` is deterministic repetition, not circular.
- **Gab coalition (a).** Side-payment attacks are certified boundaries
  (`SharedInfrastructure.lean`:52, `FragmentFunding` `side_transfers_break_resistance`).
  Gab is right only for CostSharing coalitions whose members are all already
  served (`coalitions/served-members-with-side-transfers`, :24).
- **Gab row 10.** The "strict preferences" reassurance is false: `allDecline` is
  Nash through indifference.
- **Gab row 7.** The reduction to one-shot reports is accurate and is not
  vacuity. One exception: in the SealedAuction arena a second-round submission
  is effective, but the round-2 view still carries no opponent information.
- **Complexity bounds.** `two_rounds`, the RBC slot bound,
  `residual_scan_bound`, `transition_work_bound` and `catchup_bound` are
  symbolic.
- **Recheck B3.** Both `DOVETAIL_AUDIT.md`:349 and
  `RANKED_PROPERTIES_PROOFS_PRIMITIVES.md`:157 list `ExPostIC` under DSIC.
- **Historical and documentation claims.**
  - The sentence at `BITCOIN_AUDIT.md`:92 ("No ... chain-growth ... theorem")
    conflicts with the certified `chainwork_lower_tail`.
  - The `c0ee316` reports exist and were later deleted.
  - The September 20 audit described `lean -t0` as "zero-trust import
    rechecking". The `debug.skipKernelTC` exploit later recorded on
    September 28 showed that this was not enough.
- **Economic risk.**
  - `ECONOMIC_RISK_AUDITS.md`:28 says "Current hidden insolvency ... confirmed",
    while the document's own evidence level is model implications.
  - `StableBase.repayment_only_path_stays_bootstrap` models no path.
  - Maple's first conjunct is `¬ borrowLimit < borrowLimit`, and its `State`
    has no debt field.
  - Fraxlend, Vesu, Huma and Midas are missing from the results table, and none
    has a manifest.
- **Temporal proposals (section 2), now checked in Lean.** The proposed
  `AtomicSafety + CommitCompletion` contract admits staged visibility
  (`proposed_contract_allows_staged_visibility`), although it does reject
  abort-then-commit. Cross-time `ExclusiveOutcome` lets a commit vanish. An
  unconstrained `JustifiedAbort` reason accepts every abort.

## 4. Issues no audit raised

- **Requirements that only look model-linked.** Some requirements are
  universal statements inside a fixed model. For example, the RBC bundle's
  `cost/quadratic-honest-transmissions` (`ReliableBroadcast.lean`:55) ranges
  over every `n` and value type, inside a bundle whose model is fixed. This is
  a concrete instance of recheck C6.
- **Durability by construction in AuctionServer.** Its crash and recovery
  durability holds by `rfl`, exactly like the budgeting restart the meta-audit
  defended. What the server adds is a model of volatile pending state.
- **A per-bidder check that is proved but not certified.** `replay_consistent`
  (stored ledger equals the derived ledger, per bidder) would detect
  wrong-recipient bugs, but only the coarser sum is certified.
- **Wrong location in the economic-risk audit.** `ECONOMIC_RISK_AUDITS.md`:5–6
  places the bundles under `protocols/economic-risks/`. They are in
  `Dovetail/Examples/EconomicRisks.lean`, and that directory holds only 14
  manifests.
- **Cited evidence missing from the repository.** The same document cites
  "live" and "deployment" reports that are not here. The Huma and Midas
  docstrings also cite external evidence that is not present.
- **Unused catalog predicates.** `Properties.Finality` has no production use,
  and `Atomicity` appears only in a negative regression. The Google tab notes
  this, but the meta-audit does not carry it into its catalog recommendation.

## 5. The `angelo-audit` witnesses

Each file was compiled with `lake env lean -j1 <file>` under the limiter, as
its README prescribes. All 12 exit 0 with no errors, and all 44 `#print axioms`
outputs are within `propext`, `Classical.choice` and `Quot.sound`. The branch
README marks only `ExclusiveResolution` and `TransactionResolution` as checked
by Angelo. The files remain on the branch and are not imported here.

| File | Shows | Bearing on the meta-audit |
| --- | --- | --- |
| `01-safety/SnapshotSafety.lean` | `Model.Safety` cannot express "no rollback"; a state log can | Supports "Keep HistorySafety". |
| `01-safety/InvisibleOutputs.lean` | Unmodeled replies can conflict while states agree | Supports its "must first be represented" caveat. |
| `02-agreement/Agreement.lean` | No static honest set separates the two adaptive runs | Revises the agreement row (section 1). |
| `04-finality/Finality.lean` | Persistence is fine; a bad `finalized` predicate is the risk | Supports "Keep finality and uniqueness lemmas". |
| `07-.../Atomicity.lean`, `ExclusiveResolution.lean`, `TransactionResolution.lean`, `TransientResolution.lean` | Retry pays twice; effects vanish; `abortAll` resolves; `Atomicity` implies `ExclusiveResolution` | Upholds its "Change" on exclusivity and its nonvacuity remarks. |
| `10-dominant-strategy/Dominant.lean`, `ExPostIC.lean` | A restricted strategy space hides shading; `ExPostIC` is weaker than dominance | Independent support for recheck B3. |
| `11-nash/Nash.lean` | `FullImplementation` can be rigged; `RobustNash` with horizon 0 holds trivially | Supports "pin the solution concept" and "name the horizon". |
| `12-coalition/Coalition.lean` | An empty deviation space makes the prisoner's dilemma "resistant" | Supports Gab row 6 and recheck C1. |

## 6. Revised recommended work

The meta-audit's section 1 still stands, with these changes:

1. **Amend the decision record** for the rows in section 1 above. Quote the
   adjudicated sentence in each row, and label the rows that are self-review.
2. **Raise the adaptive-history safety adapter to "Keep".** It should take a
   predicate over `World`, including `corrupted` and the transcript, and should
   come with Angelo's two runs as regressions.
3. **Relabel derived-ledger requirements as accounting identities.** This
   covers SealedAuction, Assurance and the seven use cases. Also certify the
   per-bidder `replay_consistent` statement, not only the sum.
4. **Label Assurance's `CoalitionModel` as a global-bound over-approximation**,
   and add an example whose deviation space depends on `C`.
5. **Fix the documentation:**
   - `BITCOIN_AUDIT.md`:92;
   - `ECONOMIC_RISK_AUDITS.md`:5–6 and :28;
   - the DSIC listing of `ExPostIC` in both guides;
   - the "Proof-connected dependency reports" docstring;
   - the import README's paragraph count.

## 7. Validation

Each step below ran sequentially under the default 2 GiB limiter:

```sh
python3 scripts/resource_limited_run.py -- lake build Dovetail.Examples.Assurance Dovetail.Mechanisms.Combinatorial.Protocol Dovetail.Properties.Trace Dovetail.Privacy.AdaptiveSpecification Dovetail.Protocol.Assurance Dovetail.Mechanisms.Sealed Dovetail.Finance.Stablecoin.Collateral
python3 scripts/resource_limited_run.py -- lake build Dovetail.GameTheory Dovetail.OperationalContext Dovetail.Protocol.Verification
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/MetaAuditChecks.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/PropertySemanticsChecks.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/SecondOrderAuditChecks.lean
```

Results:
- The builds completed, with existing linter warnings only.
- The witness checks reported 5, 28 and **32** declarations, permitting only
  `propext`, `Classical.choice` and `Quot.sound`.
- The 32 cover the seven named theorems in the new file plus its local
  definitions and generated structure declarations.

Not done:
- a full library build, an `Audit.lean` run, or kernel proof-body replay;
- verification of external deployments or of Gab's 585,453-state run;
- a comparison of Google comments.

The source passes read code; they did not build it. Load-bearing claims were
re-read directly. No production source, and no existing audit text, was
changed.
