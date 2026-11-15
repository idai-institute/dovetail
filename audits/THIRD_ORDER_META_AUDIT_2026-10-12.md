# Third-order meta-audit — 2026-10-12

Claude's [second-order audit](SECOND_ORDER_META_AUDIT_2026-10-12.md) materially
improves the decision record. **Keep its corrections to my attribution, its
distinction between accounting identities and cost recovery, its adaptive-safety
recommendation, and its narrower description of Bitcoin accounting.** My first
meta-audit sometimes answered a broader claim than the reviewer made.

**Change three parts of Claude's reasoning:** an over-approximation can give a
strong, sound sufficient proof even when it is incomplete; a theorem absent
from the named requirement list can still be checked through proof dependencies;
and a bound valid for every state does not cease to apply to execution states.
These distinctions affect the remedies, not just the terminology.

**Drop the idea that another round of verdict labels settles a dispute.** The
useful deliverable is a precise application requirement, a demonstrated mismatch,
and an appropriately scoped repair. This report records those decisions without
rewriting either prior audit.

## Scope and method

This is another review by the author of the first meta-audit, so the corrections
to that report are **self-review**, not independent corroboration. Claude's report,
the quoted Google-tab passages, the local witness files, and the relevant source
definitions were compared against the working tree based on `f1d131d`, including
the existing uncommitted economic-risk work. No production source was changed.

The previously unavailable branch is now pinned locally at commit
`8d84bc963b85e59af659bfa7e8bad8e37247ed9c`. The
[source files](evidence/angelo-audit-8d84bc9/README.md) and
[provenance/hashes](evidence/angelo-audit-8d84bc9/provenance.json) were retrieved
read-only through authenticated `gh`. This corrects my earlier evidence-gathering
failure. The copied README remains the original author's text, including its
original review-status labels and source-relative links.

**Keep** means adopt the proposed action or retain the scoped finding. **Change**
means replace its diagnosis or remedy as described. **Drop** rejects that
assertion or proposed action, not the underlying source artifact.

## 1. The nine disputed decisions

### T1. Assurance: keep the precision warning, reject the inference of weak proof

Claude writes that the global-bound argument is “valid” but not “strong,” and
that my `allDecline` witness supports Gab. **Change this assessment.**

Three different claims were being mixed:

1. `outcomeCoalitions` allows every coalition to choose every distribution over
   terminal states. This is an intentional **over-approximation** of capability.
2. Proving no gain against that larger class is a sound sufficient way to prove
   no gain against represented feasible attacks. Its universal conclusion is
   stronger, not weaker, than the corresponding restricted conclusion.
3. Failure against the larger class need not imply a feasible profitable attack.
   Claude's singleton/`allDecline` example demonstrates this loss of precision.

The second-order witness correctly combines `allDecline` being Nash with failure
of `NoMemberGain 1` in the outcome model. A singleton cannot fund the project
while all other participants decline in the actual report game. The outcome
model nevertheless offers that funded distribution. This is a **false negative
of the sufficient condition**, not a falsely accepted resistance claim.

My earlier bound-4 witness established only that resistance does not hold at
every **baseline**. It did not disprove the substantive observation that the
`allJoin` theorem ignores coalition feasibility, and it was too aggressive to
present it as disposing of Gab's entire row. “Every profile” could also be read
as every deviation profile against that fixed baseline. **Change the row to a
split decision**, rather than adjudicating the ambiguity by picking the easier
reading to refute.

**Keep:** label this an outcome-bound over-approximation; add a capability-sensitive
example if the library needs to demonstrate that kind of analysis. The existing
[Assurance docstring](../Dovetail/Examples/Assurance.lean) already says that
infeasible distributions are included. **Drop:** “evidence of nothing,” or a
need to weaken the current true theorem. The new
`no_member_gain_of_coverage` witness proves the sufficient-proof direction for
arbitrary coalition models, with an explicit payoff-coverage obligation.

### T2. Escrow: accept Claude's distinction between the two actual requirements

Gab explicitly wrote “only `payment_bounded`/`solvent` would fail.” **Keep
Claude's correction:** my description of this as a whole-bundle-pass claim was
too strong. The nearby phrase “the certificate ... still issues” was ambiguous;
I should have separated a named requirement from the certificate containing it.

The exact statements differ:

| Requirement | What it establishes |
| --- | --- |
| [CombinatorialAuction](../Dovetail/Examples/CombinatorialAuction.lean), `payments/escrow-conservation` | `sum(bound - p) + sum(p) = n * bound`: an identity for every payment vector. |
| [SharedInfrastructure](../Dovetail/Examples/SharedInfrastructure.lean), `funding/refunds-plus-cost-equals-escrow` | `sum(bound - p) + totalCost = n * bound`: equivalent to `sum(p) = totalCost`, hence substantive cost recovery relative to the specified cost function. |

Claude's two algebraic witnesses establish precisely that distinction.
**Drop** Gab's assertion that the second requirement is the same tautology.
**Keep** his observation that the first identity cannot establish nonnegative
refunds. **Keep separately** the fact that the existing bounded result type and
solvency requirements reject an overcharge; my earlier witness proves that fact
but does not answer the narrow criticism of the identity.

A useful certificate should expose the separate obligations: accounting identity,
cost recovery, payment bounds, and correct actual transfers. No single one
should be presented as all four.

### T3. Adaptive agreement: accept the attribution correction; strengthen the adapter proposal

The [Google tab](google-doc-audits-2026-10-12/02-audit.md) explicitly says:
“The property is correct when the faulty nodes are fixed in advance.” **Keep
Claude's objection:** my summary omitted that qualification and made a nuanced
claim sound like rejection of static agreement.

**Keep** an adaptive history/decision safety adapter. The pinned
[Agreement witness](evidence/angelo-audit-8d84bc9/02-agreement/Agreement.lean)
proves that, with its fixed decision projection, no static honest set containing
node 1 classifies both example traces as intended. This supports the proposed
honest-at-decision contract. It does not prove that an existing production
adaptive protocol generates either trace: the file supplies abstract traces,
not a `Machine.run` reachability construction.

**Change** “a predicate over `World` is the remedy” into a more precise design.
[AdaptiveThreat](../Dovetail/Protocol/AdaptiveThreat.lean) stores current state,
current corrupted identities, attacker memory, and an attacker-observation
transcript. That transcript is not automatically the full history of honest
private decisions. A `WorldSafety` adapter is useful, but honest-at-decision
agreement additionally needs recorded decision events, sufficient retained
state, or a history-of-worlds adapter. Its corruption timing must match the
runtime: corruption is admitted before the round's selected actions execute.

The acceptance test should connect the two branch patterns to the chosen
decision-event semantics. Keep the static primitive for static protocols; do
not infer that any time-dependent honest-set predicate automatically represents
the intended adaptive security policy.

### T4. Assurance dependency reports: accept the inconsistent verdict correction

**Keep** Claude's observation that I labeled the same closed-certificate boundary
“Drop” for the original A6 and “Change” for recheck B2. Use **Change** for both:
retain the mathematical limitation and reject the sweeping conclusion that all
dependency reports are meaningless.

**Change** Claude's recommendation to fix the “Proof-connected dependency
reports” docstring. The phrase is not refuted by the closed-certificate witness.
[Argument.proof](../Dovetail/Protocol/Assurance.lean) really connects its listed
premises to a subject-indexed conclusion. Meanwhile, `inhabited` plus `certify`
extracts a closed model certificate, and the certificate dependency list does
not establish indispensable logical dependence on a particular deployment.
[The assumption guide](../docs/ASSUMPTIONS.md) already describes dependencies as
sound upper bounds, not necessarily minimal ones.

**Keep:** clarify which fields describe closed model facts and which support
deployment-indexed arguments. **Drop:** replacing the entire mechanism or
claiming its current argument proofs are unconnected. All current examples
using empty certificate dependencies makes the distinction worth documenting;
it does not invalidate the subject-indexed argument layer.

### T5. Bitcoin: accept the missing exact chain-history specification, with a precise target

**Keep** Claude's correction to my overly broad priority summary. In
[Chain](../Dovetail/Consensus/Bitcoin/Chain.lean):

- `execution_conservation` is exact accounting across the transactions executed
  with one block context, including fees and burns.
- `seedCoinbase_accounting` provides the coinbase accounting step.
- `replay_monetary` and `replay_supply_cap` lift monetary invariants and the
  scheduled supply bound to an accepted chain.

Those are not an explicit telescoping equality recording issuance, burns, and
unclaimed reward over an entire chain, nor a general chain-history theorem
about repeated consumption of the same coin instance. **Change the original
finding accordingly.** It was wrong that only per-transaction accounting
existed; my correction should not have implied that every stronger chain-level
accounting request was already satisfied.

**Keep** a separately specified exact-accounting/no-repeated-consumption project
if that is an intended application requirement. Define the coin identity and
canonical-branch scope first: comparing competing forks or recreated identifiers
is different from consuming one output occurrence twice. Also expose any needed
identifier assumptions. **Drop** the inference that absence of this packaged
theorem demonstrates acceptance of double spends by the current executor.

### T6. Probability: keep a bounded integration finding, not an expressiveness failure

**Keep** Claude's evidence that the named `ProbabilityAtLeast` and
`FiniteProbability` adapters are not used in the reviewed example/request
sources, and that `LeaderElection.almost_sure_termination` has no bundle entry.
**Keep** his correction that Bitcoin already certifies finite mining failure
probabilities and an infinite IID catch-up event.

**Change** the gap's description to: provide a worked protocol request whose
almost-sure progress or failure-event promise is tied to that protocol's actual
arena/controller/scheduler law. Existing probability APIs and unrelated
standalone chains do not supply that example automatically. Conversely, lack
of calls to a named wrapper does not establish absence of equivalent statements;
the [Bitcoin bundle](../Dovetail/Examples/Bitcoin.lean) illustrates why a name
search alone is inadequate.

**Drop** the old assertion that such properties cannot be requirements. My
earlier “retain integration work” conclusion was substantially compatible with
Claude's replacement; this is principally a clearer statement of the retained
work, not a reversal of the mathematics.

### T7. Honest private memory: keep the missing adapter, qualify the claimed exclusion

**Keep** Claude's central distinction: the fixed model's
[`honest` field](../Dovetail/Protocol/Verification.lean) is an `arena.Profile`;
an arbitrary `ControllerProfile Memory` cannot simply be inserted into that
slot. Citing the existence of controllers elsewhere did not establish a
drop-in integration. Current examples largely obtain their recommended
behavior from current-state observations.

**Change** “cannot fill a certified honest slot” to “lacks a direct adapter at
the fixed interface.” [Core](../Dovetail/Core.lean) allows history-valued views,
and current state may itself retain private memory/history. A lifted arena can
represent controller state, provided a law/observation/deviation bridge is
proved. Arbitrary requirement propositions can also certify controller-run
statements directly; [AuctionComplete](../Dovetail/Examples/AuctionComplete.lean)
already includes a process-run equality, though its recommended process uses
`Unit` memory and therefore is not the missing general example.

**Keep:** an example with nontrivial retained honest randomness and a bridge
covering the same observer, scheduler, and deviator scope. **Drop:** “truthful
cannot depend on observations” and universal exclusion of history-dependent
honest behavior. Do not confuse no separate memory parameter with no retained
information anywhere in the model.

### T8. Budgeting restart: accept the equivocation over “replay”

**Keep** Claude's correction. Gab meant crash-log replay; I cited
`replay_rejected`, which means duplicate-payment rejection. These are different
properties. “No theorem about anything” was also my paraphrase, not Gab's claim.

[PB Protocol](../Dovetail/Institutions/ParticipatoryBudgeting/Protocol.lean)
does have real cash/credit updates and invariant proofs, but its restart request
preserves an assumed durable treasury by definition. **Keep** that abstraction
for its stated purpose. **Change** any recovery implementation claim to require
a concrete persistence/recovery realization, and label the restart fact as a
substrate assumption embodied in the model. Duplicate-payment correctness does
not discharge it.

### T9. Auction ledger: keep the stronger named requirement, distinguish proof checking from public contract

**Keep** Claude's principal semantic correction. Gab scoped his criticism to
specific derived-ledger statements. My citation of a separate server ledger
was useful context but did not repair those statements. Also, failure of the
existing proof script after a mutation is not evidence that its **conclusion**
became false.

The new [third-order witnesses](ThirdOrderAuditChecks.lean) make this concrete.
They swap bidder accounts 0 and 1 in materialized `Server.replay` output, retaining
the auction state and seller receipts. For every log the total remains 12.
On a log with bids 3 and 2, the winner keeps 3 while the other bidder is left
with 1. The total-conservation requirement still has a valid proof, while
`Server.Consistent` fails. This is an explicit output-materialization mutation,
not a claim that every wrong-recipient implementation or every bundle entry
would pass.

**Keep:** expose per-account consistency as an explicit, independently required
property when correct charging is part of the request. Prefer including winner,
payer, amount, and actual exposed ledger in the application contract; a sum alone
does not bind any of them.

**Change** any suggestion that the current consistency theorem is unverified
because it is not a separate requirement. The present proof chain is:

```text
Complete.certificate → extension_certificate → Server.ledger_conservation
                    → replay_consistent → apply_consistent
```

The [kernel replay implementation](../Dovetail/Protocol/KernelReplay.lean)
follows declaration dependencies. Thus these supporting proof bodies are part
of the current certificate's replay closure when that certificate is checked.
Adding an explicit requirement protects the intended statement against future
reproofs of the weaker total; it does not first make the existing lemma logically
checked. This review did not rerun the full complete-auction certificate replay.

## 2. Smaller evidence corrections and new claims in Claude's report

| Item | Decision | Precise conclusion |
| --- | --- | --- |
| Unbounded VCG theorem in the certificate | **Keep as additional evidence; change its use as a rebuttal.** | `theory/unbounded-bundle-DSIC` is present, but it does not make the bounded operational mechanism accept unbounded reports or model private budgets. A symbolic theorem and an operational domain restriction can both be real. |
| Generic IR used only with zero; construction counts differ | **Keep the qualitative correction.** | `Assurance.honest_ir` refutes “never used,” while supporting the zero-benchmark coverage concern. Construction counts depend on the tree and on counting constructors versus derived setups; no decision here relies on 10, 12, or 13. |
| `Emulation.nonnegative` field name | **Keep.** | My first report incorrectly called it `error_nonnegative`. The field is `nonnegative`; the underlying correction that negative errors are excluded stands. |
| RBC bound is slot capacity, not execution traffic | **Change.** | It is a pointwise bound on logical multicast slots, hence applies to every execution state. One-time slot filling is tied to `step_extends` and guarded transitions. It is not physical traffic, retry, byte, or hostile-flooding complexity. The docs already say so. Lack of a reachability premise is not itself a defect; a bound over all states is stronger on that metric. |
| AMM ratio-1.2 example | **Change, retaining the boundary.** | At collateral price 1 and collateral/debt ratio 1.2, full-proceeds break-even is an average sale price of `5/6`. A 50-unit sale into 100/100 constant-product reserves averages `2/3`, so liquidating collateral proportionally for a par payout can fail. “50% liquidation” still needs a definition of which position/claims are liquidated and whether insolvency means that payout or full remaining-position valuation. Claude supplies a plausible interpretation, not a uniquely specified one. Both audits correctly reject using it as a counterexample satisfying retention 0.9. |
| Assurance SPE is “hand-stated” | **Keep Claude's correction.** | The production `extensive` game uses actual transitions; `continuation_payoff` supplies the bridge. The result is for the specified pure public-state game and should retain that scope. |
| Implementation accepts both payoff vectors `(10,1)` and `(5,5)` | **Drop as a formal defect; keep as an application-choice question.** | If `good` means funded, both can properly qualify. A distributional objective or welfare floor can instead be included in `good`. Implementation of an accepted outcome does not inherently select a preferred equilibrium payoff split. |
| Remove `ContinuationNash` / `KTIncentiveBound` from guarantees | **Change to labeling and bridges.** | Bare schemas are not application guarantees; proved instantiations may be. Assurance now has an operational bridge for its continuation claim. Do not remove valid derived guarantees simply because they use a general schema. |
| Universal theorem inside a fixed-model bundle | **Keep as reporting issue; drop as a new logical defect.** | Such an entry can intentionally certify reusable theory. Mark it “universal theory” and distinguish it from behavior of the chosen candidate. Quantification over other models is visible in the proposition. |
| Auction durability is also by construction | **Keep, qualified.** | Atomic durable log append is assumed. The server additionally distinguishes volatile pending work, committed records, and replay. `crash_preserves := rfl` alone does not measure the substance of the whole recovery/refinement development. |
| Economic bundles placed in the manifests directory | **Keep, low priority.** | The Lean bundles/certificates are in `Dovetail/Examples/EconomicRisks.lean`; JSON files under `protocols/economic-risks/` select them. Correct the documentation wording. |
| Missing live/deployment evidence | **Keep as a reproducibility gap.** | Pin the report, source revision, state/block, valuation date and query artifacts that support each external claim. Their absence from this repository is not proof that the observations are false. No live deployment was re-audited here. |
| Unused `Finality` / scarce `Atomicity` use | **Keep catalog coverage information; drop automatic deletion.** | A named helper may have no direct production callers while specialized formulas are proved elsewhere. Mark direct uses, equivalent formulations, and audit-only witnesses distinctly. |

For RBC in particular, the [metric definition](../Dovetail/Consensus/ReliableBroadcast/Guarantees.lean)
and [communication documentation](../docs/RELIABLE_BROADCAST.md) explicitly call
these *logical* transmissions. If an application wants actual network work,
require a cost relation from physical sends/retries to those slots. That is a
specific remaining obligation, rather than a reason to discard the symbolic
bound already present.

## 3. Process findings P1–P7

| Finding | Decision |
| --- | --- |
| P1: branch evidence was available | **Keep.** Authenticated `gh` works. My failed public-web reads were not the end of the available read-only routes. Sources are now pinned locally, rather than left only in temporary directories or on a moving branch. |
| P2: self-review | **Keep the disclosure; change the inference from verdict counts.** My “independent recheck” was a separate pass, not an independent reviewer. Different Drop rates alone do not establish bias: later reports incorporate earlier corrections, and compound rows mix retained and rejected claims. This third-order review is also self-review where it revises my prior work. |
| P3: stronger paraphrases | **Keep.** The adaptive qualifier, narrow escrow identity, and crash-log meaning of replay should have been preserved. Quote the adjudicated clause and state the interpretation before drawing the verdict. |
| P4: proof failure versus false statement | **Keep, with T9's dependency distinction.** Mutation evidence must exhibit a changed model and show which exact fixed requirement remains true or becomes false. A failed proof script, stale compiled declaration, and false proposition are different outcomes. |
| P5: unadjudicated claims | **Keep.** The omitted SPE, payoff-split, and schema-label claims are addressed above. Their remedy differs: correct the false SPE attribution, clarify the chosen welfare objective, and label schemas accurately. |
| P6: reproducibility/current Google snapshot | **Keep local reproducibility; narrow the live-document claim.** The second-order witness and pinned branch witnesses can be checked. A comparison admitting equation-rendering differences and a truncated sentence does not establish exact full-document equality; comments were excluded. This pass uses the archived tabs and does not assert they match today's entire live document. |
| P7: paragraph count | **Keep the request to explain it; do not present the proposed explanation as verified.** Metadata records 824 structured paragraphs and 659 independently read matching paragraphs. The HTML has 160 empty source blocks, leaving 664 nonempty source blocks after removing eight export-wrapper blocks. Skipping blanks alone therefore leaves a five-block discrepancy; the original two response formats or comparison script are needed to explain it. This is not evidence of missing substantive audit text. |

The HTML count above was obtained with Python's standard `HTMLParser`, counting
`p` and heading blocks, separately from the eight title/provenance wrapper blocks.
It is an artifact-structure count, not a new comparison to Google Docs. The
import README's actual claim—that each of the 659 returned paragraphs matched—is
compatible with different totals. Its provenance should distinguish that
one-direction check from complete coverage of every nonempty structured block.

## 4. What remains upheld

**Keep** Claude's section 3 corrections concerning the invalid counterfactual
repair example, the empty-coalition activation channel, the price-band naming,
the overstatement about distributed atomicity, the actual use of `shares`,
deterministic clock transport, and the explicitly demonstrated side-payment
attacks. Keep the correction to “strict preferences”: `allDecline` is Nash through
indifference. Keep the two-admission-opportunity qualification for the older
sealed-auction example.

Keep the symbolic-size bounds, the general ExPostIC-versus-DSIC distinction,
the stale Bitcoin chain-growth wording, and the historical distinction between
axiom collection/import trust settings and explicit imported-proof replay.
The economic-risk statements remain conditional model results unless separate
source/deployment evidence establishes more. None of these decisions requires
reclassifying the relevant theorem as false merely because its abstraction is
small or its proof is short.

Claude's four additional temporal checks are useful. Staged effects satisfy the
proposed safety/completion contract without atomic visibility; stable decisions
plus exclusion reject abort-then-commit; cross-time exclusion alone permits a
vanishing commit; and unconstrained abort reasons permit arbitrary aborts.
**Keep all four**, with their exact scope. They test the proposed repairs as
well as the existing definitions.

## 5. Recommended work after this round

1. **Keep an explicit account-correctness requirement.** State that the exposed
   materialized ledger charges the intended bidder the intended amount. Use the
   existing `replay_consistent` proof, and reject the account-swap witness.
2. **Keep adaptive decision-history safety.** Pin honest-at-decision semantics,
   event recording, and corruption timing; supply a world/history adapter and
   execution-linked positive and negative examples.
3. **Keep distinct certificate labels for accounting identity, cost recovery,
   solvency, transfer correctness, and assumed durable storage.** This removes
   most of the conservation disagreement without pretending these are one claim.
4. **Keep capability-sensitive and honest-memory examples as coverage work.**
   Preserve sound over-approximation proofs, while adding an example showing
   what restricted coalition capability and retained honest randomness change.
5. **Change broad absence claims into specific optional integrations.** These
   include exact chain-history accounting/no-repeated-consumption and a protocol
   request using its own infinite execution law. Define the target before adding
   proof obligations; do not count a missing wrapper as a missing semantics.
6. **Keep the documentation/provenance corrections.** Fix ExPostIC labeling,
   qualify Bitcoin's chain-growth sentence, separate closed certificates from
   deployment arguments, locate economic bundles accurately, and attach the
   missing external evidence and import-comparison method.

Do **not** weaken a proven no-gain bound merely because it over-approximates
attacks; infer semantics from whether a proof uses `rfl`; infer an unchecked
lemma from absence of a named requirement; or infer physical traffic from a
logical-slot metric. These were the main places the second-order critique
needed further qualification.

## 6. Validation

The new [ThirdOrderAuditChecks.lean](ThirdOrderAuditChecks.lean) checks:

- transfer of `NoMemberGain` from an over-approximation under payoff coverage;
- preservation of the materialized ledger total under a concrete account swap;
- the changed payer on a concrete replay log; and
- rejection of that mutation by the existing stronger consistency predicate.

The dependency build and focused witness check passed under the default 2 GiB
limiter, one invocation at a time:

```sh
python3 scripts/resource_limited_run.py -- lake build Dovetail.Examples.AuctionServer Dovetail.Examples.Assurance Dovetail.Protocol.Verification
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/ThirdOrderAuditChecks.lean
```

The final witness check reported **14 declarations** in its recursive axiom
audit, permitting only `propext`, `Classical.choice`, and `Quot.sound`. This
includes local definitions and generated entries, not 14 independent theorems.
The dependency build had only existing linter warnings.

Claude's witness file also passed, reporting **32 declarations** in its recursive
axiom audit. **All 12 pinned branch files passed**, with 44 printed axiom reports:
43 list only the permitted axioms above, and one reports no axioms.

The witness checks are recorded in
[validation.json](evidence/third-order-validation-2026-10-12/validation.json)
with input hashes, commands, exit codes, and raw logs. These checks compile audit
artifacts and inspect their reported axiom dependencies; they do not independently
replay all imported production proof bodies.

No full library validation, complete-auction certificate replay, live Google
comparison, or economic deployment verification was performed. The earlier
reports and production source are preserved. Recommended implementation work
above remains proposed.
