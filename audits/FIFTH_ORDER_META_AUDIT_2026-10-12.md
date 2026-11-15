# Fifth-order audit and implementation record — 2026-10-12

**Keep the fourth-order register as a useful work list, but drop its claim that
only labels and priorities remain.** Its implementation follow-up introduced a
source-fingerprint guard that misses valid Lean import syntax. This round fixes
that guard, adds an explicit per-account auction requirement, and corrects the
two guides' treatment of ex-post IC. The accompanying local website makes the
selected changes and remaining scope visible through interactive examples.

This is the final meta-audit requested by the owner. It closes the review sequence
with concrete changes and acceptance evidence, not a claim that Dovetail is fully
verified or that every proposed adapter is necessary.

## Scope and independence

Reviewed the [fourth-order report](FOURTH_ORDER_META_AUDIT_2026-10-12.md), including
its later implementation-status section, the relevant earlier arguments,
[coverage witness](FourthOrderAuditChecks.lean),
[new participation witness](evidence/angelo-audit-bd8afd4/13-participation/Participation.lean),
and current code. The baseline is `f1d131d` plus the existing uncommitted changes,
including Bitcoin accounting, economic-risk models, and fingerprint exclusion.
Those earlier changes are not attributed to this round.

This author also wrote the first and third meta-audits. Corrections to those
reports are self-review. The sequence contains two AI authors, not five
independent reviewers. Neither the number of rounds nor agreement between them
establishes the adequacy of an application specification. Original reports are
preserved; the index points to the latest decisions.

## 1. Final judgments on the fourth-order critique

| Fourth-order claim | Decision | Reason and consequence |
| --- | --- | --- |
| E1: pin the newer participation witness | **Keep.** | The newer `bd8afd4` pin adds relevant scope evidence. Its two changed files and references to twelve unchanged files are an adequate incremental snapshot. Retain both revisions. |
| E1: “the branch head had been `bd8afd4` since 16:29” | **Change.** | A pinned earlier commit remains reproducible evidence, and was the commit the second-order report named. The new witness expands coverage rather than invalidating the old checks. The available provenance gives a **commit time** of 16:29, not a push event or a measurement of branch head at my earlier retrieval. Drop the unsupported certainty about that earlier head; record which revision was selected and why. |
| E2: “proved but not certified” did not mean “unchecked” | **Keep.** | My third-order introduction over-attributed the disagreement. Claude explicitly described the consistency lemma as proved. Both reports recommend exposing its statement so future reproofs of the total cannot silently weaken the requested guarantee. This round implements that action. |
| E2: the RBC discussion largely agreed on logical slots versus physical traffic | **Keep, with a wording qualification.** | The second-order sentence “It bounds slot capacity, not traffic in an execution” can overstate the separation: the bound applies to every execution state on that metric. But it did not claim the theorem was false. My introduction should have presented a metric clarification, not a new substantive rebuttal. |
| E3: the third-order soundness theorem lacked an Assurance instantiation | **Keep the missing-instance finding; change “unproved soundness.”** | `no_member_gain_of_coverage` was a proved conditional theorem with an explicit hypothesis. It did not prove Assurance coverage. The fourth-order pure-deviation construction supplies that additional instance; it does not repair a false conditional theorem. Randomized arena attacks still need their own execution/payoff bridge. |
| The honest slot is “memoryless” | **Change.** | It lacks a separate controller-memory parameter. An `arena.Profile` still acts on a view produced from a history, and a state/view can retain information. Keep the direct adapter and retained-randomness example as coverage work; drop a universal exclusion of honest history dependence. |
| Participation: opportunity cost needs an abstention action | **Keep as an operational specification recommendation; change any expressiveness claim.** | `no_constant_outside` rules out **one fixed** player-to-payoff function representing the example at every profile. At an individual profile `σ`, `G.IndividuallyRational (alternative σ) σ` expresses the comparison directly. Pinning that benchmark's meaning, or realizing it as an action, is the substantive obligation. |
| Every factual question is settled; another round cannot change an action | **Drop.** | The fingerprint counterexample below is new evidence against a newly implemented guard. Audit closure should mean a documented scope and stopping point, not immunity of subsequent code changes from review. |
| Original reviewers should confirm the paraphrases | **Keep as optional corroboration.** | It would improve the attribution record, but is neither a prerequisite to these authorized fixes nor evidence that approval occurred. No messages to reviewers were sent. |

The accepted third-order corrections in fourth-order section 1 stand, including
the logical strength of an over-approximation, decision-event timing, the real
subject-indexed argument proofs, and the limits of the Google snapshot comparison.
The five unexplained nonempty blocks remain unexplained; do not invent a cause.

## 2. New substantive finding: the audit-import guard was not closed

**Priority: fix the provenance guard before relying on its stated exclusion
boundary.** This affects source-change detection, not the truth of the kernel's
proof checks.

The fourth-order follow-up deliberately excluded the top-level `audits/`
directory from `lean_sources()`, then rejected imports into it with a line regex:

```python
IMPORT = re.compile(r'^\s*import\s+(.*)$')
```

The loop split the file into lines and accepted only ASCII dotted names. It
found `import audits.Helper`, but missed these forms:

```lean
import
  audits.Helper
```

```lean
import «audits».Helper
```

```lean
/- header -/ import audits.Helper
```

A direct reproduction returned no excluded imports for all three. Lean 4.19
accepted equivalent header forms importing `Init`, with a checked `True` example,
under the resource limiter. Its checked-in parser source specifies a module
header containing `import`, optional `runtime`, and an identifier; an import is
not confined to one source line.

**Consequence:** a fingerprinted source can depend on an excluded file without
the old guard raising an error. Editing that file then need not change the
source digest. This does **not** demonstrate that a false Lean proposition is
accepted, or that the kernel-replay check is bypassed. The claim being falsified
is the advertised source-fingerprint boundary.

**Implemented repair:** [the guard](../scripts/dovetail.py) now reads the import
header across whitespace/newlines, line comments, nested block comments, quoted
identifier components, and `runtime`. It stops at the first body command so
import examples in strings and syntax quotations are not mistaken for actual
imports. Malformed unterminated header comments/quoted names raise an error.
The existing manifest rejection and directory-alias fingerprint behavior remain.

[Regression tests](../tests/test_source_fingerprint.py) cover these alternate
forms, comments and body examples, literal dots inside a quoted root, malformed
headers, and the existing source/directory cases. This is a guard for the pinned
Lean 4.19 header grammar, not a complete Lean parser or an OS/compiler sandbox.
Future header syntax changes must update this guard and its tests.

## 3. Changes selected and actually made

### R1: an explicit account-correctness requirement

Added `server/materialized-ledger-consistency` to
[Auction.Complete.extensions](../Dovetail/Examples/AuctionComplete.lean):

```lean
∀ log : List Server.Request, Server.Consistent (Server.replay log)
```

The existing `Server.replay_consistent` discharges it. `Consistent` states that
the materialized bidder balances equal the auction's derived wallet function
and that seller receipts equal its derived seller amount. It is stronger than
the total alone. The account-swap witness preserves the sum of 12 but violates
this predicate on the concrete bid-3/bid-2 log.

The complete certificate now has **34 named requirements**. Its model-only CLI
check passed, including kernel replay of **712 declarations**. This remains a
self-declared model bundle, not a requester-sealed specification or deployment
verification. Atomic durable append, authentication and realization obligations
remain as recorded in its assurance layer.

This action makes the consistency statement explicit in the bundle. The lemma
was already proved and checked as a dependency; this is not its first proof.
No physical storage or payment implementation is newly verified.
The five handwritten auction overview pages now state 34 requirements and the
auction guide explains the new per-account obligation. The generated protocol
catalog retains its historical validation snapshot until full regeneration.

### R8/R14: correct the two incentive guides

Updated [DOVETAIL_AUDIT](../docs/DOVETAIL_AUDIT.md) and
[RANKED_PROPERTIES_PROOFS_PRIMITIVES](../docs/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md)
so the DSIC discussion lists `Dominant` and `DominantProfile`, and separately
explains that `ExPostIC` fixes other players at their recommended strategies.
The [pinned separation witness](evidence/angelo-audit-8d84bc9/10-dominant-strategy/ExPostIC.lean)
already demonstrates why the distinction matters.

This is a documentation change. Renaming every public predicate, or rewriting
historical reports to erase their old wording, was not needed.

### R16: repair import scanning

Implemented the provenance repair in section 2 and documented the supported
header forms in [VERIFICATION](../docs/VERIFICATION.md). Audit witnesses remain
outside production imports, proof counts and the normal source digest.

### R2/R3/R9/R12/R17/R18: an interactive evidence view

Built the local [proof explorer](../website/README.md) with four experiments:

- **Wrong payer:** toggle an account swap and vary the second price. The total
  stays 12; per-account consistency fails for a nonzero payment. At price zero,
  the two accounts are equal and swapping them has no effect.
- **Coalition over-approximation:** vary the baseline and coalition size. With
  everyone declining, fewer than four pure deviators cannot fund the project,
  while the abstract outcome model still offers funding. At `allJoin`, both
  checks pass. The model's utility is 6 when funded, 0 on abort.
- **Outside option:** compare the pinned witness's payoff 0 with benchmark 0 or
  its available abstention payoff 1. The comparison changes without changing
  the mechanism.
- **Block accounting:** move illustrative units between UTXO balance, burns and
  unclaimed reward under the accepted-block equation. Fees redistribute value;
  they are not additional issuance. This is not a Bitcoin block validator.

The site also provides a searchable, filterable R1–R18 register, scope notes,
source inspection, and explicit status labels: **Implemented now**, **Previously
implemented**, **Partly implemented**, **Shown here**, or **Proposed**. Browser
calculations are labeled illustrations; they do not execute Lean or establish
new universal theorems. Neither green indicators nor “Keep” mean an unmodeled
real deployment is safe.

## 4. Final disposition of R1–R18

| ID | Final decision | Current disposition |
| --- | --- | --- |
| R1 | **Keep** per-account correctness; qualify claims about what was previously checked. | Named consistency requirement implemented and checked this round. Derived-ledger label changes beyond the website remain proposed. |
| R2 | **Keep** separate labels for identity, cost recovery, bounds, solvency and transfers. | Explained in the site; no blanket renaming of Lean requirements. |
| R3 | **Keep** the outcome bound and pure coverage bridge. | Illustrated here. Capability-sensitive production examples and randomized arena coverage remain open. |
| R4 | **Change** to a decision-event/history contract with explicit corruption timing. | Proposed; requires reachable positive and negative examples tied to execution. |
| R5 | **Keep** requester choices for observer, inputs, coalition and horizon. | No universal nonempty/time-positive guards added. |
| R6 | **Change** mandatory payoff agreement to the relation the transfer actually needs. | An upper bound suffices for no-gain soundness; use equality for a faithful payoff simulation. The third-order theorem states this distinction. |
| R7 | **Keep** the combined transaction specification, with visibility chosen explicitly. | Proposed. Stable exclusive decisions do not alone imply atomic visibility, completion or valid aborts. |
| R8 | **Change** broad renaming into scoped corrections and compatibility-aware naming work. | ExPostIC guide correction implemented; other public-name changes remain proposed. |
| R9 | **Change** universal fixed-benchmark criticism into an explicit alternative contract. | Illustrated. An action-based adapter is useful when participation is operational; a profile-indexed mathematical benchmark is also expressible. |
| R10 | **Change** “memoryless slot” to missing direct controller integration. | Adapter and retained-randomness example proposed; history-valued views remain valid. |
| R11 | **Keep** the optional protocol-law integration example. | Proposed; do not claim probability requirements are inexpressible. |
| R12 | **Keep** exact chain accounting already added by the prior follow-up. | Source reviewed; the interactive equation illustrates it. Coin identity/no-repeated-consumption is still separate. No new full Bitcoin validation claimed. |
| R13 | **Keep** documentation distinguishing closed certificates from deployment-indexed arguments. | Further documentation proposed; existing argument proofs remain valid. |
| R14 | **Change** the undifferentiated documentation list into individual statuses. | Incentive guides fixed here; prior Bitcoin/economic wording retained. Google import completeness is not newly established. |
| R15 | **Keep** both evidence pins; **change** unsupported branch-timing certainty. | Earlier `bd8afd4` snapshot retained and locally hash-checked. Live/deployment evidence is still absent. |
| R16 | **Keep** audit exclusion; **change** the incomplete guard. | Repaired and regression-tested this round. |
| R17 | **Keep** evidence-kind labels without a closed requirement taxonomy. | Implemented in the website's descriptions and status register. |
| R18 | **Keep** explicit assumed-durability boundaries. | Displayed in the site; actual storage realization remains outside this work. |

**Drop:** deleting unused predicates automatically, weakening sound bounds,
requiring subgame perfection for every application, treating `rfl` or a failed
proof script as a semantic verdict, and counting repeated AI review as independent
validation. Keep general primitives when their inputs and intended scope are
explicit; add narrower adapters only for a concrete requested guarantee.

## 5. Validation and practical limits

The selected auction check ran under the default 2 GiB limiter:

```sh
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only --json
```

The [machine-readable result](evidence/fifth-order-validation-2026-10-12/auction-check.json)
records `status: verified`, `proof_body_status: kernel-replayed`, the new named
requirement, 34 requirements, 712 checked declarations, and only `propext`,
`Quot.sound`, and `Classical.choice`. Source/manifest hashes are included. It also
records `specification_status: self-declared` and that external obligations
remain. The model-only command does not establish deployment premises.

The focused witness checks and hashes are recorded in
[witness-checks.json](evidence/fifth-order-validation-2026-10-12/witness-checks.json).
Their imported proof bodies were not separately replayed by those witness
commands. The auction check above did perform its own certificate dependency
replay. Proof work was sequential and resource-limited.

The production `lake build Dovetail` and repository `Audit.lean` check also
passed under the limiter, with existing linter warnings and **13,307 safe
Dovetail declarations** passing the axiom audit. See
[production-checks.json](evidence/fifth-order-validation-2026-10-12/production-checks.json)
and its raw logs. The axiom audit is distinct from replaying all production
proof bodies; the focused auction certificate did receive proof-body replay.

The twelve fingerprint tests and four browser-model tests passed. The models'
checks include exhaustive pure coalition choices, every allowed accounting
slider pair, and the zero-payment account-swap edge case. The
[browser check](evidence/fifth-order-validation-2026-10-12/browser-check.json)
passed at 1440×1100 and 390×844: all experiment controls, reset, search/filtering,
source inspection, Escape/arrow-key navigation, 30 unique source buttons, route
restrictions and mobile layout. No page errors were reported. Desktop and mobile
screenshots are retained in the validation directory. Local pinned-evidence hashes
and source hashes were checked without consulting a moving branch.

The server remains running as the user service `dovetail-proof-explorer` on
loopback port 8765. Tailscale forwards its private port 8765 to that listener,
making it reachable from the desktop at `http://vps.taile8ac7a.ts.net:8765`.
The forwarded address returned HTTP 200 from this host; a browser on the desktop
itself was not remotely controlled. No public-internet hosting was configured.

No full `scripts/validate.py` run, all-module proof-body replay, live Google
comparison, or economic deployment verification is claimed. The older
`protocol-output.json` remains stale; this round's current auction result is a
separate evidence artifact. Source links show the working tree, not an immutable
release. The final audit is a bounded review with actionable remaining work.
