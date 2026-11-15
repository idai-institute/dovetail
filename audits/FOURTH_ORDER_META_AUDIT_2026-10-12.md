# Fourth-order meta-audit and final decision register — 2026-10-12

This is the last round. It audits the [third-order meta-audit](THIRD_ORDER_META_AUDIT_2026-10-12.md),
whose main subject was my [second-order audit](SECOND_ORDER_META_AUDIT_2026-10-12.md).
It then replaces the per-round verdict tables with one
[decision register](#4-final-decision-register).

**The third-order audit is substantially correct, and I accept its corrections to
my report.** It has three flaws:

- It pinned the reviewer's branch one commit behind the head that existed at
  retrieval time. It therefore missed a new participation witness.
- Two of the three "changes to Claude's reasoning" in its introduction rebut
  claims the second-order audit did not make. This repeats the paraphrase
  pattern that the third-order audit itself accepted as a defect.
- Its Assurance soundness argument depended on a coverage obligation that the
  repository never states. A new witness discharges that obligation for pure
  coalition deviations, so its conclusion now stands as a theorem.

After four rounds, no remaining disagreement concerns what the code proves.
What remains is labels and priorities. Another round of verdicts would not
change any action.

**Self-review disclosure.** The four meta-level reports have two AI authors.
The third-order audit reviews its author's own first meta-audit, and this one
reviews my second-order audit. Where the third-order audit corrects me, I
accepted every correction that the source supports. None of the meta-level
reports is independent human review.

## Scope and evidence

The inputs were every file in `audits/`, including `evidence/` and the
third-order witnesses, checked against the same working tree (`f1d131d` plus
uncommitted economic-risk work).

| Check | Result |
| --- | --- |
| [Third-order witnesses](ThirdOrderAuditChecks.lean) | Rerun under the limiter: 14 declarations, standard axioms only. |
| Hash of the second-order witnesses in the [validation record](evidence/third-order-validation-2026-10-12/validation.json) | Matches the file on disk (`239c363a…`). |
| [Pinned branch evidence](evidence/angelo-audit-8d84bc9/provenance.json) | All 13 files match their recorded SHA-256 and git-blob IDs and GitHub's tree at `8d84bc9`, and are byte-identical to my earlier independent download. |
| Branch head at this audit | `bd8afd4`, pushed 16:29 UTC, one commit ahead. It adds `audit/13-participation/Participation.lean`, which compiles against the current tree; all 6 axiom reports are standard. |
| New [fourth-order witness](FourthOrderAuditChecks.lean) | 5 declarations, standard axioms only (section 1, E3). |

## 1. The third-order audit

### Corrections to the second-order audit that I accept

| Third-order item | Accepted correction |
| --- | --- |
| T1, "valid, not strong" | No gain against a superset of deviations is a **logically stronger** theorem. My point was narrower: the proof exercises no coalition reasoning, because `allJoin` attains the global maximum. I should have said that. |
| T3, adaptive agreement | `no_static_honest` is proved only for honest sets containing node 1. My "no static honest set separates the runs" holds mathematically by a short case split, but that general case is not what was compiled. Also, a `World` predicate alone is insufficient: the remedy needs recorded decision events and the runtime's corruption timing. |
| T4, the "Proof-connected dependency reports" docstring | `Argument.proof` does connect premises to a subject-indexed conclusion. Clarify which fields are closed model facts; do not reword the docstring as false. |
| P6, live document | Matching words modulo rendering and a truncated sentence is not equality of the whole document. |
| P7, paragraph count | Recounted: 832 blocks minus 8 wrapper blocks gives exactly the 824 structured paragraphs, and 664 of those are nonempty. Blank paragraphs leave 5 of the 659 unexplained, so my explanation was incomplete. |
| Smaller items | Accepted as written: the RBC bound is not weakened by lacking a reachability premise; the equal treatment of the (10, 1) and (5, 5) equilibria is not a formal defect; universal theory inside a bundle is a reporting issue; AuctionServer durability is qualified; the economic manifests select bundles defined elsewhere. |

There is also one citation error I found in my own report. The certified
use-case conservation entries are the requirements, for example
`BandwidthMarket.lean`:70, not the theorem I cited at :43. All seven are
certified, so the claim stands.

### Errors in the third-order audit

**E1. The branch pin is stale.** The third-order audit pinned `8d84bc9` at about
16:35 UTC, but the branch head had been `bd8afd4` since 16:29. The missing
commit adds a participation witness bearing on rows the third-order audit
decided: Gab row 9, original A9 and recheck B4. Record both "commit cited" and
"head at retrieval", and pin `bd8afd4` as well. What the witness changes:

- `ir_of_own_payoff`: the generic IR predicate accepts any outside option. This
  is the same pin-it-in-the-request issue as `FullImplementation`'s free
  equilibrium argument.
- `sealed_ir` / `sealed_abstaining_better` duplicates recheck B4.
- `no_constant_outside` is new. A constant outside option cannot encode an
  opportunity cost that depends on others' choices. This is a scope boundary,
  not a defect: standard IR uses a fixed reservation utility. Model a
  play-dependent alternative as a non-participation **action** and compare by
  equilibrium, as the `nash_ir` bridge already requires.

No verdict changes; register item R9 gains this scope note.

**E2. Two of its three "changes to Claude's reasoning" rebut claims the
second-order audit did not make.**

- *"A theorem absent from the requirement list can still be checked through
  proof dependencies."* The second-order audit called `replay_consistent`
  "proved but not certified". It recommended certifying it so that the
  certified *statement*, not only the current proof, rejects wrong-recipient
  changes. That is the third-order audit's own rationale in T9. That kernel replay covers the
  dependency closure is correct (`KernelReplay.lean`:32–35), and nobody
  disputed it.
- *"A bound valid for every state does not cease to apply to execution states."*
  The second-order audit said the bound counts slots, not traffic. The
  third-order audit reaches the same conclusion.

In both cases the substance agrees and the attribution does not. Reports
should quote the sentence they correct.

**E3. Its soundness claim rested on unproved coverage.** T1 says no gain against
the outcome over-approximation soundly implies no gain against "represented
feasible attacks". Assurance represents no feasible attack class, and no
coverage theorem exists. The only execution bridge is the pure-profile
`payoff_matches_execution` (`Assurance.lean`:194).

[`FourthOrderAuditChecks.lean`](FourthOrderAuditChecks.lean) closes this for
pure coalition deviations:

- `productCoalitions` lets a coalition change exactly its members' choices,
  with payoffs from the actual game.
- `product_covered` maps each such deviation to the point law on its executed
  terminal state.
- `product_no_member_gain` derives resistance from `randomized_no_member_gain`.

Randomized arena attacks are still unstated. Assurance has no execution-derived
coalition payoff to cover; for terminal-utility payoffs, coverage would be
immediate once one exists.

## 2. A coupling that no audit noticed: audit Lean files enter the certificate source digest

`scripts/dovetail.py` `lean_sources()` walks the whole repository, excluding only
`.git` and `.lake`. `input_digest()` hashes every `.lean` file it finds, which
now includes **17 audit files**: five witness files and 12 vendored branch
files. The digest is used in three places:

- `protocol-output.json` records it as `source_sha256` for each of the 25
  protocol reports.
- `scripts/documentation.py` rejects any report whose digest differs.
- `dovetail.py` and `validate.py` abort a check if the digest changes while it
  runs.

The recorded digest dates from September 29 and is already stale for unrelated
reasons, so nothing new breaks today. But after the next full validation,
adding or editing any audit `.lean` file will mark all 25 reports stale.
Editing one during a check aborts the check.

The inclusion is deliberate: `experiments/` is also included, as "source
provenance". Every audit's statement that its witnesses are "excluded from
production imports and proof counts" is accurate, but incomplete. Register item
R16 records the choice for the owners.

## 3. What the four rounds now agree on

On every factual question raised, the reports and the source now agree:

- the exact statement of each disputed requirement;
- which conservation entries are identities and which encode cost recovery;
- that the Assurance coalition theorem is a sound but capability-insensitive
  bound;
- that the adaptive safety adapter cannot see corruption timing;
- the block-level versus chain-level scope of Bitcoin accounting;
- the existence, but not the protocol-level use, of probability laws;
- the memoryless certified honest slot;
- the stale documentation lines;
- the reproducibility of every witness file, including all 13 external ones.

The remaining Keep/Change differences are about framing; each maps to the same
action in the register below.

## 4. Final decision register

This register supersedes the action lists in all earlier rounds. "Agreed" means
every round that addressed the item now supports the action. "Owner" means a
genuine scope choice that more auditing cannot settle.

| ID | Item | Decision and acceptance test | Status |
| --- | --- | --- | --- |
| R1 | Derived-ledger conservation | SealedAuction, Assurance and the seven use-case entries become **accounting identities**, not transition invariants. Certify per-account AuctionServer consistency (`replay_consistent`). **Test:** the third-order account-swap witness is rejected. | Agreed |
| R2 | Escrow requirements | Label separately: identity (CombinatorialAuction), cost recovery (SharedInfrastructure), payment bounds, solvency, transfer correctness. | Agreed |
| R3 | Assurance coalitions | Label as an outcome-bound over-approximation; keep the theorem. Add a capability-sensitive example. The pure-deviation soundness bridge is now proved here. | Agreed |
| R4 | Adaptive agreement | Add an honest-at-decision adapter with recorded decision events and runtime corruption timing. **Test:** Angelo's two runs are classified correctly and are linked to `Machine.run`. | Agreed, high |
| R5 | Privacy coverage and horizons | Requesters own the choice of observer, coalition, protected inputs and required times. Use bounded and all-time names, and transcript adapters. No universal ban on the empty coalition or on time 0. | Agreed |
| R6 | Generic coalition deviation spaces | Require a representation theorem from intended attacks to `CoalitionModel` / `KTIncentiveBound`, with payoff agreement. Inhabitedness alone is not enough. | Agreed |
| R7 | Transaction contract | Bundle atomic effects, stable exclusive decisions, completion and validity. Staged visibility needs a refinement to atomic visibility. **Tests:** the second-order and branch atomicity witnesses. | Agreed |
| R8 | Naming and scope | `NoArbitrage` becomes a price band; `EventualConsistency` becomes eventually-always-agree; take `ExPostIC` out of the DSIC lists; separate termination from persistence; rename the `no_deficit` theorems. | Agreed |
| R9 | IR and outside options | Add an explicit outside-option adapter, with participation via an abstain action. Model play-dependent opportunity costs as actions (E1). | Agreed |
| R10 | Honest memory | Add an adapter, and an example with retained honest randomness through the fixed interface, covering observer, scheduler and deviators. | Agreed |
| R11 | Probability integration | One protocol request whose almost-sure or failure-event claim uses that protocol's own execution law. | Agreed, optional |
| R12 | Bitcoin chain-history accounting / no repeated consumption | Define coin identity and canonical-branch scope before adding obligations. | Owner |
| R13 | Assurance certificate fields | Document closed model certificates versus subject-indexed arguments. | Agreed |
| R14 | Documentation | Fix: `BITCOIN_AUDIT.md`:92; `ECONOMIC_RISK_AUDITS.md`:5–6 and :28, and its four missing protocols; `DOVETAIL_AUDIT.md`:349; `RANKED_PROPERTIES_PROOFS_PRIMITIVES.md`:157; the import README's comparison method. | Agreed |
| R15 | External evidence | Pin `bd8afd4`. Attach dated deployment and query artifacts for every live economic claim. | Agreed |
| R16 | Source digest includes `audits/` | Either freeze audit `.lean` files before validation, or exclude `audits/` from `lean_sources()`. | Owner |
| R17 | Catalog labels | Label entries as schema, adapter, instantiated certificate, scenario or universal theory, and distinguish direct uses from equivalent formulations. | Agreed |
| R18 | Assumed durability | Label PB restart and AuctionServer crash/recover facts as substrate assumptions. Recovery claims need a realization. | Agreed |

**Agreed not to do:**
- delete unused predicates;
- impose a closed requirement taxonomy;
- require subgame perfection everywhere;
- require a single denotation as a prerequisite;
- weaken sound over-approximation proofs;
- impose universal nonempty-coalition or `time > 0` guards;
- treat an `rfl` proof, a missing wrapper or a broken proof script as a semantic verdict.

## 5. Closing the regress

- **Reopen an item only with new evidence.** That means a compiled witness, a
  source change, or the original reviewer correcting an attribution. Another
  verdict label is not new evidence.
- **Do further work as implementation changes.** Reference register IDs and
  include each item's acceptance test.
- **Original reviewers should confirm their attributions.** Angelo, Ema and Gab
  have not seen how four rounds characterize their claims. The rows that quote
  them should be confirmed by them: Gab rows 2, 4, 5, 8, 9, 12 and 13, and
  Angelo's agreement row.

## 6. Validation

Each step ran separately under the default 2 GiB limiter:

```sh
python3 scripts/resource_limited_run.py -- lake build Dovetail.Examples.AuctionServer
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/ThirdOrderAuditChecks.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/FourthOrderAuditChecks.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 <scratch copy of bd8afd4 audit/13-participation/Participation.lean>
```

Results:
- The third-order and fourth-order witness checks reported 14 and 5
  declarations, with standard axioms only.
- The participation witness printed 6 axiom reports, all within `propext`,
  `Classical.choice` and `Quot.sound`.
- Evidence hashes were verified locally and against GitHub's tree API.
- The source-digest finding was reproduced by recomputing `input_digest()`,
  with and without `audits/`, against `protocol-output.json`. Neither matches
  the stale September 29 record.

Not done: a full library build, `Audit.lean`, whole-certificate kernel replay,
and any live document or deployment checks. No production source, script,
earlier audit text or vendored evidence was changed. The participation witness
is not vendored here; R15 asks for it to be pinned.

## 7. Implementation status (added after the owner decisions)

The owners chose option (1) for R12, exclusion for R16, and pin-and-reword for R15.

| ID | Implemented | Evidence |
| --- | --- | --- |
| R12 | Exact chain-level supply accounting, without changing `ChainState`: `blockAccount`, `connect_accounting`, `replayAccounts`, `replayAccountsFrom_state` and `replay_exact_supply` in [Chain](../Dovetail/Consensus/Bitcoin/Chain.lean). UTXO balance + per-block burns + unclaimed reward + genesis subsidy = subsidy prefix. Coin identity and repeated consumption remain out of scope. | The full `lake build Dovetail` passes. The `Audit.lean` axiom audit passed for 13,307 declarations, with standard axioms only. Catalog regeneration is unchanged. Documented in `docs/BITCOIN.md` and `docs/BITCOIN_AUDIT.md`. |
| R16 | `scripts/dovetail.py` excludes the top-level `audits/` directory from `lean_sources()`. It fails closed in two cases: when a manifest names a module there, and when any fingerprinted source imports one. A library aliased into `audits/` is still covered. | `tests/test_source_fingerprint.py`: all 8 tests pass (4 new). The real tree yields 343 sources, none under `audits/`. Documented in `docs/VERIFICATION.md`. |
| R15 | Pinned `bd8afd4` at [evidence/angelo-audit-bd8afd4](evidence/angelo-audit-bd8afd4/provenance.json). The two changed files are copied, and the 12 unchanged files are recorded by blob as identical to the `8d84bc9` copies. The live-exposure wording in `docs/ECONOMIC_RISK_AUDITS.md` is reworded to model-level claims, stating that the cited live and deployment reports are not in the repository. | Git blobs were verified against GitHub's tree. The pinned participation witness compiles from its evidence location with standard axioms only. |

`protocol-output.json` still records the September 29 digest, so a full
`scripts/validate.py` run is needed before documentation generation will accept
the reports again. Section 2's coupling no longer applies to audit files.
