# Five GDoc implementation follow-ups — 2026-10-12

These changes follow the owner's explicit five-item request. They are an
implementation follow-up, not another order of audit. The active baseline
validation was allowed to finish before any proof input changed: it passed all
316 production modules, 41 manifests and 515 requirements. Its
[evidence](evidence/implementation-validation-2026-10-12/validation.json) remains
preserved separately from the checks for this change.

## What changed and why

| Request | Implementation and callers | Semantic discriminator |
| --- | --- | --- |
| 1. State invariance and safety | [Trace](../Dovetail/Properties/Trace.lean) defines `SamePrefix`, `BadPrefix` and general `Safety`, plus `StateInvariant` and its safety theorem. [Model](../Dovetail/Protocol/Verification.lean) defines type-indexed `HistorySafety`; `StateInvariant` specializes it to current state. Type-indexed inductive invariants bridge to history safety. Existing model, threat-context and adaptive state-only APIs and production callers are migrated. | Nondecreasing traces are safety but cannot be characterized by a predicate of the current number. Eventual true is not safety. An actual constant-state arena passes its state invariant but emits two events, violating the history bound. |
| 2. Accounting names | `Auction.exact_payment_balance`, `AuctionMechanism.funded_accounting_identity`, and the abstract auction's derived-ledger identity replace deficit/conservation names. [AuctionAccounting](../Dovetail/Examples/AuctionAccounting.lean) replaces the old module name. Combinatorial, cost-sharing, Assurance and the affected use-case derived identities are also migrated. Catalog references, manifests and documentation follow the same names. | The mathematical equations remain unchanged. The server's materialized-ledger conservation and per-account consistency remain distinct. Actual cost-covering no-deficit and physical transition-conservation theorems retain those names. |
| 3. Operational IR | [OperationalContext](../Dovetail/OperationalContext.lean) reads `outside i (θ i)` and compares it with expected honest execution utility at the context horizon for every complete type profile and allowed environment. `Model.IndividuallyRational` exposes it, and the existing [auction certificate](../Dovetail/Examples/SealedAuction.lean) now uses it. | Raising only the auction's outside option from zero to one rejects participation at all-zero values; the identical arbitrary-private-memory incentive theorem remains valid. |
| 4. Persistence and completion | [Temporal](../Dovetail/Temporal.lean) supplies `Persistent` and `persistent_of_step`. `finality_of_step` connects local preservation to `Finality`; `agreement_of_persistence` consumes that predicate. Quorum and committee callers use the bridge. `IrreversibleCompletion` is eventual completion plus persistence, and the [transaction contract](../Dovetail/Properties/Transactions.lean) derives it under each participant's progress condition. | A trace completes at time zero, revokes at one, and completes forever from two. It satisfies eventual stability but fails irreversible completion. A monotone completion trace and the existing committing transaction pass. |
| 5. Implementation API | The unused game-level `WeakImplementation` and `FullImplementation` are removed. [Implementation.Specification](../Dovetail/Principals.lean) is the single interface for the declared equilibrium predicate, outcome and goal, including its existing implication and transport proofs. | [Congestion](../Dovetail/Examples/Congestion.lean) already proves `Weak` and refutes `Full` with cost-10 and cost-12 equilibria. The regression exercises these results and rejects vacuous full implementation with no equilibria. |

General safety follows the finite-bad-prefix characterization in
[Alpern–Schneider, §2](https://www.cs.cornell.edu/fbs/publications/85-650.pdf).
The safety classifier ranges over infinite traces; `Model.HistorySafety` is the
finite-execution adapter for the arena's actual supported histories. Recording
history does not add observations or external channels missing from the model.

Execution IR is ex post in the complete type profile and expected over execution
randomness. It is neither prior-interim nor pathwise IR. A declared reservation
utility is not automatically the payoff of an available abstention action.
`Specification.Full` implements its goal predicate at all equilibria and requires
an equilibrium to exist; it does not assert that every accepted outcome occurs
or quantify over strategies absent from the underlying game.

Persistence forbids revocation after **any** completion, including an early one.
It allows the protocol to keep serving other requests. Quiescence is not silently
included in the completion property.

## Direct API migration

No compatibility aliases are retained. The certificate count is unchanged by
replacing names and connecting the existing auction IR requirement.

| Old requirement | Current requirement |
| --- | --- |
| `conservation/all-behavioral-executions` | `accounting/derived-ledger-identity-all-profiles` |
| `conservation/arbitrary-memory-Byzantine-paths` | `accounting/derived-ledger-identity-coalition-paths` |
| `mechanism/arbitrary-size-funded-conservation` | `mechanism/arbitrary-size-funded-accounting-identity` |
| `settlement/no-mechanism-deficit` | `settlement/exact-payment-balance` |
| `participation/ex-post-individual-rationality` (auction) | `participation/execution-outside-option` |
| `payments/escrow-conservation` (bandwidth) | `payments/escrow-accounting-identity` |
| `settlement/money-and-item-conservation` | `settlement/money-and-item-accounting-identity` |
| `payments/funded-conservation` | `payments/funded-accounting-identity` |
| `payments/toll-conservation` | `payments/toll-accounting-identity` |
| `payments/sponsor-inclusive-conservation` | `payments/sponsor-inclusive-accounting-identity` |

Assurance's wallets, escrow and paid amounts are derived from its protocol state;
its invariant now explicitly says ledger identity. Combinatorial VCG's
`accounting_identity` and the combinatorial/cost-sharing
`escrow_accounting_identity` helpers say what their algebra proves. Requirement
notes distinguish derived balances from materialized state and operator costs.
The abstract equations do not establish deployed transfers.

## Validation and preservation

Validation passed on the final source fingerprint
`3c392c540991e774fe63c36f1300b7b0ed48b5d897e67cab4a1316def05d9d91`:

- Whole-library build and umbrella coverage: **316 production modules**.
- Axiom audit: **13,533 safe Dovetail declarations**.
- **25** normal Lean regression/documentation commands and **six** relevant Python
  integration suites, including CLI rejection paths and the new requirement labels.
- **41 certificates / 515 named requirements**, each checked through `check --model-only` with kernel replay of its proof-dependency closure. This is separate
  from the completed baseline's every-module replay; no new every-module replay
  is claimed here.
- Catalog regeneration matched; generated module/protocol documentation passed
  its freshness check against the new reports.
- Six browser-model tests and desktop/mobile interaction checks passed through
  the forwarded preview URL, including changing the auction outside option while
  keeping incentives unchanged. The actual desktop browser was not exercised.
- The mathematical-reference PDF was regenerated and remains 88 pages, with the
  updated safety, completion, accounting and source-path text checked.

The [machine-readable validation summary](evidence/gdoc-followups-validation-2026-10-12/validation.json),
[reproduction runner](evidence/gdoc-followups-validation-2026-10-12/validate_followups.py),
[validation log](evidence/gdoc-followups-validation-2026-10-12/validation.log), and
[browser record](evidence/gdoc-followups-validation-2026-10-12/browser-check.json)
record the scopes separately. The new semantic suite is
[tests/GDocFollowupRegressions.lean](../tests/GDocFollowupRegressions.lean), included
in the normal validator. The existing final-audit transaction suite also checks
the irreversible-completion consequence. Evidence is saved under
[evidence/gdoc-followups-validation-2026-10-12](evidence/gdoc-followups-validation-2026-10-12).

All local proof commands use `scripts/resource_limited_run.py`, one invocation
at a time, with the existing 2 GiB budget. No source inputs are changed during
builds. Historical audit evidence and existing work are retained.
`docs/ORIGINAL_FORMALIZATION.md` is preserved with SHA-256
`69a98a8dae16e007a2b5bd6c732048c3deb08c8fcdc69a34a59d964e1d918306`.

The existing interactive preview remains available at
http://vps.taile8ac7a.ts.net:8765 (fallback http://100.70.60.26:8765).
The outside-option experiment now includes the actual auction scenario and links
to the Lean regression. Browser calculations illustrate the claims; they do not
run the proof checker.
