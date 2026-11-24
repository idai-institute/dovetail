# Audit records

This directory preserves historical review discussions, decisions and witnesses.
Use [VALIDATION.md](../VALIDATION.md) for current checked-source evidence and
[review/README.md](../review/README.md) for the evidence index.

October audit implementation: [five GDoc follow-ups](GDOC_FOLLOWUPS_2026-10-12.md).


The authorized implementation follow-up is recorded in
[IMPLEMENTATION_2026-10-12.md](IMPLEMENTATION_2026-10-12.md), with exact definitions,
callers, certificate changes, remaining external boundaries and validation.

Start with the [fifth-order audit and implementation record](FIFTH_ORDER_META_AUDIT_2026-10-12.md),
the final round requested by the owner. It fixes a newly discovered import-header
gap in the fingerprint guard, adds per-account consistency to the auction
certificate, corrects the incentive guides, and records the final dispositions
of R1–R18. The [interactive proof explorer](../website/README.md) presents four
experiments and the decision register with evidence links and progress labels.

The [fourth-order meta-audit](FOURTH_ORDER_META_AUDIT_2026-10-12.md)
introduced the **decision register** (R1–R18), replacing the action lists
of all earlier rounds. It audits the third-order review, adds the reviewer's newer
participation witness (branch head `bd8afd4`), and proves the coverage bridge that
the third-order Assurance argument assumed ([witness](FourthOrderAuditChecks.lean)).
Its implementation-status section records the owner decisions taken since:
exact Bitcoin supply accounting (R12), `audits/` excluded from the certificate
source digest with fail-closed guards (R16), and the `bd8afd4` pin plus reworded
live economic claims (R15). Reopen a register item only with new evidence.

The [third-order meta-audit](THIRD_ORDER_META_AUDIT_2026-10-12.md) follows.
It gives explicit **keep**, **drop**, and **change** decisions on the second-order
review, accepts attribution corrections, and qualifies claims about
over-approximations, proof dependencies, and execution bounds. Its
[Lean witnesses](ThirdOrderAuditChecks.lean) prove the soundness of a no-gain
over-approximation under coverage and demonstrate wrong-account charging that
preserves the ledger total.

The [first meta-audit](META_AUDIT_2026-10-12.md) compares the
local reviews, all three imported Google Docs tabs, and the repository's current
and retained historical audit reports. It gives explicit **keep**, **drop**, and
**change** decisions and a prioritized list of recommended work.

The [second-order meta-audit](SECOND_ORDER_META_AUDIT_2026-10-12.md)
reviews the earlier reports, including the first meta-audit. It revises seven of
the meta-audit's decisions and corrects the evidence for two more. It also
reports compiling the external `angelo-audit` branch witnesses. Its
[Lean witnesses](SecondOrderAuditChecks.lean) check claims the meta-audit made
in prose only.

The third-order pass saved the external witnesses at pinned commit
[`8d84bc9`](evidence/angelo-audit-8d84bc9/provenance.json) and rechecked all 12,
along with the second-order witness file. The
[validation record](evidence/third-order-validation-2026-10-12/validation.json)
contains source hashes and logs for those checks and the new witnesses.

The original reports are preserved as evidence of what their authors wrote;
their findings are not all endorsed:

- [Original property review](PROPERTY_REVIEW_2026-10-12.md).
- [Semantics recheck](PROPERTY_SEMANTICS_RECHECK_2026-10-12.md) (a separate pass
  by the same author, not independent reviewer corroboration) and
  [its Lean witnesses](PropertySemanticsChecks.lean).
- [Imported Google document](google-doc-audits-2026-10-12/README.md), including
  the tab exports, formatting-preserving HTML, and provenance.
- [Meta-audit Lean witnesses](MetaAuditChecks.lean).

Validation scope is recorded in each report. Files here are audit artifacts,
not production imports or additional production proof counts. Run any Lean
checks through `scripts/resource_limited_run.py` as required by `AGENTS.md`.
