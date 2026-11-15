export const decisions = [
  {
    "id": "R1",
    "title": "Charge the right account",
    "decision": "Keep",
    "type": "Certificate",
    "summary": "The complete auction names per-account materialized ledger consistency.",
    "scope": "Replay preserves bidder and seller balances. Atomic durable append remains a substrate assumption.",
    "evidence": [
      "Dovetail/Examples/AuctionComplete.lean",
      "Dovetail/Examples/AuctionServer.lean"
    ],
    "lab": "ledger",
    "status": "Implemented now"
  },
  {
    "id": "R2",
    "title": "Separate accounting promises",
    "decision": "Keep",
    "type": "Evidence labels",
    "summary": "Auction and use-case certificates name derived accounting identities, exact payment balance, nonnegative revenue and escrow solvency precisely.",
    "scope": "An identity on derived balances does not verify transfers; operator costs are absent from the revenue bound.",
    "evidence": [
      "Dovetail/Examples/CombinatorialAuction.lean",
      "docs/guides/COMBINATORIAL_AUCTION.md"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R3",
    "title": "Cover actual coalition attacks",
    "decision": "Keep",
    "type": "Execution bridge",
    "summary": "Assurance now covers pure deviations and actual randomized arena attacks with arbitrary retained memory.",
    "scope": "The baseline utility 6 belongs to all-join play without timeouts after four rounds. Other attack contexts receive a bound, not a new equilibrium claim.",
    "evidence": [
      "Dovetail/Examples/AssuranceCoverage.lean"
    ],
    "lab": "coalitions",
    "status": "Implemented now"
  },
  {
    "id": "R4",
    "title": "Record who was honest when deciding",
    "decision": "Change",
    "type": "Execution history",
    "summary": "Decision events are tagged with the corruption set admitted before their transition; instrumentation projects exactly to Machine.run.",
    "scope": "Honest-at-decision and forever-correct agreement are distinct variants. Reachable examples demonstrate the difference. Neither alone is full consensus.",
    "evidence": [
      "Dovetail/Protocol/AdaptiveHistory.lean",
      "Dovetail/Examples/AuditRepairs/AdaptiveAgreement.lean"
    ],
    "lab": "adaptive",
    "status": "Implemented now"
  },
  {
    "id": "R5",
    "title": "Name the privacy observer and horizon",
    "decision": "Keep",
    "type": "Scope adapter",
    "summary": "Bounded and all-time transcript confidentiality are explicit; all-time implies bounded. ReleasePolicy uses the bounded name.",
    "scope": "Observers, admitted inputs, own inputs, coalitions, release and time remain requester-defined. Empty coalitions and time zero can be meaningful.",
    "evidence": [
      "Dovetail/Protocol/PrivacyScope.lean",
      "Dovetail/Privacy/Specification.lean"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R6",
    "title": "Prove attack coverage",
    "decision": "Change",
    "type": "Generic theorem",
    "summary": "Covers transfers memberwise and transferable payoff bounds; FaithfullyRepresents records the stronger equality obligation.",
    "scope": "One abstract deviation must bound all members together. Nonempty attack spaces alone do not establish coverage.",
    "evidence": [
      "Dovetail/CoalitionCoverage.lean",
      "Dovetail/Examples/AssuranceCoverage.lean"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R7",
    "title": "Specify the full transaction contract",
    "decision": "Keep",
    "type": "Canonical contract",
    "summary": "The distributed contract includes participant agreement, stable decisions, preparation history, progress and failure-free nontriviality. It now derives irreversible completion from eventual completion plus persistence.",
    "scope": "Atomic visibility is separate. Regression fixtures accept commitment and reject abort-only behavior, disappearing decisions and staged visibility. This does not upgrade the existing TwoPC safety proof to full liveness.",
    "evidence": [
      "Dovetail/Properties/Transactions.lean",
      "tests/FinalAuditRegressions.lean"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R8",
    "title": "Use precise property names",
    "decision": "Change",
    "type": "Names and semantics",
    "summary": "StateInvariant is separate from finite-bad-prefix Safety; HistorySafety checks actual recorded runs. Implementation uses the existing Specification.Weak and .Full API. Superseded names are removed.",
    "scope": "General Bayesian ExPostIC differs from dominance. In direct private-value mechanisms over the full type/report domain, the familiar notions coincide.",
    "evidence": [
      "Dovetail/Finance/Stablecoin/Collateral.lean",
      "Dovetail/Properties/Trace.lean",
      "Dovetail/Protocol/Verification.lean",
      "Dovetail/Principals.lean",
      "Dovetail/Examples/Congestion.lean",
      "docs/reference/PROPERTY_REFERENCE.md"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R9",
    "title": "Compare with actual abstention",
    "decision": "Change",
    "type": "Participation",
    "summary": "Participation and OpportunityIR are explicit. Combinatorial IR compares actual abstention; the existing auction certificate now compares expected execution payoff with OperationalContext.outside.",
    "scope": "Raising only the auction’s outside option can invalidate participation while the same arbitrary-memory incentive proof remains valid. A benchmark requires a separate proof to equal an available abstention action.",
    "evidence": [
      "Dovetail/Participation.lean",
      "Dovetail/Examples/CombinatorialAuction.lean",
      "Dovetail/Examples/SealedAuction.lean",
      "tests/GDocFollowupRegressions.lean"
    ],
    "lab": "participation",
    "status": "Implemented now"
  },
  {
    "id": "R10",
    "title": "Demonstrate retained honest memory",
    "decision": "Change",
    "type": "Fixed-interface certificate",
    "summary": "A generic controller lift preserves the original history and memory law. A certificate requires two uses of one private fair bit.",
    "scope": "Memory types and initialization are fixed by the request. Lifted arbitrary profiles can act while inactive, so that larger deviation class is an over-approximation.",
    "evidence": [
      "Dovetail/ControllerLift.lean",
      "Dovetail/Examples/AuditRepairs/RetainedCoin.lean"
    ],
    "lab": "memory",
    "status": "Implemented now"
  },
  {
    "id": "R11",
    "title": "Measure a protocol’s own execution",
    "decision": "Keep",
    "type": "Probability certificate",
    "summary": "Leader election now connects its actual arena law to the geometric recursion and certifies finite failure probabilities and almost-sure termination.",
    "scope": "The substrate supplies fresh independent coins in synchronous rounds. Positive finite-time failure is compatible with measure-zero perpetual failure.",
    "evidence": [
      "Dovetail/Examples/LeaderElectionCertificate.lean"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R12",
    "title": "Account for every unit of issuance",
    "decision": "Keep",
    "type": "Named theorem requirement",
    "summary": "The earlier exact chain accounting theorem is now a named Bitcoin certificate requirement.",
    "scope": "UTXO balance, burns, unclaimed rewards and genesis account for issuance. Coin-lifetime identity is separate; the existing removed-output requirement is a local consumption invariant.",
    "evidence": [
      "Dovetail/Consensus/Bitcoin/Chain.lean",
      "Dovetail/Examples/Bitcoin.lean"
    ],
    "lab": "accounting",
    "status": "Implemented now"
  },
  {
    "id": "R13",
    "title": "Distinguish model and deployment conclusions",
    "decision": "Keep",
    "type": "Assurance scope",
    "summary": "Assurance documents closed certificates separately from subject-indexed deployment arguments. Dependency lists are sound permitted sets.",
    "scope": "An already-closed model theorem can ignore deployment premises. Arguments about a particular deployment must depend on that subject.",
    "evidence": [
      "Dovetail/Protocol/Assurance.lean",
      "docs/reference/ASSUMPTIONS.md"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R14",
    "title": "Repair dependent documentation and reports",
    "decision": "Change",
    "type": "Documentation",
    "summary": "Property guides, certificate names and counts, the import comparison record and generated navigation follow the implementation.",
    "scope": "The five unexplained Google export blocks remain unexplained. The fourteen economic-risk models do not establish current deployed exposure.",
    "evidence": [
      "docs/reference/PROPERTY_REFERENCE.md",
      "docs/ECONOMIC_RISK_AUDITS.md",
      "audits/google-doc-audits-2026-10-12/README.md",
      "audits/IMPLEMENTATION_2026-10-12.md",
      "audits/GDOC_FOLLOWUPS_2026-10-12.md"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R15",
    "title": "Pin evidence and record missing evidence",
    "decision": "Change",
    "type": "Evidence boundary",
    "summary": "Both branch revisions remain pinned. The implementation record distinguishes model evidence from absent deployment evidence.",
    "scope": "No reviewer confirmation, push-time evidence or current deployment report was invented or requested from third parties.",
    "evidence": [
      "audits/evidence/angelo-audit-bd8afd4/provenance.json",
      "audits/IMPLEMENTATION_2026-10-12.md"
    ],
    "lab": null,
    "status": "Documented boundary"
  },
  {
    "id": "R16",
    "title": "Keep the fingerprint boundary closed",
    "decision": "Change",
    "type": "Verifier",
    "summary": "The import-header guard covers multiline imports, nested comments, quoted names and runtime imports; regression checks are part of validation.",
    "scope": "The source fingerprint establishes source identity, not an operating-system or compiler attestation. Audit artifacts are excluded unless reached through included aliases.",
    "evidence": [
      "scripts/dovetail.py",
      "tests/test_source_fingerprint.py"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R17",
    "title": "Show what kind of evidence is present",
    "decision": "Keep",
    "type": "Catalog metadata",
    "summary": "Selected certificate entries carry manifest-backed evidence-kind and scope notes; the implementation record maps definitions to callers.",
    "scope": "These are explanatory labels. The open Lean Prop requirement language remains unchanged, and browser calculations remain illustrations.",
    "evidence": [
      "docs/reference/PROTOCOL_CATALOG.md",
      "scripts/documentation.py",
      "audits/IMPLEMENTATION_2026-10-12.md"
    ],
    "lab": null,
    "status": "Implemented now"
  },
  {
    "id": "R18",
    "title": "Expose the durability assumption",
    "decision": "Keep",
    "type": "Storage boundary",
    "summary": "The source and implementation record identify atomic durable append and durable treasury retention as assumptions.",
    "scope": "Replay and volatile recovery are verified in the reference model. No physical storage implementation or deployment conformance proof has been supplied.",
    "evidence": [
      "Dovetail/Examples/AuctionServer.lean",
      "Dovetail/Institutions/ParticipatoryBudgeting/Protocol.lean",
      "audits/IMPLEMENTATION_2026-10-12.md"
    ],
    "lab": null,
    "status": "Documented boundary"
  }
];
export const dropped = [
  'Another round of agreement is independent corroboration.',
  'A stale branch pin invalidates evidence checked at that exact commit.',
  'Missing a named requirement means its supporting proof was never checked.',
  'A generic coverage theorem with an explicit hypothesis is a false theorem.',
  'Unused predicates, short proofs or zero-time cases should be deleted automatically.'
];
