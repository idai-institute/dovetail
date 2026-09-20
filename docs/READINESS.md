# Repository readiness assessment

Assessed on 2026-09-20 against [the original design](ORIGINAL_FORMALIZATION.md).

## Verdict

Ready for continued research and review as a checked semantic/proof library. The concrete
semantic defects identified in the baseline review have been repaired, with regression
proofs. This is still a **partial implementation of the broader design**, not a complete
protocol synthesizer or a deployable system. See the repair table in
[SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md) and the exact assumptions in the technical guides.

## Verification

The full local validator checks all 70 library modules, all 104 named catalog references,
20 exploratory cases, 13 generated certificates, library axiom dependencies and semantic
regression proofs. It also checks umbrella coverage and catalog regeneration. Current
counts and evidence are recorded in [VALIDATION.md](../VALIDATION.md). No `sorry`, native
decision axiom or additional logical axiom is accepted. Existing nonfatal linter warnings
are recorded in the build log.

Lean 4.19.0 and the pinned mathlib dependencies are installed on the local ARM64 machine.
The GitHub Actions workflow supplies reproducible validation on Ubuntu x86_64, but a
remote workflow run has not been observed. Local success is the evidence presently held.

## Semantic repairs

- History positions now faithfully order invocation/response events and sequential clients.
- Agreement is cross-time; atomicity links effects and resolution; accountability requires
  eventual available evidence; operational environment classes cannot be empty.
- Bayesian utility is derived from the declared prior and actual execution/game payoff.
- Controllers and coalitions can retain arbitrary private memory. Active privacy and
  stateful Byzantine correctness quantify over those attacks. Oracle work memory is private.
- Local step couplings connect to actual coalition runs; complete prefix equality determines
  the infinite observation law. Single-time observation equality is not enough by itself.
- The ideal auction includes admission, real abstention, close and final settlement.
  Its conservation and unilateral incentive results include the declared two-opportunity
  controller execution. HTTPS now has a chronological prior-server-event theorem.
- Expected-time, enforcement and Bellman rules expose their substantive premises.

## Remaining scope and release decisions

1. **Physical realization:** real cryptography, TLS parsing, hardware, authenticated storage,
   clocks and escrow still require implementations and refinement/security proofs.
2. **Unfinished design extensions:** the general channel-machine compiler and port composition,
   CAS operation-history linearization proof, continuous infinite games and conditioning,
   belief-based sequential equilibrium, and automatic synthesis are not supplied. These are
   explicit scope gaps, not established theorems disguised as implementation results.
3. **Application obligations:** protocols must prove admissible scheduling, information-flow,
   drift, payoff integrability, and deviation representation. The specialized auction uses
   a fixed service schedule; its controller theorem is not a general concurrent auction
   or arbitrary-scheduler theorem. Coupling with failure and adaptive DP need separate rules.
4. **License:** no reuse license has been selected. This is an owner decision before publication.
5. **Maintenance:** the API is experimental. CI configuration exists but still needs its first
   hosted run. Exhaustive kernel proofs can require several minutes and substantial memory;
   no portable minimum resource requirement has been established.

Passing the kernel audit establishes conclusions from the written premises. The regression
suite additionally checks that specific previously admitted bad behaviors are now rejected;
it is not a proof that every future application faithfully models its deployment.
