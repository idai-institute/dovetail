# What a result means

A `verified` report is strong evidence about a narrow thing. This page states
what it establishes and what it leaves to review.

## What a verified certificate establishes

- **Every listed proposition is proved.** The certificate has exactly the type
  `Verification.Certificate bundle` for the named bundle.
- **Only standard axioms are used.** Every logical dependency, including private
  helpers, relies only on `propext`, `Classical.choice` and `Quot.sound`.
  `sorry`, native-decision axioms and extra axioms fail the audit.
- **Proof bodies were checked again.** Declarations are replayed into a fresh
  Lean kernel, so a metaprogram cannot slip a malformed proof past the build.
- **The inputs are fingerprinted.** The report records a hash of the Lean
  sources, dependency lock, checker and manifests. A change during checking
  invalidates the run.

## What it does not establish

!!! warning "Read the propositions, not the names"
    A requirement name, a theorem name or an English description in the manifest
    is not a proof of anything. The Lean statement is the claim.

- **That the model is the right model.** Choices built into a transition,
  observation function or utility are part of the definition. They need human
  review against the intended system.
- **That assumptions hold.** Allowing an assumption package permits a claim to
  rely on its premises. It does not prove a platform satisfies them.
- **That a deployment is correct.** Reference services and demos are not
  deployed implementations. Physical obligations, such as networks, storage,
  payments and cryptography, are reported as `external-obligations-remain`.
- **That the requirements are what someone asked for.** A self-declared bundle is
  only the author's list. Use `check-request` with a sealed specification to bind
  it to an external request.
- **That building untrusted code is safe.** Building a Lean module runs its
  macros with your permissions. The audit protects the reporting step after
  compilation; it is not an operating-system sandbox.

## Questions to ask of any result

1. Which observer and adversary class does each proposition quantify over?
2. Is the guarantee unilateral or coalitional? Exact or approximate? Almost sure
   or with positive probability?
3. Which premises does each conditional claim depend on, and are they acceptable?
4. Do `boundary/` or `mutation/` requirements prove a *failure*? Many intentionally
   certify counterexamples.

For the full account, see [Verification and semantic boundaries](../developers/audits/VERIFICATION.md)
and the [Readiness assessment](../developers/audits/READINESS.md).
