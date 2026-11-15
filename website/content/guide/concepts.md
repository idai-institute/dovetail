# Core concepts

Dovetail separates **what a protocol is**, **what is required of it**, and
**the evidence that the requirement holds**. Each is a distinct Lean artifact.

## The model

### Protocol and substrate

A protocol runs on a **substrate**: global state, participant and environment
actions, private types, and a probabilistic transition law. Each round, the
environment and every participant act, and the transition produces the next
state and a list of events. The substrate also defines what happens to
malformed, unauthorized or missing actions. An action type never requires a
proof that its sender is honest.

### Observations

A **history** is the full record of an execution. It is not automatically
visible to anyone. Each participant and the environment receive a **view**, an
explicit projection of the history. Privacy claims are statements about these
projections.

### Participants and adversaries

Honest behaviour is written separately from the substrate, as a strategy, a
controller with private memory, or a typed program. **Adversaries range over the
same raw interface**: any strategy, any private memory, and, where the threat
model requires it, coordinated coalitions or a malicious scheduler. Properties
quantify over these adversary classes explicitly.

### Utilities and context

Incentive claims need payoffs. Utilities are computed from actual executions,
together with a horizon, a prior over private types and an outside option.

!!! note "Mathematical semantics"
    Executions are probability distributions (`PMF`) over histories, including
    infinite executions for liveness. They are not a production runtime, network
    server or smart contract. See the [Formalization](../developers/reference/FORMALIZATION.md).

## The requirements

### Properties

A **property** is a precise Lean definition: safety, liveness, privacy,
incentive compatibility, coalition resistance and others. Different properties
quantify differently; for example, truthfulness against unilateral deviations is
weaker than resistance to coalitions. The [Property reference](../developers/reference/PROPERTY_REFERENCE.md)
states each definition and its quantifiers.

### Bundle

A **bundle** (`Verification.Bundle`) is the nonempty list of named requirements
for one protocol. Each entry pairs a unique name with a Lean proposition. The
proposition is the claim; the name is a label.

## The evidence

### Certificate

A **certificate** is a Lean theorem of type `Verification.Certificate bundle`.
It proves every proposition in the bundle. A failed property should lead to a
counterexample or a revised protocol, never to a weakened proposition kept under
the same name.

### Assumptions and assurance

Domain assumptions, such as authenticated channels or durable storage, are
**typed premises** of conditional theorems, not extra Lean axioms. An
**assurance** record separates established contracts, external obligations that
a deployment must still meet, and conditional arguments that depend on named
premises. **Assumption packages** group premises so a checker policy can allow or
ban them. See [Assumption packages](../developers/reference/ASSUMPTIONS.md).

### Manifest

A **manifest** is a JSON file under `protocols/` naming the Lean module, bundle,
certificate and, in later schema versions, the assurance and assumption audit.
It is what the checker reads. See the [Manifest format](../reference/manifest.md).

### Requester-owned specification

When one party asks another to design a protocol, the requester seals a
**specification** before work starts. The checker's `check-request` command then
confirms that the candidate's requirements are exactly the sealed ones, so a
proposer cannot substitute a weaker claim under the same label.

## How they connect

```mermaid
flowchart TD
  S[Substrate and observations] --> P[Honest programs]
  S --> A[Adversary classes]
  P --> R[Requirements bundle]
  A --> R
  U[Utilities and context] --> R
  R --> C[Certificate]
  X[Assurance and packages] --> C
  C --> M[Manifest]
  Q[Sealed specification] -.optional.-> K
  M --> K[Checker]
```
