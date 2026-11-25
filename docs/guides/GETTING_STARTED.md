# Getting started

To use Dovetail as a dependency, start with the
[separate Lake consumer example](../../examples/consumer/README.md). It pins a
validated commit and compiles the quota tutorial outside the Dovetail checkout.
The commands below develop and check protocols within this repository.

## Build and check an existing protocol

From the repository root, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build Duper
lake build
python3 scripts/dovetail.py check protocols/shared-infrastructure.json --model-only
lake exe cost-sharing-demo
```

The checkout selects Lean 4.34.1 and the dependencies in `lake-manifest.json`.
The checker elaborates the selected certificate and audits its dependencies; the
demo executes a reference implementation. These serve different purposes.
See [development](../DEVELOPMENT.md) for installation, full validation and all demos.

## A complete small DSL example

[Quota.lean](../examples/Quota.lean) is the runnable source for this tutorial.
The [transfer walkthrough](RETRY_PAYMENT_WALKTHROUGH.md) develops the longer example
used in the presentation, including complete Lean proofs. Both import only
`Dovetail.Protocol.Language` and use
`Dovetail.Protocol`. Check the complete file with:

```sh
lake env lean docs/examples/Quota.lean
```

An interface gives each request its own reply type:

```lean
inductive Request where
  | claim
  | remaining

def api : Interface where
  Call := Request
  Reply
    | .claim => Bool
    | .remaining => Nat
```

A service carries persistent state. Its interpreter must enforce the quota even
if the caller ignores a recommended client program:

```lean
abbrev service : Service api where
  State := Nat
  initial := PMF.pure 2
  invoke
    | .claim, 0 => PMF.pure (0, false)
    | .claim, n + 1 => PMF.pure (n, true)
    | .remaining, n => PMF.pure (n, n)
```

The client has no operation for reading internal service state. It learns the
remaining quota through the explicit query. The continuation after each call
receives a reply of the type declared by the interface:

```lean
def client : Program api Nat :=
  .call .claim fun _ =>
  .call .claim fun _ =>
  .call .remaining fun n => .pure n

theorem client_result : client.run service = PMF.pure (0, 0) := by
  simp only [Program.run, Program.eval, client, service, PMF.pure_bind]
```

The result is a probability mass function on **final state × return value**.
Here all operations are deterministic, so it is a point mass at `(0, 0)`.
Discarding internal state or exposing selected state fields requires an explicit
observation projection.

The same file proves `exhausted`: a claim at zero is rejected. More generally,
`quota_never_increases` proves that **every** terminating client returning a
natural number, including clients using random sampling, leaves the quota no
larger than its starting value on every supported execution. Its proof is by
induction over program syntax and uses the actual `Program.eval` semantics.
This is a reusable safety fact, beyond evaluating the one example client.

## From this service to a protocol

The small example has no participants, utilities or malicious network. To model
an auction or distributed protocol, add those explicitly:

1. Define the substrate's state and transition law, including rejection and fault
   behavior, and the information each participant can observe.
2. Define honest programs and the allowed adversaries/schedulers. Use private
   memory or pooled coalition policies where the threat model requires them.
3. Define utilities, public disclosure, deadlines and fairness assumptions.
4. State requirements about actual executions, then supply Lean proofs and a
   `Verification.Certificate` for a bundle.
5. Add a manifest and run the checker. For conditional realization claims, use
   the typed assurance and assumption-package API.

Continue with [formalization](../reference/FORMALIZATION.md), [DSL reference](../reference/DSL_REFERENCE.md)
and the [authoring guide](../reference/PROTOCOL_PIPELINE.md). A plain `Program` is an open
service client; a full multi-party model additionally specifies how participants
and the environment interact.
