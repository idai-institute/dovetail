# Writing a protocol

Lean is the authoring and specification language. There is no separate text
format or natural-language interpretation between your definitions and the
checker. This page outlines the path; the
[Protocol pipeline](../developers/reference/PROTOCOL_PIPELINE.md) gives the exact
interfaces.

## Before you start

Decide, in prose, three things the proofs will depend on:

- **the observer**: who sees what, and when;
- **the adversary**: which parties may deviate, with what memory and coordination;
- **the claim**: the exact quantifiers, for example *every* client program, or
  every coalition up to a given size.

Choose properties only after these are fixed. A property definition existing in
the library does not mean it fits your threat model.

## Authoring path

1. **Describe the substrate and fault boundary.** Define raw action types,
   rejection rules, persistent state, initial distributions, observations and
   permitted environments.
2. **Define honest code separately.** Use an arena profile, a private-memory
   controller or a typed `Protocol.Program`. A program receives service replies;
   it cannot inspect service state.
3. **Fix utilities and information.** Bind the arena to its utility, horizon,
   prior, outside option and environment class.
4. **List the exact obligations.** Create a `Verification.Bundle` with unique
   requirement names. Library adapters cover common property families; any Lean
   proposition can be included directly.
5. **Prove the obligations.** Supply a theorem of type
   `Verification.Certificate bundle`.
6. **Write the manifest and check it.** Copy an existing manifest, replace its
   module, bundle, certificate and assumptions, and run the checker.

## A minimal shape

```lean
import Dovetail

namespace MyProtocol
open Dovetail Verification

-- 1–3: substrate, honest programs and utilities, packaged as a model
def model : Model 3 := ...          -- three participants

-- 4: the requirements, each a name and an exact proposition
def bundle : Bundle 3 where
  model := model
  requirements := [
    ⟨"safety/conservation", model.Safety conserved⟩,
    ⟨"privacy/bids-hidden", ...⟩ ]
  nonempty := by simp
  unique_names := by decide

-- 5: the proofs
theorem certificate : Certificate bundle := ...

end MyProtocol
```

A `Requirement` is just a `name` and a `statement : Prop`; `Certificate bundle`
unfolds to "every listed statement holds". Library adapters such as
`Model.Safety`, `Model.FiniteProbability` and `Model.ResourceBound` anchor common
properties to the model's real executions.

```json title="protocols/my-protocol.json"
{
  "schema": "dovetail-verification-v1",
  "module": "Dovetail.Examples.MyProtocol",
  "bundle": "MyProtocol.bundle",
  "certificate": "MyProtocol.certificate",
  "assumptions": [
    "Plain-language description of every modeling choice a reviewer must accept."
  ]
}
```

The `...` placeholders stand for your development. Start from a working example
instead of a blank file: the
[transfer walkthrough](../developers/guides/RETRY_PAYMENT_WALKTHROUGH.md) builds a
complete protocol with proofs, and the [example gallery](../reference/examples.md)
lists larger ones.

## Making claims conditional

If a guarantee depends on the platform, such as authenticated ports or atomic
storage, do not hide it in the model. Use schema v2 to add a typed
**assurance** record, and v3 to add an **assumption audit** with packages.
The checker then reports which premises each claim depends on, and a reviewer
can allow or ban them. See the [Manifest format](../reference/manifest.md) and
[Assumption packages](../developers/reference/ASSUMPTIONS.md).

## Checking against someone else's requirements

If you are proposing a protocol for a requester, they seal a specification and
keep its digest. You run:

```sh
python3 scripts/dovetail.py check-request protocols/candidate.json \
  --specification request.json --specification-sha256 <digest> --model-only
```

Success requires `request_satisfied: true` in the JSON report. See
[Requester-owned specifications](../developers/audits/VERIFICATION.md#requester-owned-specifications).

## Getting help from Lean

Keep proofs close to the definitions they use, and prefer the library's reusable
bridges (execution invariants, refinement, coalition safety) over re-deriving
semantics. The [DSL reference](../developers/reference/DSL_REFERENCE.md) and
[module index](../developers/reference/MODULE_INDEX.md) list what exists.
