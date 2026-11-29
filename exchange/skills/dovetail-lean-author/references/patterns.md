# Patterns and pitfalls

These are sketches, not checked files. Compile your version with `lean_compile`.

## Client: a spec file wrapping a reviewed family (Pattern B)

```lean
import Dovetail.Exchange.DataAccess
set_option autoImplicit false
noncomputable section
namespace Dovetail.Exchange.Requests.alice.N0123456789abV1
open Dovetail.Exchange

/-- Subject may read `name` and `age` of rows whose `country` is `"CH"`. -/
def params : DataAccess.Params := { allowed := ["name", "age"], filter := .eq "country" "CH" }

def specification : Dovetail.Verification.Specification 1 := DataAccess.specification params
end Dovetail.Exchange.Requests.alice.N0123456789abV1
```

The `Params` fields come from `dovetail/Dovetail/Exchange/DataAccess/Basic.lean`; check them there.

## Client: a new fixed-interface request (Pattern A)

```lean
import Dovetail.ThreatContext
import Dovetail.Protocol.Verification
-- import the arena/environment you reuse, or define them here
set_option autoImplicit false
noncomputable section
namespace Dovetail.Exchange.Requests.alice.N0123456789abV1
open Dovetail.Verification

def arena : Arena 2 := ...            -- raw actions incl. malformed/abstain; no honesty proofs in actions
def context : OperationalContext arena := ...   -- environments, horizon, utilities (or 0 when unused)
def environment : ... := ...

/-- The requirement on any candidate honest profile: a named, reviewable proposition. -/
def Required (candidate : arena.Profile) : Prop := ...

def request : FixedInterfaceRequest 2 where
  arena := arena; context := context; substrate := "what the physical substrate is assumed to be"
  required := Required

def specification : Specification 2 := request.specification

/-- For the reviewer: what every satisfying candidate guarantees. -/
theorem consequence (c : arena.Profile) (h : request.required c) : ... := ...
end Dovetail.Exchange.Requests.alice.N0123456789abV1
```

## Provider: several requirements

```lean
def M : Model 1 := DataAccess.model code
def bundle : Bundle 1 := specification.bundle M
def FixedModel : Prop := ∃ c, M = DataAccess.model c            -- name each statement
theorem fixed : FixedModel := ⟨code, rfl⟩
theorem certificate : Certificate bundle :=
  certify_cons fixed (certify_cons only_learns (certify_cons delivers certify_nil))
```

If `certify_cons` fails to unify, `show` or `change` the head statement into exactly the form that
appears in `specification.requirements M`. Do not `simp` inside the requirement list.

## Pitfalls seen in practice

- **Model swap.** The candidate certifies a different, easier model than the one the spec fixes.
  Pattern A and B specs pin the model, so the proof fails. Fix the code, never the model.
- **Leaky code that type-checks.** `OnlyLearns` fails when replies depend on hidden fields. Prove
  that the code factors through the entitlement (`onlyLearns_of_factor`) instead of reasoning
  about runs.
- **Vacuous spec.** A spec without a delivery requirement is satisfied by a service that always
  refuses. Clients: add `Delivers` or an equivalent.
- **Over-importing.** `import Dovetail` makes replay slow. Import the exact modules.
- **Slow `decide`.** Big finite enumerations time out under the memory limit. Prove a general
  lemma instead, or split the domain.
- **Wrong module path.** The file path must match the module name (`.` becomes `/`, plus `.lean`),
  and the file must sit under `mine/`.
- **Changing a posted spec.** It is frozen. Counter with version `V<v+1>` instead.
