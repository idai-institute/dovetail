import Dovetail.Protocol.Verification
import Lean.Data.Json.Basic

/-! Proof-connected dependency reports. External premises are predicates on a
specific deployment subject, not extra Lean axioms. Each argument carries a proof
from exactly its listed premises. An external premise is never labeled discharged;
established statements carry their own closed proof. The final certificate records
its dependency list. This checks supplied contracts, not completeness of a threat
model or the behavior of an unmodeled physical installation. -/
noncomputable section
namespace Dovetail.Verification

structure Premise (Subject : Type) where
  name : String
  description : String
  holds : Subject → Prop

structure Established where
  name : String
  description : String
  statement : Prop
  proof : statement

structure Argument (Subject : Type) (premises : List (Premise Subject)) where
  name : String
  description : String
  /-- A sound permitted dependency set, not a claim of minimality or necessity. -/
  dependencies : List String
  known : ∀ name ∈ dependencies, ∃ premise ∈ premises, premise.name = name
  conclusion : Subject → Prop
  proof : ∀ subject, (∀ premise ∈ premises, premise.name ∈ dependencies → premise.holds subject) →
    conclusion subject

structure Assurance {n : ℕ} (bundle : Bundle n) where
  Subject : Type
  premises : List (Premise Subject)
  established : List Established
  arguments : List (Argument Subject premises)
  unique_premises : (premises.map Premise.name).Nodup
  unique_established : (established.map Established.name).Nodup
  disjoint_names : ((premises.map Premise.name) ++ (established.map Established.name)).Nodup
  inhabited : ∃ subject, ∀ premise ∈ premises, premise.holds subject
  unique_arguments : (arguments.map Argument.name).Nodup
  certificateDependencies : List String
  known_dependencies : ∀ name ∈ certificateDependencies, ∃ premise ∈ premises, premise.name = name
  /-- The conclusion is a closed model certificate. Deployment-sensitive
  conclusions belong in `arguments`, whose conclusion depends on `subject`.
  An already-closed certificate may therefore ignore these premises. -/
  certify : ∀ subject, (∀ premise ∈ premises, premise.name ∈ certificateDependencies → premise.holds subject) →
    Certificate bundle

namespace Assurance
variable {n : ℕ} {bundle : Bundle n}

/-- Data-only view of assurance metadata. The CLI reads the corresponding typed
fields structurally; presentation-layer delaborators do not affect policy input. -/
def summary (a : Assurance bundle) :
    List (String × String) × List (String × String) ×
      List (String × String × List String) × List String :=
  (a.premises.map (fun p => (p.name, p.description)),
    a.established.map (fun p => (p.name, p.description)),
    a.arguments.map (fun p => (p.name, p.description, p.dependencies)), a.certificateDependencies)

/-- All established contracts necessarily have kernel-checkable evidence. -/
theorem established_proved (a : Assurance bundle) (contract : Established)
    (_member : contract ∈ a.established) : contract.statement := contract.proof

/-- A conditional argument cannot use an unlisted premise. Supplying a model of
all listed deployment obligations discharges the argument for that deployment. -/
theorem argument_holds (a : Assurance bundle) (subject : a.Subject)
    (valid : ∀ premise ∈ a.premises, premise.holds subject)
    (argument : Argument a.Subject a.premises) (_member : argument ∈ a.arguments) :
    argument.conclusion subject := argument.proof subject (fun p hp _ => valid p hp)
end Assurance
end Dovetail.Verification
