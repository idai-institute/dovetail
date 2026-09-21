import Dovetail.Protocol.Assurance

/-! Named assumption packages do not add logical axioms. They group the typed
premises of an assurance record; argument proofs still receive only their declared
dependencies. Policies govern permission to rely on a premise, not its truth.
Dependency lists are sound upper bounds and need not be minimal. -/
noncomputable section
namespace Dovetail.Verification

structure AssumptionPackage {Subject : Type} (premises : List (Premise Subject)) where
  name : String
  description : String
  members : List String
  unique_members : members.Nodup
  known : ∀ name ∈ members, ∃ premise ∈ premises, premise.name = name

structure AssumptionPolicy where
  allowed : String → Prop
  banned : String → Prop

def AssumptionPolicy.Accepts (policy : AssumptionPolicy) (dependencies : List String) : Prop :=
  ∀ name ∈ dependencies, policy.allowed name ∧ ¬ policy.banned name

theorem AssumptionPolicy.ban_wins (policy : AssumptionPolicy) (dependencies : List String)
    (name : String) (used : name ∈ dependencies) (banned : policy.banned name) :
    ¬ policy.Accepts dependencies := fun accepted => (accepted name used).2 banned

def AssumptionPackage.Holds {Subject : Type} {premises : List (Premise Subject)}
    (package : AssumptionPackage premises) (subject : Subject) : Prop :=
  ∀ premise ∈ premises, premise.name ∈ package.members → premise.holds subject

def AssumptionPackage.combine {Subject : Type} {premises : List (Premise Subject)}
    (name description : String) (left right : AssumptionPackage premises)
    (unique : (left.members ++ right.members).Nodup) : AssumptionPackage premises where
  name := name
  description := description
  members := left.members ++ right.members
  unique_members := unique
  known := by
    intro member used
    simp only [List.mem_append] at used
    exact used.elim (left.known member) (right.known member)

theorem AssumptionPackage.holds_combine {Subject : Type} {premises : List (Premise Subject)}
    (name description : String) (left right : AssumptionPackage premises)
    (unique : (left.members ++ right.members).Nodup) (subject : Subject) :
    (combine name description left right unique).Holds subject ↔
      left.Holds subject ∧ right.Holds subject := by
  simp only [Holds, combine, List.mem_append]
  constructor
  · intro h
    exact ⟨fun p hp used => h p hp (Or.inl used), fun p hp used => h p hp (Or.inr used)⟩
  · rintro ⟨hl, hr⟩ p hp (used | used)
    · exact hl p hp used
    · exact hr p hp used

theorem Argument.of_package {Subject : Type} {premises : List (Premise Subject)}
    (argument : Argument Subject premises) (package : AssumptionPackage premises)
    (covered : ∀ name ∈ argument.dependencies, name ∈ package.members)
    (subject : Subject) (evidence : package.Holds subject) : argument.conclusion subject :=
  argument.proof subject (fun premise member used => evidence premise member (covered _ used))

structure AssumptionAudit {n : ℕ} (bundle : Bundle n) where
  assurance : Assurance bundle
  packages : List (AssumptionPackage assurance.premises)
  unique_packages : (packages.map AssumptionPackage.name).Nodup

namespace AssumptionAudit
variable {n : ℕ} {bundle : Bundle n} (audit : AssumptionAudit bundle)

def summary : List (String × String × List String) :=
  audit.packages.map (fun package => (package.name, package.description, package.members))

/-- Every advertised package has a model, inherited from the jointly satisfiable
typed premises. This does not assert that a particular environment satisfies it. -/
theorem package_feasible (package : AssumptionPackage audit.assurance.premises) :
    ∃ subject, package.Holds subject := by
  obtain ⟨subject, valid⟩ := audit.assurance.inhabited
  exact ⟨subject, fun premise member _ => valid premise member⟩

/-- Policies and semantic evidence are separate obligations. An allowed assumption
alone cannot be used to derive its truth or the conclusion. -/
theorem permitted_argument (policy : AssumptionPolicy)
    (argument : Argument audit.assurance.Subject audit.assurance.premises)
    (_permitted : policy.Accepts argument.dependencies)
    (subject : audit.assurance.Subject)
    (evidence : ∀ premise ∈ audit.assurance.premises,
      premise.name ∈ argument.dependencies → premise.holds subject) :
    argument.conclusion subject := argument.proof subject evidence
end AssumptionAudit
end Dovetail.Verification
