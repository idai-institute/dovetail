import Dovetail.OperationalContext
import Dovetail.Protocol.Language
import Dovetail.ExpectedTime
import Dovetail.Enforcement

/-! Checked verification bundles. A certificate refers to one model/context and
its exact Lean propositions. Property selection is explicit; no absent property
is reported as proved. Mathematical obligations are provided by the author/agent. -/
noncomputable section
namespace Dovetail.Verification
open scoped ENNReal

structure Model (n : ℕ) where
  arena : Arena n
  context : OperationalContext arena
  honest : arena.Profile
  /-- Human-readable description of the physical substrate being assumed. -/
  substrate : String

namespace Model
variable {n : ℕ} (M : Model n)

/-- Every supported finite execution satisfies the type-indexed history predicate.
Histories retain actions and emitted events as well as states. The quantifiers
cover all participant profiles and every admitted environment. -/
def HistorySafety (good : M.arena.Types → M.arena.Hist → Prop) : Prop :=
  ∀ θ σ η, η ∈ M.context.environments → ∀ t,
    ∀ h ∈ (M.arena.run θ σ η t).support, good θ h

/-- The current-state specialization of history safety. -/
def StateInvariant (invariant : M.arena.State → Prop) : Prop :=
  M.HistorySafety (fun _ h => invariant (History.current h))

/-- Expected execution utility covers the context's declared reservation utility,
for each complete type profile and each allowed environment. -/
def IndividuallyRational : Prop := M.context.IndividuallyRational M.honest

def HonestTrace (property : Trace M.arena.Hist → Prop) : Prop :=
  ∀ θ η, η ∈ M.context.environments → ∀ ρ ∈ M.arena.Executions θ M.honest η, property ρ

def Byzantine (faults : ℕ) (active : M.arena.Hist → Bool)
    (idle : (i : Fin n) → M.arena.Action i)
    (property : Finset (Fin n) → Trace M.arena.Hist → Prop) : Prop :=
  M.context.StatefulByzantineCorrect M.honest faults active idle property

/-- Compares, at each time, the coalition's current view and retained memory.
    Memory changes only on `active` rounds, so the whole view history is covered
    only when `active` holds at every round. `ThreatContext.BoundedConfidentiality`
    compares the complete transcript. -/
def Confidentiality (coalition : Set (Fin n)) (samePublic : M.arena.Types → M.arena.Types → Prop)
    (active : M.arena.Hist → Bool) (idle : (i : coalition) → M.arena.Action i.val) : Prop :=
  M.context.ActiveConfidentiality M.honest coalition samePublic active idle

/-- Release is part of the observer's specified information. A time-limited
    statement must name its horizon, rather than being called unqualified privacy.
    Like `Confidentiality`, this compares a current view plus memory, and covers
    the whole view history only when `active` holds at every round. -/
def ConfidentialUntil (releaseTime : ℕ) (coalition : Set (Fin n))
    (samePublic : M.arena.Types → M.arena.Types → Prop)
    (active : M.arena.Hist → Bool) (idle : (i : coalition) → M.arena.Action i.val) : Prop :=
  ∀ (Memory : Type) (attack : M.arena.CoalitionPolicy coalition Memory),
    ∀ η ∈ M.context.environments, ∀ t < releaseTime, ∀ θ θ', samePublic θ θ' →
    (∀ i : coalition, θ i.val = θ' i.val) →
    (M.arena.runCoalition θ M.honest η attack active idle t).map (M.arena.coalitionView (C := coalition) θ) =
    (M.arena.runCoalition θ' M.honest η attack active idle t).map (M.arena.coalitionView (C := coalition) θ')

/-- Finite-horizon Nash restricted to policies of the declared current view. -/
def ViewIncentive (epsilon : ℝ) : Prop := M.context.RobustNash M.honest epsilon

/-- The default incentive property permits randomized private-memory attacks. -/
def Incentive (idle : (i : Fin n) → M.arena.Action i) (epsilon : ℝ) : Prop :=
  M.context.MemoryNash M.honest idle epsilon

/-- Support-restricted ex-post incentives are weaker than incentives at every type. -/
def SupportedIncentive (idle : (i : Fin n) → M.arena.Action i) (epsilon : ℝ) : Prop :=
  M.context.MemoryNashOn M.honest M.context.prior.support idle epsilon

def FiniteProbability (event : M.arena.Hist → Prop) (time : ℕ) (atLeast : ℝ≥0∞) : Prop :=
  ∀ θ η, η ∈ M.context.environments →
    atLeast ≤ (M.arena.run θ M.honest η time).toOuterMeasure {h | event h}

/-- Only outcomes reachable under the declared dynamics contribute to this bound. -/
def ResourceBound (cost : M.arena.Hist → ℕ) (time bound : ℕ) : Prop :=
  ∀ θ σ η, η ∈ M.context.environments →
    ∀ h ∈ (M.arena.run θ σ η time).support, cost h ≤ bound

theorem historySafety_of_invariant (I : M.arena.Types → M.arena.State → Prop)
    (inv : ∀ θ, M.arena.Invariant θ (I θ)) :
    M.HistorySafety (fun θ h => I θ (History.current h)) := by
  intro θ σ η _ t
  exact M.arena.run_invariant (inv θ) σ η t

theorem stateInvariant_of_invariant (I : M.arena.State → Prop)
    (inv : ∀ θ, M.arena.Invariant θ I) : M.StateInvariant I :=
  M.historySafety_of_invariant (fun _ => I) inv
end Model

/-- A requirement is an exact proposition indexed by the chosen model. The extensible
    shallow specification language is Lean Prop; adapters above anchor common properties
    to the model's real runs and context. The name is for reporting, never proof evidence. -/
structure Requirement {n : ℕ} (M : Model n) where
  name : String
  statement : Prop

/-- An agent supplies a finite list of explicit requirements and its proofs. -/
structure Bundle (n : ℕ) where
  model : Model n
  requirements : List (Requirement model)
  nonempty : requirements ≠ []
  unique_names : (requirements.map Requirement.name).Nodup

/-- A requester selects this family before a candidate model is supplied.
    Sealing its source/dependency closure prevents the proposer from changing the
    requested propositions. Their adequacy still requires semantic review. -/
structure Specification (n : ℕ) where
  requirements : (M : Model n) → List (Requirement M)
  nonempty : ∀ M, requirements M ≠ []
  unique_names : ∀ M, ((requirements M).map Requirement.name).Nodup

abbrev Specification.bundle {n : ℕ} (S : Specification n) (M : Model n) : Bundle n :=
  ⟨M, S.requirements M, S.nonempty M, S.unique_names M⟩

/-- The CLI checks exactly this type, and audits dependencies of its proof. -/
def Certificate {n : ℕ} (B : Bundle n) : Prop :=
  ∀ requirement ∈ B.requirements, requirement.statement

theorem Certificate.get {n : ℕ} {B : Bundle n} (certificate : Certificate B)
    (requirement : Requirement B.model) (listed : requirement ∈ B.requirements) :
    requirement.statement := certificate requirement listed

/-- Adding requirements demands evidence for both original and additional lists. -/
theorem certify_append {n : ℕ} {M : Model n} (left right : List (Requirement M))
    (hl : ∀ r ∈ left, r.statement) (hr : ∀ r ∈ right, r.statement) :
    ∀ r ∈ left ++ right, r.statement := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · exact hl r h
  · exact hr r h
end Dovetail.Verification
