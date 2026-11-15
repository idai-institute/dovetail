import Dovetail.Protocol.Verification

/-! A single execution scope for jointly stated security and incentive properties.
The arena fixes roles, raw actions and observer ports. The operational context fixes
schedulers, utilities and horizon; this record fixes types, coalitions and activation.
These choices belong in the sealed request, before a candidate honest profile. -/
noncomputable section
namespace Dovetail.Verification

structure ThreatContext {n : ℕ} (M : Model n) where
  types : Set M.arena.Types
  types_nonempty : types.Nonempty
  coalitions : Set (Finset (Fin n))
  empty_allowed : ∅ ∈ coalitions
  active : M.arena.Hist → Bool
  idle : (i : Fin n) → M.arena.Action i

namespace ThreatContext
variable {n : ℕ} {M : Model n} (T : ThreatContext M)

def run (C : Finset (Fin n)) {Memory : Type}
    (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory)
    (θ : M.arena.Types) (η : M.arena.Environment) (time : ℕ) :=
  M.arena.runCoalition θ M.honest η attack T.active (fun i => T.idle i.val) time

/-- Complete declared view history, in chronological order. The raw global
history is used to reconstruct each past *local* view, not exposed directly. -/
def transcript (_T : ThreatContext M) (C : Finset (Fin n)) (h : M.arena.Hist) :
    List ((i : (↑C : Set (Fin n))) → M.arena.View i.val) :=
  (List.range (h.2.length + 1)).map fun t =>
    fun i => M.arena.observe i.val (h.1, h.2.drop (h.2.length - t))

def observation (C : Finset (Fin n)) {Memory : Type} (θ : M.arena.Types)
    (w : M.arena.CoalitionWorld Memory) :=
  ((fun i : (↑C : Set (Fin n)) => θ i.val), T.transcript C w.1, w.2)

/-- All supported finite states, for every admitted coalition, memory and code. -/
def StateInvariant (invariant : M.arena.State → Prop) : Prop :=
  ∀ θ ∈ T.types, ∀ η ∈ M.context.environments, ∀ C ∈ T.coalitions,
    ∀ (Memory : Type) (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory),
      ∀ time, ∀ w ∈ (T.run C attack θ η time).support, invariant (History.current w.1)

def Byzantine (property : Finset (Fin n) → Trace M.arena.Hist → Prop) : Prop :=
  ∀ θ ∈ T.types, ∀ η ∈ M.context.environments, ∀ C ∈ T.coalitions,
    ∀ (Memory : Type) (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory),
      ∀ ρ ∈ M.arena.CoalitionExecutions θ M.honest η attack T.active
        (fun i => T.idle i.val), property C (fun t => (ρ t).1)

/-- The release policy supplies «public» equivalence; own inputs are always fixed.
The full declared transcript and retained adversary memory are compared. -/
def BoundedConfidentiality (publicEquivalent : ℕ → M.arena.Types → M.arena.Types → Prop) : Prop :=
  ∀ C ∈ T.coalitions, ∀ (Memory : Type)
    (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory),
    ∀ η ∈ M.context.environments, ∀ time ≤ M.context.horizon,
    ∀ θ ∈ T.types, ∀ θ' ∈ T.types, publicEquivalent time θ θ' →
    (∀ i ∈ C, θ i = θ' i) →
    (T.run C attack θ η time).map (T.observation C θ) =
      (T.run C attack θ' η time).map (T.observation C θ')

/-- Actual deviation payoff bound under an explicitly scheduled context. With
restricted activation this alone is not an equilibrium claim: the ordinary honest
benchmark may use actions that the schedule forbids to the deviator. -/
def ScheduledPayoffBound (ε : ℝ) : Prop :=
  (∀ i, {i} ∈ T.coalitions) ∧ 0 ≤ ε ∧
  ∀ θ ∈ T.types, ∀ η (hη : η ∈ M.context.environments),
    ∀ (i : Fin n) (Memory : Type) (attack : M.arena.CoalitionPolicy {i} Memory),
    ∃ integrable : Summable (fun w =>
      (M.arena.runCoalition θ M.honest η attack T.active
        (fun j => T.idle j.val) M.context.horizon w).toReal * M.context.utility θ w.1 i),
      M.arena.coalitionPayoff θ M.honest η attack T.active
        (fun j => T.idle j.val) M.context.horizon
        (fun h => M.context.utility θ h i) integrable ≤
          (M.context.game θ η hη).payoff M.honest i + ε

/-- The default equilibrium-style claim keeps deviations enabled, as does
`Model.Incentive`. A request cannot disable the deviator while retaining an
enabled honest benchmark. Substrate-level permissions still constrain actions. -/
def Incentive (ε : ℝ) : Prop :=
  T.active = (fun _ => true) ∧ T.ScheduledPayoffBound ε

/-- Restriction does not change the experiment. In particular, a different
activation rule is not merely a smaller set of attackers. -/
structure Restricts (small large : ThreatContext M) : Prop where
  types : small.types ⊆ large.types
  coalitions : small.coalitions ⊆ large.coalitions
  active : small.active = large.active
  idle : small.idle = large.idle

theorem Restricts.stateInvariant {small large : ThreatContext M} (h : small.Restricts large)
    {I : M.arena.State → Prop} (safe : large.StateInvariant I) : small.StateInvariant I := by
  intro θ hθ η hη C hC Memory attack time w hw
  apply safe θ (h.types hθ) η hη C (h.coalitions hC) Memory attack time w
  simpa only [run, h.active, h.idle] using hw

theorem Restricts.bounded_confidentiality {small large : ThreatContext M} (h : small.Restricts large)
    {«public» : ℕ → M.arena.Types → M.arena.Types → Prop}
    (confidential : large.BoundedConfidentiality «public») : small.BoundedConfidentiality «public» := by
  intro C hC Memory attack η hη time ht θ hθ θ' hθ' hp own
  have result := confidential C (h.coalitions hC) Memory attack η hη time ht
    θ (h.types hθ) θ' (h.types hθ') hp own
  have same : ∀ θ, small.observation C (Memory := Memory) θ = large.observation C θ :=
    fun _ => rfl
  simpa only [run, same, h.active, h.idle] using result

theorem incentive_of_memoryNash (enabled : T.active = fun _ => true)
    (singletons : ∀ i, {i} ∈ T.coalitions) {ε : ℝ}
    (h : M.context.MemoryNashOn M.honest T.types T.idle ε) : T.Incentive ε := by
  refine ⟨enabled, singletons, h.1, ?_⟩
  simpa only [enabled] using h.2.2

/-- A nonempty run exists for every chosen code: PMFs supply a supported initial
world and a supported successor. No fairness conclusion follows from existence. -/
theorem executions_nonempty (C : Finset (Fin n)) {Memory : Type}
    (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory)
    (θ : M.arena.Types) (η : M.arena.Environment) :
    (M.arena.CoalitionExecutions θ M.honest η attack T.active
      (fun i => T.idle i.val)).Nonempty := by
  let start := (M.arena.coalitionInitial θ attack).support_nonempty.choose
  let next := fun w => (M.arena.coalitionNext θ M.honest η attack T.active
    (fun i => T.idle i.val) w).support_nonempty.choose
  let path : ℕ → M.arena.CoalitionWorld Memory := fun t => next^[t] start
  refine ⟨path, ?_, ?_⟩
  · exact (M.arena.coalitionInitial θ attack).support_nonempty.choose_spec
  · intro t
    change next^[t + 1] start ∈ _
    rw [Function.iterate_succ_apply']
    exact (M.arena.coalitionNext θ M.honest η attack T.active
      (fun i => T.idle i.val) (next^[t] start)).support_nonempty.choose_spec
end ThreatContext

/-- The requester fixes the entire substrate/context. Only honest code varies.
An existential equality in the specification prevents the candidate from replacing
its interface, observations, utility or environment class with an easier model. -/
structure FixedInterfaceRequest (n : ℕ) where
  arena : Arena n
  context : OperationalContext arena
  substrate : String
  required : arena.Profile → Prop

namespace FixedInterfaceRequest
variable {n : ℕ} (R : FixedInterfaceRequest n)
abbrev model (honest : R.arena.Profile) : Model n :=
  ⟨R.arena, R.context, honest, R.substrate⟩

def specification : Specification n where
  requirements M := [⟨"request/fixed-interface", ∃ honest, M = R.model honest ∧ R.required honest⟩]
  nonempty _ := by simp
  unique_names _ := by simp

theorem certificate (honest : R.arena.Profile) (h : R.required honest) :
    Certificate (R.specification.bundle (R.model honest)) := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨honest, rfl, h⟩
end FixedInterfaceRequest
end Dovetail.Verification
