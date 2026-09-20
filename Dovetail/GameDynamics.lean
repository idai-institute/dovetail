import Dovetail.GameTheory
import Dovetail.Temporal

/-! Dynamic convergence is a property of an update rule, separate from equilibrium
existence. A natural-valued decreasing potential supplies a bound on strict improving
updates. Stuttering requires its own responsiveness/fairness premise. -/
noncomputable section
namespace Dovetail.StrategicGame
variable {Player : Type} (G : StrategicGame Player)

def Improving (before after : G.Profile) : Prop :=
  ∃ player alternative, after = G.change before player alternative ∧
    G.payoff before player < G.payoff after player

def ImprovementDynamics (trace : Trace G.Profile) : Prop :=
  ∀ time, (G.Nash (trace time) ∧ trace (time + 1) = trace time) ∨
    (¬ G.Nash (trace time) ∧ G.Improving (trace time) (trace (time + 1)))

def ConvergesToNash (trace : Trace G.Profile) : Prop :=
  Temporal.EventuallyAlways G.Nash trace

def DecreasingPotential (potential : G.Profile → ℕ) : Prop :=
  ∀ before after, G.Improving before after → potential after < potential before

theorem equilibrium_persists (trace : Trace G.Profile) (dynamics : G.ImprovementDynamics trace)
    (time : ℕ) (equilibrium : G.Nash (trace time)) :
    ∀ later, time ≤ later → G.Nash (trace later) := by
  intro later after
  induction later, after using Nat.le_induction with
  | base => exact equilibrium
  | succ later _ ih =>
    rcases dynamics later with ⟨_, same⟩ | ⟨notNash, _⟩
    · simpa only [same] using ih
    · exact False.elim (notNash ih)

theorem potential_convergence (potential : G.Profile → ℕ) (decreases : G.DecreasingPotential potential)
    (trace : Trace G.Profile) (dynamics : G.ImprovementDynamics trace) :
    ∃ time ≤ potential (trace 0), ∀ later, time ≤ later → G.Nash (trace later) := by
  obtain ⟨time, bound, equilibrium⟩ := Temporal.rank_termination (rank := potential) (ρ := trace)
    (done := G.Nash) (by
      intro time notNash
      rcases dynamics time with ⟨yes, _⟩ | ⟨_, improvement⟩
      · exact False.elim (notNash yes)
      · exact decreases _ _ improvement)
  exact ⟨time, bound, G.equilibrium_persists trace dynamics time equilibrium⟩

theorem potential_eventual_equilibrium (potential : G.Profile → ℕ)
    (decreases : G.DecreasingPotential potential) (trace : Trace G.Profile)
    (dynamics : G.ImprovementDynamics trace) : G.ConvergesToNash trace := by
  obtain ⟨time, _, stable⟩ := G.potential_convergence potential decreases trace dynamics
  exact ⟨time, stable⟩

/-- A cost-efficiency guarantee for every equilibrium, with existence and
feasibility included to avoid vacuity. The comparator ranges over all feasible profiles. -/
def CostImplementation (equilibrium : G.Profile → Prop) (feasible : Set G.Profile)
    (cost : G.Profile → ℝ) (ratio : ℝ) : Prop :=
  1 ≤ ratio ∧ (∃ profile, equilibrium profile) ∧
  ∀ profile, equilibrium profile → profile ∈ feasible ∧
    ∀ alternative ∈ feasible, cost profile ≤ ratio * cost alternative

/-- A griefing bound compares outsider harm against the deviator's own loss.
External benefits and transfers must already be reflected in the supplied losses. -/
def GriefingBound (deviation : Type) (selfLoss outsiderLoss : deviation → ℝ)
    (factor slack : ℝ) : Prop :=
  0 ≤ factor ∧ 0 ≤ slack ∧ ∀ attack, outsiderLoss attack ≤ factor * selfLoss attack + slack
end Dovetail.StrategicGame
