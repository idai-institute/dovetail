import Dovetail.GameTheory
import Dovetail.Mechanisms.Sealed

/-! Participation compares recommended utility with a specified available
non-participation action at the same opponents' profile. Fixed reservation
utility and zero-normalized IR remain valid, distinct specializations. -/
noncomputable section
namespace Dovetail.StrategicGame
variable {Player : Type} (G : StrategicGame Player)

/-- The action can depend on the evaluated profile; an information-constrained
application must supply a realizable policy rather than an omniscient choice. -/
def Participation (alternative : G.Profile → (i : Player) → G.Strategy i)
    (σ : G.Profile) : Prop :=
  ∀ i, G.payoff (G.change σ i (alternative σ i)) i ≤ G.payoff σ i

def OpportunityIR (outside : G.Profile → Player → ℝ) (σ : G.Profile) : Prop :=
  G.IndividuallyRational (outside σ) σ

theorem nash_participation {σ : G.Profile} (h : G.Nash σ)
    (alternative : G.Profile → (i : Player) → G.Strategy i) :
    G.Participation alternative σ := fun i => h i _

theorem participation_opportunityIR {σ : G.Profile}
    (alternative : G.Profile → (i : Player) → G.Strategy i)
    (h : G.Participation alternative σ) (outside : G.Profile → Player → ℝ)
    (realized : ∀ i, outside σ i ≤ G.payoff (G.change σ i (alternative σ i)) i) :
    G.OpportunityIR outside σ := fun i => (realized i).trans (h i)
end Dovetail.StrategicGame

namespace Dovetail.Mechanisms.Sealed
variable {n : ℕ} (M : Sealed n)

/-- Ex-post participation relative to the actual missing-report/abstention
outcome. Unlike zero-normalized IR, this also covers subsidies to abstainers. -/
def AbstentionIR : Prop := ∀ values i,
  M.reportUtility values (Function.update (M.honestReports values) i none) i ≤
    M.reportUtility values (M.honestReports values) i

theorem dominant_abstentionIR (h : M.Dominant) : M.AbstentionIR := by
  intro values i
  simpa [Function.update_eq_self] using h values (M.honestReports values) i none

theorem abstentionIR_of_zero (h : M.IndividuallyRational)
    (zero : ∀ values i,
      M.reportUtility values (Function.update (M.honestReports values) i none) i = 0) :
    M.AbstentionIR := by
  intro values i
  rw [zero]
  exact h values i
end Dovetail.Mechanisms.Sealed
