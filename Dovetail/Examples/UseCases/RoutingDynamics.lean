import Dovetail.GameDynamics
import Dovetail.Examples.UseCases.CongestionRouting
namespace Dovetail.Examples.UseCases.CongestionRouting
noncomputable abbrev routeGame : StrategicGame Player where
  Strategy _ := Bool
  payoff routes i := -(cost true routes i : ℝ)
def potential (routes : Routes) : ℕ := (countA routes)^2 + 3 * (3 - countA routes)
theorem potential_decreases : routeGame.DecreasingPotential potential := by
  intro before after improved
  obtain ⟨i, alternative, rfl, profitable⟩ := improved
  have update : routeGame.change before i alternative = Function.update before i alternative := by
    funext j
    by_cases equal : j = i
    · subst j; simp [StrategicGame.change]
    · simp [StrategicGame.change, Function.update, equal, routeGame]
  rw [update] at profitable ⊢
  have lower : cost true (Function.update before i alternative) i < cost true before i := by
    change -(cost true before i : ℝ) < -(cost true (Function.update before i alternative) i : ℝ) at profitable
    exact_mod_cast (neg_lt_neg_iff.mp profitable)
  have finite : ∀ (routes : Routes) (i : Player) (alternative : Bool),
      cost true (Function.update routes i alternative) i < cost true routes i →
      potential (Function.update routes i alternative) < potential routes := by decide +kernel
  exact finite before i alternative lower

theorem every_improving_schedule_converges (trace : Trace routeGame.Profile)
    (dynamics : routeGame.ImprovementDynamics trace) :
    ∃ time ≤ potential (trace 0), ∀ later, time ≤ later → routeGame.Nash (trace later) :=
  routeGame.potential_convergence potential potential_decreases trace dynamics

noncomputable def dynamicExtra : List (Verification.Requirement bundle.model) := [
  ⟨"dynamics/strict-improvement-decreases-potential", routeGame.DecreasingPotential potential⟩,
  ⟨"dynamics/every-improving-schedule-converges", ∀ trace : Trace routeGame.Profile,
    routeGame.ImprovementDynamics trace →
      ∃ time ≤ potential (trace 0), ∀ later, time ≤ later → routeGame.Nash (trace later)⟩]
noncomputable abbrev dynamicBundle : Verification.Bundle 3 :=
  ⟨bundle.model, bundle.requirements ++ dynamicExtra, by simp [dynamicExtra], by decide⟩
theorem dynamicCertificate : Verification.Certificate dynamicBundle := by
  intro requirement member
  change requirement ∈ bundle.requirements ++ dynamicExtra at member
  rcases List.mem_append.mp member with old | added
  · exact certificate requirement old
  · simp only [dynamicExtra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at added
    rcases added with rfl | rfl
    · exact potential_decreases
    · exact every_improving_schedule_converges
end Dovetail.Examples.UseCases.CongestionRouting
