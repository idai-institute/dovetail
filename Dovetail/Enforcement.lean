import Dovetail.Utility
import Dovetail.Bellman

noncomputable section
namespace Dovetail

/-- All expected benefits/costs must be included. Detection and enforceability are
    substantive premises, not inferred from possession of a deposit. -/
theorem enforcement_gain_bound {Deviation : Type}
    (gross expectedPenalty : Deviation → ℝ) (G p D : ℝ)
    (benefit : ∀ d, gross d ≤ G) (penalty : ∀ d, p * D ≤ expectedPenalty d) :
    ∀ d, gross d - expectedPenalty d ≤ G - p * D := by
  intro d
  linarith [benefit d, penalty d]

theorem enforcement_deters {Deviation : Type}
    (gross expectedPenalty : Deviation → ℝ) (G p D : ℝ) (hp : 0 < p)
    (deposit : G / p ≤ D)
    (benefit : ∀ d, gross d ≤ G) (penalty : ∀ d, p * D ≤ expectedPenalty d) :
    ∀ d, gross d - expectedPenalty d ≤ 0 := by
  intro d
  have paid : G ≤ p * D := by
    have := (div_le_iff₀ hp).mp deposit
    nlinarith
  linarith [enforcement_gain_bound gross expectedPenalty G p D benefit penalty d]

/-- A best-response certificate is attached to a payoff game by an explicit
    representation of every deviation, including controller memory. -/
structure BestResponseCertificate {Player S Action : Type} [Fintype S] [Fintype Action]
    (G : StrategicGame Player) (σ : G.Profile) (i : Player) where
  problem : DecisionProblem S Action
  initial : PMF S
  horizon : ℕ
  represent : G.Strategy i → problem.Policy
  payoff_bound : ∀ d, G.payoff (G.change σ i d) i ≤
    FiniteUtility.expected initial (problem.value (represent d) horizon)
  bound : ℕ → S → ℝ
  terminal : ∀ s, problem.terminal s ≤ bound 0 s
  step : ∀ n s a, problem.reward s a +
    (∑ t, problem.transition s a t * bound n t) ≤ bound (n + 1) s

theorem best_response_equilibrium {Player S Action : Type} [Fintype S] [Fintype Action]
    (G : StrategicGame Player) (σ : G.Profile) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (cert : ∀ i, BestResponseCertificate (S := S) (Action := Action) G σ i)
    (gap : ∀ i, FiniteUtility.expected (cert i).initial ((cert i).bound (cert i).horizon) ≤
      G.payoff σ i + ε) : G.EpsilonNash ε σ := by
  refine ⟨nonnegative, ?_⟩
  intro i d
  apply (cert i).payoff_bound d |>.trans
  apply le_trans _ (gap i)
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left
    ((cert i).problem.bellman_upper (cert i).bound (cert i).terminal (cert i).step
      ((cert i).represent d) (cert i).horizon s) ENNReal.toReal_nonneg
end Dovetail
