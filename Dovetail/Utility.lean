import Dovetail.Probability
import Dovetail.Refinement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace Dovetail
open scoped BigOperators

namespace FiniteUtility
variable {X : Type} [Fintype X]

def expected (p : PMF X) (u : X → ℝ) : ℝ := ∑ x, (p x).toReal * u x

theorem weights_sum (p : PMF X) : ∑ x, (p x).toReal = 1 := by
  rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toReal_eq (fun x => p.apply_ne_top x),
    p.tsum_coe]
  norm_num

theorem upper (p : PMF X) (u : X → ℝ) (bound : ℝ) (h : ∀ x, u x ≤ bound) :
    expected p u ≤ bound := by
  calc
    expected p u ≤ ∑ x, (p x).toReal * bound :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg)
    _ = bound := by rw [← Finset.sum_mul, weights_sum, one_mul]

def l1 (p q : PMF X) : ℝ := ∑ x, |(p x).toReal - (q x).toReal|

/-- Distributional closeness transfers to utilities only with a utility bound.
    This uses L1 distance (twice total variation), so no factor of two is hidden. -/
theorem error (p q : PMF X) (u : X → ℝ) (bound : ℝ) (h : ∀ x, |u x| ≤ bound) :
    |expected p u - expected q u| ≤ bound * l1 p q := by
  have he : expected p u - expected q u = ∑ x, ((p x).toReal - (q x).toReal) * u x := by
    simp [expected, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  calc
    |∑ x, ((p x).toReal - (q x).toReal) * u x| ≤
        ∑ x, |((p x).toReal - (q x).toReal) * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |(p x).toReal - (q x).toReal| * bound := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
    _ = bound * l1 p q := by rw [← Finset.sum_mul]; exact mul_comm _ _

theorem expectation_bridge (p : PMF X) (u : X → ℝ) :
    expected p u = Probability.expectation p u (hasSum_fintype _).summable := by
  simp [expected, Probability.expectation, tsum_fintype]
end FiniteUtility

/-- Pure-deviation inequalities cover arbitrary randomized unilateral deviations
    in a finite strategic game, because expected utility is linear in the mixture. -/
theorem StrategicGame.nash_randomized_deviation {Player : Type} (G : StrategicGame Player)
    {σ : G.Profile} (h : G.Nash σ) (i : Player) [Fintype (G.Strategy i)]
    (p : PMF (G.Strategy i)) :
    FiniteUtility.expected p (fun d => G.payoff (G.change σ i d) i) ≤ G.payoff σ i :=
  FiniteUtility.upper p _ _ (h i)

namespace CoalitionModel
variable {Player : Type} {G : StrategicGame Player} (M : CoalitionModel G)
def EpsilonNoMemberGain (k : ℕ) (ε : ℝ) (σ : G.Profile) : Prop :=
  0 ≤ ε ∧ ∀ C, C.card ≤ k → ∀ d : M.Deviation C, ∀ i ∈ C,
    M.payoff σ C d i ≤ G.payoff σ i + ε

theorem approximate_transferable {k : ℕ} {ε : ℝ} {σ : G.Profile}
    (h : M.EpsilonNoMemberGain k ε σ) (C : Finset Player) (hC : C.card ≤ k) (d : M.Deviation C) :
    (∑ i ∈ C, M.payoff σ C d i) ≤ (∑ i ∈ C, G.payoff σ i) + C.card * ε := by
  calc
    _ ≤ ∑ i ∈ C, (G.payoff σ i + ε) := Finset.sum_le_sum (fun i hi => h.2 C hC d i hi)
    _ = _ := by simp [Finset.sum_add_distrib]
end CoalitionModel

/-- Every concrete joint attack, including aliases and correlated actions, needs
    an abstract representative. The error here is per economic principal. -/
structure CoalitionRefinement {Player : Type} {C A : StrategicGame Player}
    (MC : CoalitionModel C) (MA : CoalitionModel A) (c : C.Profile) (a : A.Profile)
    (deviationError honestError : ℝ) where
  deviationError_nonneg : 0 ≤ deviationError
  honestError_nonneg : 0 ≤ honestError
  represent : (members : Finset Player) → MC.Deviation members → MA.Deviation members
  deviation_bound : ∀ members d i, i ∈ members →
    MC.payoff c members d i ≤ MA.payoff a members (represent members d) i + deviationError
  honest_bound : ∀ i, A.payoff a i ≤ C.payoff c i + honestError

theorem CoalitionRefinement.transport {Player : Type} {C A : StrategicGame Player}
    {MC : CoalitionModel C} {MA : CoalitionModel A} {c : C.Profile} {a : A.Profile}
    {δD δH ε : ℝ} {k : ℕ} (sim : CoalitionRefinement MC MA c a δD δH)
    (h : MA.EpsilonNoMemberGain k ε a) : MC.EpsilonNoMemberGain k (ε + δD + δH) c := by
  constructor
  · linarith [h.1, sim.deviationError_nonneg, sim.honestError_nonneg]
  · intro members hm d i hi
    have hd := sim.deviation_bound members d i hi
    have ha := h.2 members hm (sim.represent members d) i hi
    have hh := sim.honest_bound i
    linarith
end Dovetail
