import Dovetail.Mechanisms.MultiUnit.Bundled

/-! A failed route toward removing scalability from the published lower bound.
Normalizing reports by their maximum value, running a truthful mechanism, and
rescaling its payments need not preserve truthfulness. This counterexample has
one unit, so it is NOT a lower bound for the open multi-unit question. -/
noncomputable section
namespace Dovetail.Mechanisms.MultiUnit

/-- Bidder zero faces a fixed half-unit threshold. Bidder one's own report is
ignored. This is DSIC; no welfare or participation claim is made for it. -/
def fixedThreshold : Mechanism 2 1 :=
  fun v => settleBundle 1 ((v 0).value 1) (1 / 2)

theorem fixedThreshold_dsic : DSIC fixedThreshold := by
  intro r i truth alternative
  fin_cases i
  · change utility truth (fixedThreshold (Function.update r 0 alternative)) 0 ≤
      utility truth (fixedThreshold (Function.update r 0 truth)) 0
    simp only [fixedThreshold, Function.update_self, utility_bundle_zero]
    split_ifs <;> norm_num [lastQuantity] at * <;> linarith
  · change utility truth (fixedThreshold (Function.update r 1 alternative)) 1 ≤
      utility truth (fixedThreshold (Function.update r 1 truth)) 1
    simp only [fixedThreshold, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    exact le_rfl

/-- Divide the inputs by their maximum, run the fixed-threshold rule, and
multiply its payments by that maximum. Only bidder zero's normalized value is
needed since the original rule ignores bidder one's report. Lean's division by
zero convention makes the all-zero profile select bidder one with zero payments. -/
def normalizedThreshold : Mechanism 2 1 := fun v =>
  let scale := max ((v 0).value 1) ((v 1).value 1)
  let out := settleBundle 1 (((v 0).value 1) / scale) (1 / 2)
  { out with payment := fun i => scale * out.payment i }

def oneUnitValue (c : ℝ) (nonnegative : 0 ≤ c) : Valuation 1 where
  value q := (q.val : ℝ) * c
  zero := by simp
  monotone := by
    intro a b h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a.val ≤ b.val from h)) nonnegative

def normalizationTruth : Profile 2 1 :=
  ![oneUnitValue 4 (by norm_num), oneUnitValue 2 (by norm_num)]

def normalizationLie : Profile 2 1 :=
  Function.update normalizationTruth 0 (oneUnitValue 2 (by norm_num))

/-- The bidder retains the unit but reduces its payment from two to one. -/
theorem normalization_profitable_lie :
    utility (normalizationTruth 0) (normalizedThreshold normalizationTruth) 0 = 2 ∧
    utility (normalizationTruth 0) (normalizedThreshold normalizationLie) 0 = 3 := by
  norm_num [normalizationTruth, normalizationLie, normalizedThreshold, oneUnitValue,
    utility, settleBundle, splitAllocation, lastQuantity, Function.update_apply]

theorem normalization_not_dsic : ¬ DSIC normalizedThreshold := by
  intro h
  have bound := h normalizationTruth 0 (normalizationTruth 0)
    (oneUnitValue 2 (by norm_num))
  have truthful : Function.update normalizationTruth 0 (normalizationTruth 0) =
      normalizationTruth := Function.update_eq_self _ _
  rw [truthful] at bound
  change utility (normalizationTruth 0) (normalizedThreshold normalizationLie) 0 ≤
    utility (normalizationTruth 0) (normalizedThreshold normalizationTruth) 0 at bound
  rw [normalization_profitable_lie.1, normalization_profitable_lie.2] at bound
  norm_num at bound

end Dovetail.Mechanisms.MultiUnit
