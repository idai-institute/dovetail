import Dovetail.Privacy.PrivateSelection.Weighted

/-! Exponential selection, with a complete event-based pure-DP proof and an
accuracy tail bound. The candidate universe is public and fixed; scores may be
arbitrary real-valued functions of a private database. -/
noncomputable section
namespace Dovetail.Privacy.PrivateSelection
open scoped BigOperators ENNReal
variable {Input O : Type} [Fintype O] [Nonempty O]

def weights (score : Input → O → ℝ) (scale : ℝ) (input : Input) (o : O) : ℝ :=
  Real.exp (scale * score input o)

def release (score : Input → O → ℝ) (scale : ℝ) (input : Input) : PMF O :=
  Weighted.law (weights score scale input) (fun _ => Real.exp_pos _)

def Sensitive (adjacent : Input → Input → Prop) (score : Input → O → ℝ) (delta : ℝ) : Prop :=
  ∀ x y, adjacent x y → ∀ o, |score x o - score y o| ≤ delta

omit [Fintype O] [Nonempty O] in
theorem weight_bound (score : Input → O → ℝ) (scale delta : ℝ) (hs : 0 ≤ scale)
    (x y : Input) (near : ∀ o, |score x o - score y o| ≤ delta) (o : O) :
    weights score scale x o ≤ Real.exp (scale * delta) * weights score scale y o := by
  rw [weights, weights, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (near o)).2 hs
  linarith

theorem differential_privacy (adjacent : Input → Input → Prop) (score : Input → O → ℝ)
    (scale delta : ℝ) (hs : 0 ≤ scale) (hd : 0 ≤ delta)
    (sensitive : Sensitive adjacent score delta) :
    Properties.DifferentialPrivacy (2 * scale * delta) 0 adjacent (release score scale) := by
  classical
  refine ⟨by positivity, ?_⟩
  intro x y near event
  have forward := weight_bound score scale delta hs x y (sensitive x y near)
  have reverse := weight_bound score scale delta hs y x (fun o => by
    simpa [abs_sub_comm] using sensitive x y near o)
  have atoms := Weighted.ratio_bound (weights score scale x) (weights score scale y)
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) (Real.exp (scale * delta))
    (Real.exp_nonneg _) forward reverse
  have exponent : Real.exp (scale * delta) * Real.exp (scale * delta) = Real.exp (2 * scale * delta) := by
    rw [← Real.exp_add]; congr 1; ring
  have bound := Sampling.event_bound atoms event
  simpa only [release, exponent, add_zero] using bound

/-- Compare with any reference candidate. In particular choosing an optimum
bounds the probability of losing at least `gap` score units. -/
theorem accuracy_atom (score : Input → O → ℝ) (scale : ℝ) (hs : 0 ≤ scale)
    (input : Input) (reference o : O) (gap : ℝ)
    (bad : score input o ≤ score input reference - gap) :
    release score scale input o ≤ ENNReal.ofReal (Real.exp (-scale * gap)) := by
  apply Weighted.atom_bound _ _ reference o
  simp only [weights, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left bad hs
  linarith

theorem accuracy (score : Input → O → ℝ) (scale : ℝ) (hs : 0 ≤ scale)
    (input : Input) (reference : O) (gap : ℝ) :
    (release score scale input).toOuterMeasure {o | score input o ≤ score input reference - gap} ≤
      (Fintype.card O : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-scale * gap)) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  calc
    ∑ o, Set.indicator {o | score input o ≤ score input reference - gap} (release score scale input) o ≤
        ∑ _o : O, ENNReal.ofReal (Real.exp (-scale * gap)) := by
      apply Finset.sum_le_sum
      intro o _
      by_cases bad : score input o ≤ score input reference - gap
      · simpa [bad] using accuracy_atom score scale hs input reference o gap bad
      · simp [bad]
    _ = _ := by simp
end Dovetail.Privacy.PrivateSelection
