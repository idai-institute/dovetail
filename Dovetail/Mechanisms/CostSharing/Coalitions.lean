import Dovetail.Mechanisms.CostSharing.Core

/-! Coalition resistance in expected utility, including arbitrarily correlated
randomization. A deterministic group-strategyproof theorem alone would not imply
this result. The proof uses the union of all sets served with positive probability.
The sample space may include arbitrary private controller memory and histories. -/
noncomputable section
namespace Dovetail.Mechanisms.CostSharing
open scoped BigOperators
variable {n : ℕ} {X : Type}

theorem expectation_negative (p : PMF X) (u : X → ℝ)
    (integrable : Summable (fun x => (p x).toReal * u x))
    (nonpositive : ∀ x ∈ p.support, u x ≤ 0)
    (witness : ∃ x ∈ p.support, u x < 0) :
    Probability.expectation p u integrable < 0 := by
  obtain ⟨x, possible, negative⟩ := witness
  have positive : 0 < (p x).toReal :=
    ENNReal.toReal_pos (PMF.mem_support_iff p x |>.mp possible) (p.apply_ne_top x)
  have strict : (p x).toReal * u x < (0 : ℝ) := mul_neg_of_pos_of_neg positive negative
  have upper : ∀ y, (p y).toReal * u y ≤ (0 : ℝ) := by
    intro y
    by_cases zero : p y = 0
    · simp [zero]
    · exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (nonpositive y ((PMF.mem_support_iff p y).mpr zero))
  simpa [Probability.expectation] using
    Summable.tsum_lt_tsum upper strict integrable (summable_zero : Summable (fun _ : X => (0 : ℝ)))

namespace Rule
variable (R : Rule n)

def supportUnion (_rule : Rule n) (p : PMF X) (served : X → Participants n) : Participants n := by
  classical
  exact Finset.univ.filter (fun i => ∃ x ∈ p.support, i ∈ served x)

theorem mem_supportUnion (p : PMF X) (served : X → Participants n) (i : Fin n) :
    i ∈ R.supportUnion p served ↔ ∃ x ∈ p.support, i ∈ served x := by
  classical
  simp [supportUnion]

theorem subset_supportUnion (p : PMF X) (served : X → Participants n)
    (x : X) (possible : x ∈ p.support) : served x ⊆ R.supportUnion p served := by
  intro i member
  exact (R.mem_supportUnion p served i).mpr ⟨x, possible, member⟩

/-- Arbitrary fixed-type correlated lotteries cannot make every colluder weakly
better off and one strictly better off. Outsiders' affordable admission is the
only hypothesis about execution; no coalition incentive property is assumed. -/
theorem expected_group_strategyproof (v : Values n) (C : Set (Fin n))
    (p : PMF X) (served : X → Participants n)
    (outsiders : ∀ x ∈ p.support, ∀ i ∈ served x, i ∉ C → R.share (served x) i ≤ v i)
    (integrable : ∀ i, Summable (fun x => (p x).toReal * (R.utility v (served x) i : ℝ)))
    (no_harm : ∀ i ∈ C, (R.utility v (R.choose v) i : ℝ) ≤
      Probability.expectation p (fun x => (R.utility v (served x) i : ℝ)) (integrable i)) :
    ∀ i ∈ C, Probability.expectation p (fun x => (R.utility v (served x) i : ℝ)) (integrable i) =
      (R.utility v (R.choose v) i : ℝ) := by
  have affordable : R.Affordable v (R.supportUnion p served) := by
    intro i member
    obtain ⟨x, possible, contains⟩ := (R.mem_supportUnion p served i).mp member
    by_cases colluder : i ∈ C
    · by_contra not_affordable
      have underbid : v i < R.share (R.supportUnion p served) i := lt_of_not_ge not_affordable
      have negative : ∀ y ∈ p.support, i ∈ served y → R.utility v (served y) i < 0 := by
        intro y hy hi
        have price := R.cross (served y) (R.supportUnion p served)
          (R.subset_supportUnion p served y hy) i hi
        simp only [utility, if_pos hi, sub_neg]
        exact underbid.trans_le price
      have nonpositive : ∀ y ∈ p.support, (R.utility v (served y) i : ℝ) ≤ 0 := by
        intro y hy
        by_cases hi : i ∈ served y
        · exact le_of_lt (Rat.cast_lt_zero.mpr (negative y hy hi))
        · simp [utility, hi]
      have strict := expectation_negative p _ (integrable i) nonpositive
        ⟨x, possible, Rat.cast_lt_zero.mpr (negative x possible contains)⟩
      have nonneg : (0 : ℝ) ≤ (R.utility v (R.choose v) i : ℝ) :=
        Rat.cast_nonneg.mpr (R.individually_rational v i)
      linarith [no_harm i colluder]
    · exact (R.cross (served x) (R.supportUnion p served)
        (R.subset_supportUnion p served x possible) i contains).trans
        (outsiders x possible i contains colluder)
  have inside := R.greatest v _ affordable
  intro i colluder
  apply le_antisymm _ (no_harm i colluder)
  apply Probability.expectation_upper
  intro x possible
  exact Rat.cast_le.mpr (R.subset_utility v (served x)
    ((R.subset_supportUnion p served x possible).trans inside) i)

end Rule
end Dovetail.Mechanisms.CostSharing
