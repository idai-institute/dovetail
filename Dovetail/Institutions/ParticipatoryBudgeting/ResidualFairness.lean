import Dovetail.Institutions.ParticipatoryBudgeting.ResidualBudget

/-! A direct proof of the repository's original FJR requirement for approval RBG.
The potential compares a cohesive group's residual buying power with its
comparison bundle's remaining cost. No representation or optimization oracle is
assumed. This proves FJR, not the stronger FJR+ property from the source paper. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators

namespace Election
variable {n m : ℕ} (E : Election n m)

theorem utility_insert {P : Projects m} {p : Fin m} (fresh : p ∉ P) (i : Fin n) :
    E.utility i (insert p P) = E.value i p + E.utility i P := Finset.sum_insert fresh

theorem utility_residual_bound (i : Fin n) (T P : Projects m) :
    E.utility i T ≤ E.utility i P + E.utility i (T \ P) := by
  have sub : T ⊆ P ∪ (T \ P) := by
    intro p hp
    by_cases h : p ∈ P
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
  have union : E.utility i (P ∪ (T \ P)) + E.utility i (P ∩ (T \ P)) =
      E.utility i P + E.utility i (T \ P) := Finset.sum_union_inter
  have mono := E.utility_mono i sub
  omega

theorem approval_utility_bound (approval : E.IsApproval) (i : Fin n) (T : Projects m) :
    E.utility i T ≤ m := by
  have bound : E.utility i T ≤ T.card := by
    calc E.utility i T ≤ ∑ p ∈ T, (1 : ℕ) := Finset.sum_le_sum (fun p _ => approval i p)
         _ = T.card := by simp
  exact bound.trans (by simpa using Finset.card_le_univ T)

/-- Removing a newly purchased project from a comparison bundle. -/
theorem residual_sum_insert (f : Fin m → ℚ) (T P : Projects m) (p : Fin m) (fresh : p ∉ P) :
    (∑ q ∈ T \ insert p P, f q) + (if p ∈ T then f p else 0) = ∑ q ∈ T \ P, f q := by
  by_cases member : p ∈ T
  · rw [if_pos member, Finset.sdiff_insert]
    exact Finset.sum_erase_add _ _ (Finset.mem_sdiff.mpr ⟨member, fresh⟩)
  · rw [if_neg member, Finset.sdiff_insert_of_notMem member, add_zero]

def Underrepresented (S : Voters n) (beta : ℕ) (s : ResidualState n m) : Prop :=
  ∀ i ∈ S, E.utility i s.chosen < beta

def potentialTerm (beta : ℕ) (T : Projects m) (s : ResidualState n m) (i : Fin n) : ℚ :=
  s.balance i * E.utility i (T \ s.chosen) / ((beta : ℚ) - E.utility i s.chosen)

def potential (S : Voters n) (T : Projects m) (beta : ℕ) (s : ResidualState n m) : ℚ :=
  ∑ i ∈ S, E.potentialTerm beta T s i

def residualCost (T : Projects m) (s : ResidualState n m) : ℚ :=
  (n : ℚ) * E.expense (T \ s.chosen)

/-- Invariant at level h: higher demands are already represented; every smaller
unrepresented demand retains enough potential to pay its comparison bundle. -/
def ResidualClaim (h : ℕ) (s : ResidualState n m) : Prop :=
  E.ResidualValid s ∧
  (∀ S T beta, E.Cohesive S T beta → beta ≤ h → E.Underrepresented S beta s →
    E.residualCost T s ≤ E.potential S T beta s) ∧
  (∀ S T beta, E.Cohesive S T beta → h < beta → ∃ i ∈ S, beta ≤ E.utility i s.chosen)

theorem residualInitial_claim (approval : E.IsApproval) : E.ResidualClaim m E.residualInitial := by
  refine ⟨E.residualInitial_valid, ?_, ?_⟩
  · intro S T beta cohesive _ under
    obtain ⟨i, hi⟩ := cohesive.1
    have positive : 0 < beta := by simpa [Underrepresented, residualInitial] using under i hi
    have positiveQ : (0 : ℚ) < beta := by exact_mod_cast positive
    have per : ∀ i ∈ S, (E.budget : ℚ) ≤ E.potentialTerm beta T E.residualInitial i := by
      intro j hj
      simp only [potentialTerm, residualInitial, ResidualState.balance_mk, Finset.sdiff_empty, utility_empty,
        Nat.cast_zero, sub_zero]
      apply (le_div_iff₀ positiveQ).mpr
      have score : (beta : ℚ) ≤ E.utility j T := by exact_mod_cast cohesive.2.2 j hj
      exact mul_le_mul_of_nonneg_left score (Nat.cast_nonneg _)
    have total := Finset.sum_le_sum per
    have affordable : (n : ℚ) * E.expense T ≤ (S.card : ℚ) * E.budget := by
      exact_mod_cast cohesive.2.1
    have total' := total
    simp only [residualInitial] at total' ⊢
    simpa [residualCost, residualInitial, potential] using affordable.trans (by simpa using total')
  · intro S T beta cohesive above
    obtain ⟨i, hi⟩ := cohesive.1
    have bound := E.approval_utility_bound approval i T
    have demand := cohesive.2.2 i hi
    omega

/-- Each group member loses at most their charge if the purchased project is in
T; buying outside T cannot decrease their potential. -/
theorem potentialTerm_buy (approval : E.IsApproval) (h beta : ℕ) (T : Projects m)
    (s : ResidualState n m) (p : Fin m) (i : Fin n)
    (valid : E.ResidualValid s) (affordable : E.Affordable h s p) (level : beta ≤ h)
    (demand : beta ≤ E.utility i T) (under : E.utility i (E.buy h s p).chosen < beta) :
    E.potentialTerm beta T s i ≤ E.potentialTerm beta T (E.buy h s p) i +
      (if p ∈ T then E.charges h s p i else 0) := by
  have pay := E.charges_spec h s p valid affordable
  have inc := E.utility_insert affordable.1 i
  have residual := residual_sum_insert (fun q => (E.value i q : ℚ)) T s.chosen p affordable.1
  have rem : (E.utility i (T \ insert p s.chosen) : ℚ) +
      (if p ∈ T then (E.value i p : ℚ) else 0) = E.utility i (T \ s.chosen) := by
    simpa [utility, Nat.cast_sum] using residual
  have before : E.utility i s.chosen < beta :=
    (E.utility_mono i (Finset.subset_insert p s.chosen)).trans_lt under
  by_cases approved : E.value i p = 1
  · have under' : E.utility i s.chosen + 1 < beta := by
      simpa [buy, inc, approved, Nat.add_comm] using under
    have gap : (1 : ℚ) < (beta : ℚ) - E.utility i s.chosen := by
      have cast : (E.utility i s.chosen : ℚ) + 1 < beta := by exact_mod_cast under'
      linarith
    have eligible : E.value i p = 1 ∧ E.utility i s.chosen < h := ⟨approved, before.trans_le level⟩
    have chargeBound := (pay.1 i).2
    rw [capacity, if_pos eligible] at chargeBound
    have den : (0 : ℚ) < (h : ℚ) - E.utility i s.chosen := by
      have cast : (E.utility i s.chosen : ℚ) < h := by exact_mod_cast eligible.2
      linarith
    have charge := (le_div_iff₀ den).mp chargeBound
    have levelQ : (beta : ℚ) ≤ h := by exact_mod_cast level
    have hpay : ((beta : ℚ) - E.utility i s.chosen) * E.charges h s p i ≤ s.balance i := by
      nlinarith [(pay.1 i).1]
    have counts := E.utility_residual_bound i T s.chosen
    have needed : (beta : ℚ) - E.utility i s.chosen ≤ E.utility i (T \ s.chosen) := by
      have cast : (beta : ℚ) ≤ E.utility i s.chosen + (E.utility i (T \ s.chosen) : ℚ) := by
        exact_mod_cast demand.trans counts
      linarith
    have ht : ((beta : ℚ) - E.utility i s.chosen) * (if p ∈ T then 1 else 0) ≤
        E.utility i (T \ s.chosen) := by
      split
      · simpa using needed
      · simp
    have result := residual_potential_step ((beta : ℚ) - E.utility i s.chosen)
      (s.balance i) (E.utility i (T \ s.chosen)) (if p ∈ T then 1 else 0)
      (E.charges h s p i) gap hpay ht
    have rem' : (E.utility i (T \ insert p s.chosen) : ℚ) =
        E.utility i (T \ s.chosen) - (if p ∈ T then 1 else 0) := by
      simp only [approved, Nat.cast_one] at rem
      linarith
    have denom : (beta : ℚ) - (1 + (E.utility i s.chosen : ℚ)) =
        ((beta : ℚ) - E.utility i s.chosen) - 1 := by ring
    simpa [potentialTerm, buy_balance, buy_chosen, inc, approved, Nat.cast_add, rem', denom, ite_mul] using result
  · have zero : E.value i p = 0 := by have bound := approval i p; omega
    have nocharge : E.charges h s p i = 0 := by
      have bound := (pay.1 i).2
      simp [capacity, approved] at bound
      exact le_antisymm bound (pay.1 i).1
    have unchanged : E.utility i (T \ insert p s.chosen) = E.utility i (T \ s.chosen) := by
      simp only [zero, Nat.cast_zero, ite_self, add_zero] at rem
      exact_mod_cast rem
    simp [potentialTerm, buy_balance, buy_chosen, nocharge, inc, zero, unchanged]

theorem residualCost_buy (T : Projects m) (h : ℕ) (s : ResidualState n m) (p : Fin m)
    (fresh : p ∉ s.chosen) :
    E.residualCost T (E.buy h s p) + (if p ∈ T then E.price p else 0) = E.residualCost T s := by
  have result := residual_sum_insert (fun q => (E.cost q : ℚ)) T s.chosen p fresh
  have scaled := congrArg (fun x : ℚ => (n : ℚ) * x) result
  simpa [residualCost, buy, expense, Nat.cast_sum, price, mul_add, mul_ite] using scaled

theorem buy_claim (approval : E.IsApproval) (h : ℕ) (s : ResidualState n m) (p : Fin m)
    (claim : E.ResidualClaim h s) (affordable : E.Affordable h s p) :
    E.ResidualClaim h (E.buy h s p) := by
  refine ⟨E.buy_valid h s p claim.1 affordable, ?_, ?_⟩
  · intro S T beta cohesive level under
    have before : E.Underrepresented S beta s := by
      intro i hi
      exact (E.utility_mono i (Finset.subset_insert p s.chosen)).trans_lt (under i hi)
    have old := claim.2.1 S T beta cohesive level before
    have terms := Finset.sum_le_sum (s := S) (fun i hi =>
      E.potentialTerm_buy approval h beta T s p i claim.1 affordable level
        (cohesive.2.2 i hi) (under i hi))
    have pay := E.charges_spec h s p claim.1 affordable
    have paid : (∑ i ∈ S, E.charges h s p i) ≤ E.price p := by
      rw [← pay.2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (pay.1 i).1)
    have cost := E.residualCost_buy T h s p affordable.1
    by_cases member : p ∈ T
    · simp only [if_pos member, Finset.sum_add_distrib] at terms cost
      change E.potential S T beta s ≤ E.potential S T beta (E.buy h s p) +
        ∑ i ∈ S, E.charges h s p i at terms
      linarith
    · simp only [if_neg member, add_zero] at terms cost
      change E.potential S T beta s ≤ E.potential S T beta (E.buy h s p) at terms
      linarith
  · intro S T beta cohesive above
    obtain ⟨i, hi, good⟩ := claim.2.2 S T beta cohesive above
    exact ⟨i, hi, good.trans (E.utility_mono i (Finset.subset_insert p s.chosen))⟩

/-- Reindex the potential by projects to compare it with executable affordability. -/
theorem potential_as_capacities (approval : E.IsApproval) (S : Voters n) (T : Projects m)
    (beta : ℕ) (s : ResidualState n m) (under : E.Underrepresented S beta s) :
    E.potential S T beta s = ∑ p ∈ T \ s.chosen, ∑ i ∈ S, E.capacity beta s p i := by
  have per : ∀ i ∈ S, E.potentialTerm beta T s i =
      ∑ p ∈ T \ s.chosen, E.capacity beta s p i := by
    intro i hi
    simp only [potentialTerm, utility, Nat.cast_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases approved : E.value i p = 1
    · have low : (∑ q ∈ s.chosen, E.value i q) < beta := under i hi
      simp [capacity, approved, low, utility, div_eq_mul_inv]
    · have zero : E.value i p = 0 := by have bound := approval i p; omega
      simp [capacity, approved, zero]
  simp only [potential, Finset.sum_congr rfl per]
  exact Finset.sum_comm

/-- A completed level represents every cohesive demand at that exact threshold. -/
theorem stopped_represents (approval : E.IsApproval) (h : ℕ) (s : ResidualState n m)
    (claim : E.ResidualClaim h s) (stopped : ∀ p, ¬ E.Affordable h s p)
    (S : Voters n) (T : Projects m) (cohesive : E.Cohesive S T h) :
    ∃ i ∈ S, h ≤ E.utility i s.chosen := by
  by_contra failed
  have under : E.Underrepresented S h s := by
    intro i hi
    exact lt_of_not_ge (fun enough => failed ⟨i, hi, enough⟩)
  have potential := claim.2.1 S T h cohesive (le_refl _) under
  have nonempty : (T \ s.chosen).Nonempty := by
    by_contra empty
    have zero := Finset.not_nonempty_iff_eq_empty.mp empty
    obtain ⟨i, hi⟩ := cohesive.1
    have counts := E.utility_residual_bound i T s.chosen
    have need := cohesive.2.2 i hi
    have low := under i hi
    simp only [zero, utility_empty, add_zero] at counts
    omega
  have per : ∀ p ∈ T \ s.chosen, (∑ i ∈ S, E.capacity h s p i) < E.price p := by
    intro p hp
    have notaffordable : (∑ i, E.capacity h s p i) < E.price p :=
      lt_of_not_ge (fun bound => stopped p ⟨(Finset.mem_sdiff.mp hp).2, bound⟩)
    apply lt_of_le_of_lt ?_ notaffordable
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (E.capacity_bounds h s p claim.1 i).1)
  have strict := Finset.sum_lt_sum_of_nonempty nonempty per
  rw [← E.potential_as_capacities approval S T h s under] at strict
  have cost : (∑ p ∈ T \ s.chosen, E.price p) = E.residualCost T s := by
    simp [price, residualCost, expense, Nat.cast_sum, Finset.mul_sum]
  rw [cost] at strict
  exact (not_lt_of_ge potential) strict

theorem lower_claim (approval : E.IsApproval) (h : ℕ) (s : ResidualState n m)
    (claim : E.ResidualClaim (h + 1) s) (stopped : ∀ p, ¬ E.Affordable (h + 1) s p) :
    E.ResidualClaim h s := by
  refine ⟨claim.1, ?_, ?_⟩
  · intro S T beta cohesive level under
    exact claim.2.1 S T beta cohesive (by omega) under
  · intro S T beta cohesive above
    by_cases equal : beta = h + 1
    · subst beta
      exact E.stopped_represents approval (h + 1) s claim stopped S T cohesive
    · exact claim.2.2 S T beta cohesive (by omega)

theorem residualLevels_claim (approval : E.IsApproval) (h : ℕ) (s : ResidualState n m)
    (claim : E.ResidualClaim h s) : E.ResidualClaim 0 (E.residualLevels h s) := by
  induction h generalizing s with
  | zero => exact claim
  | succ h ih =>
    have level := E.residualLevel_spec (h + 1) m s (by omega) (E.ResidualClaim (h + 1))
      claim (fun s p inv affordable => E.buy_claim approval (h + 1) s p inv affordable)
    exact ih _ (E.lower_claim approval h _ level.1 level.2.2)

/-- The executable approval allocator satisfies exact FJR and feasibility.
Completion is handled separately and can add any affordable projects. -/
theorem residualAllocate_spec (approval : E.IsApproval) (population : 0 < n) :
    E.Feasible E.residualAllocate ∧ E.FJR E.residualAllocate := by
  have final := E.residualLevels_claim approval m E.residualInitial (E.residualInitial_claim approval)
  refine ⟨?_, ?_⟩
  · have nonnegative := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => final.1.1 i)
    have count : (0 : ℚ) < n := by exact_mod_cast population
    have bound : (E.expense E.residualAllocate : ℚ) ≤ E.budget := by
      have account := final.1.2
      change (∑ i, (E.residualLevels m E.residualInitial).balance i) +
        (n : ℚ) * E.expense E.residualAllocate = (n : ℚ) * E.budget at account
      nlinarith
    exact_mod_cast bound
  · intro S T beta cohesive
    by_cases positive : 0 < beta
    · exact final.2.2 S T beta cohesive positive
    · obtain ⟨i, hi⟩ := cohesive.1
      exact ⟨i, hi, by omega⟩

end Election
end Dovetail.Institutions.ParticipatoryBudgeting
