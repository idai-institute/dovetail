import Dovetail.Mechanisms.CostSharing.Core

/-! Organizations request public, overlapping bundles of shared infrastructure.
Each resource has a fixed nonnegative activation cost. Its cost is shared equally
among the served organizations needing it. Private information is the value of
receiving the complete requested bundle, not the publicly committed bundle itself. -/
namespace Dovetail.Mechanisms.CostSharing
open scoped BigOperators
variable {n m : ℕ}

structure Resources (n m : ℕ) where
  needs : Fin n → Fin m → Bool
  cost : Fin m → ℚ
  nonnegative : ∀ r, 0 ≤ cost r

namespace Resources
variable (D : Resources n m)

def users (S : Participants n) (r : Fin m) : Participants n :=
  S.filter (fun i => D.needs i r)

def share (S : Participants n) (i : Fin n) : ℚ :=
  ∑ r, if D.needs i r then D.cost r / (D.users S r).card else 0

def totalCost (S : Participants n) : ℚ :=
  ∑ r, if (D.users S r).Nonempty then D.cost r else 0

theorem share_nonnegative (S : Participants n) (i : Fin n) : 0 ≤ D.share S i := by
  apply Finset.sum_nonneg
  intro r _
  split
  · exact div_nonneg (D.nonnegative r) (Nat.cast_nonneg _)
  · exact le_rfl

theorem users_mono (S T : Participants n) (inside : S ⊆ T) (r : Fin m) :
    D.users S r ⊆ D.users T r := Finset.filter_subset_filter _ inside

theorem share_cross (S T : Participants n) (inside : S ⊆ T) (i : Fin n) (member : i ∈ S) :
    D.share T i ≤ D.share S i := by
  apply Finset.sum_le_sum
  intro r _
  by_cases needed : D.needs i r = true
  · simp only [needed, ↓reduceIte]
    have present : i ∈ D.users S r := Finset.mem_filter.mpr ⟨member, needed⟩
    have positive : (0 : ℚ) < (D.users S r).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, present⟩
    have count : ((D.users S r).card : ℚ) ≤ (D.users T r).card := by
      exact_mod_cast Finset.card_le_card (D.users_mono S T inside r)
    exact div_le_div_of_nonneg_left (D.nonnegative r) positive count
  · simp [needed]

def rule : Rule n := ⟨D.share, D.share_nonnegative, D.share_cross⟩

theorem resource_paid (S : Participants n) (r : Fin m) :
    (∑ i ∈ S, if D.needs i r then D.cost r / (D.users S r).card else 0) =
      if (D.users S r).Nonempty then D.cost r else 0 := by
  rw [← Finset.sum_filter]
  change (∑ _i ∈ D.users S r, D.cost r / (D.users S r).card) = _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases present : (D.users S r).Nonempty
  · rw [if_pos present]
    have nonzero : ((D.users S r).card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr present)
    field_simp
  · have empty : D.users S r = ∅ := Finset.not_nonempty_iff_eq_empty.mp present
    simp [present, empty]

/-- Exact budget balance for EVERY served set, independent of the reports. -/
theorem budget_balance (S : Participants n) :
    (∑ i ∈ S, D.share S i) = D.totalCost S := by
  unfold share totalCost
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => D.resource_paid S r)

/-- Payments cover exactly the total cost of the resources the served group uses. -/
theorem payment_balance (S : Participants n) :
    (∑ i, D.rule.payment S i) = D.totalCost S := by
  simpa [Rule.payment, ← Finset.sum_filter, rule] using D.budget_balance S

theorem empty_cost : D.totalCost ∅ = 0 := by simp [totalCost, users]

/-- A served coalition never pays more than activating its resources alone.
This is a separate secession guarantee, allowing internal monetary transfers. -/
theorem coalition_cost_bound (S T : Participants n) (inside : T ⊆ S) :
    (∑ i ∈ T, D.share S i) ≤ D.totalCost T := by
  calc
    _ ≤ ∑ i ∈ T, D.share T i :=
      Finset.sum_le_sum (fun i member => D.share_cross T S inside i member)
    _ = _ := D.budget_balance T

theorem secession_resistance (v : Values n) (S T : Participants n) (inside : T ⊆ S) :
    (∑ i ∈ T, v i) - D.totalCost T ≤ ∑ i ∈ T, D.rule.utility v S i := by
  have payments := D.coalition_cost_bound S T inside
  have utilities : (∑ i ∈ T, D.rule.utility v S i) =
      (∑ i ∈ T, v i) - ∑ i ∈ T, D.share S i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i member
    simp [Rule.utility, inside member, rule]
  rw [utilities]
  linarith

end Resources
end Dovetail.Mechanisms.CostSharing
