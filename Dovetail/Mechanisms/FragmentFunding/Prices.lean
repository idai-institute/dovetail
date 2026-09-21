import Dovetail.Mechanisms.CostSharing.Resources

/-! Funding complementary public workloads using a per-resource discount capped
at two identities. The scalar rule is known; alias aggregation is developed in
`Aliases`. Costs and all arithmetic are exact rationals. -/
namespace Dovetail.Mechanisms.FragmentFunding
open scoped BigOperators
open CostSharing
variable {n m : ℕ}

def rate (cost : ℚ) (users : ℕ) : ℚ := if users < 2 then cost else cost / 2

theorem rate_nonnegative (c : ℚ) (hc : 0 ≤ c) (k : ℕ) : 0 ≤ rate c k := by
  unfold rate
  split <;> positivity

theorem rate_lower (c : ℚ) (hc : 0 ≤ c) (k : ℕ) : c / 2 ≤ rate c k := by
  unfold rate
  split <;> linarith

theorem rate_positive (c : ℚ) (hc : 0 < c) (k : ℕ) : 0 < rate c k := by
  unfold rate
  split <;> positivity

theorem rate_antitone (c : ℚ) (hc : 0 ≤ c) {j k : ℕ} (h : j ≤ k) :
    rate c k ≤ rate c j := by
  unfold rate
  split <;> split <;> (try omega) <;> linarith

theorem rate_covers (c : ℚ) (hc : 0 ≤ c) (k : ℕ) (hk : 0 < k) :
    c ≤ (k : ℚ) * rate c k := by
  unfold rate
  split
  · have : k = 1 := by omega
    subst k
    simp
  · have : (2 : ℚ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith

def share (D : Resources n m) (S : Participants n) (i : Fin n) : ℚ :=
  ∑ r, if D.needs i r then rate (D.cost r) (D.users S r).card else 0

theorem share_nonnegative (D : Resources n m) (S : Participants n) (i : Fin n) :
    0 ≤ share D S i := by
  apply Finset.sum_nonneg
  intro r _
  split
  · exact rate_nonnegative _ (D.nonnegative r) _
  · exact le_rfl

theorem share_cross (D : Resources n m) (S T : Participants n) (inside : S ⊆ T)
    (i : Fin n) (_member : i ∈ S) : share D T i ≤ share D S i := by
  apply Finset.sum_le_sum
  intro r _
  split
  · exact rate_antitone _ (D.nonnegative r)
      (Finset.card_le_card (D.users_mono S T inside r))
  · exact le_rfl

def rule (D : Resources n m) : Rule n :=
  ⟨share D, share_nonnegative D, share_cross D⟩

theorem resource_revenue (D : Resources n m) (S : Participants n) (r : Fin m) :
    (∑ i ∈ S, if D.needs i r then rate (D.cost r) (D.users S r).card else 0) =
      (D.users S r).card * rate (D.cost r) (D.users S r).card := by
  rw [← Finset.sum_filter]
  change (∑ _i ∈ D.users S r, rate (D.cost r) (D.users S r).card) = _
  simp [nsmul_eq_mul]

theorem no_deficit (D : Resources n m) (S : Participants n) :
    D.totalCost S ≤ ∑ i ∈ S, share D S i := by
  unfold share Resources.totalCost
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  rw [resource_revenue]
  split
  · next used => exact rate_covers _ (D.nonnegative r) _ (Finset.card_pos.mpr used)
  · exact mul_nonneg (Nat.cast_nonneg _) (rate_nonnegative _ (D.nonnegative r) _)

theorem payment_no_deficit (D : Resources n m) (S : Participants n) :
    D.totalCost S ≤ ∑ i, (rule D).payment S i := by
  simpa [Rule.payment, ← Finset.sum_filter, rule] using no_deficit D S

end Dovetail.Mechanisms.FragmentFunding
