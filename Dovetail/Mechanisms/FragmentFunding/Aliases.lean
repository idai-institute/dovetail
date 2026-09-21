import Dovetail.Mechanisms.FragmentFunding.Prices

/-! An arbitrary finite alias population, independently sized from the real
population. Ownership is a specification variable, never an input to pricing.
Incomplete delivery has zero gross value but still incurs all alias payments.
The aggregation theorem requires demands to be fragments of the public workload;
it does not assume that the mechanism can authenticate real-world identities. -/
namespace Dovetail.Mechanisms.FragmentFunding
open scoped BigOperators
open CostSharing
variable {n m k : ℕ}

structure Aliases (D : Resources n m) (k : ℕ) where
  owner : Fin k → Fin n
  needs : Fin k → Fin m → Bool
  fragment : ∀ a r, needs a r = true → D.needs (owner a) r = true

namespace Aliases
variable {D : Resources n m} (A : Aliases D k)

def resources : Resources k m := ⟨A.needs, D.cost, D.nonnegative⟩

def owned (T : Participants k) (i : Fin n) : Participants k :=
  T.filter (fun a => A.owner a = i)

def uses (T : Participants k) (i : Fin n) (r : Fin m) : Participants k :=
  (A.owned T i).filter (fun a => A.needs a r)

def Complete (T : Participants k) (i : Fin n) : Prop :=
  ∀ r, D.needs i r = true → (A.uses T i r).Nonempty

instance completeDecidable (T : Participants k) (i : Fin n) :
    Decidable (A.Complete T i) := inferInstanceAs (Decidable (∀ r, _))

def completed (T : Participants k) : Participants n :=
  (T.image A.owner).filter (A.Complete T)

def charge (T : Participants k) (i : Fin n) : ℚ :=
  ∑ a ∈ A.owned T i, share A.resources T a

def utility (v : Values n) (T : Participants k) (i : Fin n) : ℚ :=
  (if i ∈ A.completed T then v i else 0) - A.charge T i

def resourceCharge (T : Participants k) (i : Fin n) (r : Fin m) : ℚ :=
  (A.uses T i r).card * rate (D.cost r) (A.resources.users T r).card

theorem charge_nonnegative (T : Participants k) (i : Fin n) : 0 ≤ A.charge T i :=
  Finset.sum_nonneg (fun a _ => share_nonnegative A.resources T a)

theorem resourceCharge_nonnegative (T : Participants k) (i : Fin n) (r : Fin m) :
    0 ≤ A.resourceCharge T i r :=
  mul_nonneg (Nat.cast_nonneg _) (rate_nonnegative _ (D.nonnegative r) _)

theorem charge_sum (T : Participants k) (i : Fin n) :
    A.charge T i = ∑ r, A.resourceCharge T i r := by
  unfold charge share
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_filter]
  change (∑ _a ∈ A.uses T i r, rate (D.cost r) (A.resources.users T r).card) = _
  simp [resourceCharge, nsmul_eq_mul]

theorem resourceCharge_le (T : Participants k) (i : Fin n) (r : Fin m) :
    A.resourceCharge T i r ≤ A.charge T i := by
  rw [A.charge_sum]
  exact Finset.single_le_sum (fun r _ => A.resourceCharge_nonnegative T i r)
    (Finset.mem_univ r)

theorem mem_uses (T : Participants k) (i : Fin n) (r : Fin m) (a : Fin k) :
    a ∈ A.uses T i r ↔ a ∈ T ∧ A.owner a = i ∧ A.needs a r = true := by
  simp [uses, owned, and_assoc]

theorem positive_charge_of_use (T : Participants k) (r : Fin m) (a : Fin k)
    (member : a ∈ T) (needed : A.needs a r = true) (positive : 0 < D.cost r) :
    0 < A.charge T (A.owner a) := by
  have hc : (0 : ℚ) < (A.uses T (A.owner a) r).card := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨a, (A.mem_uses T _ r a).mpr ⟨member, rfl, needed⟩⟩
  exact (mul_pos hc (rate_positive _ positive _)).trans_le (A.resourceCharge_le T _ r)

/-- A no-loss incomplete owner cannot subsidize a positive-cost resource. -/
theorem productive (T : Participants k)
    (no_waste : ∀ i, i ∉ A.completed T → A.charge T i = 0)
    (a : Fin k) (member : a ∈ T) (r : Fin m)
    (needed : A.needs a r = true) (positive : 0 < D.cost r) :
    A.owner a ∈ A.completed T := by
  by_contra missing
  have hp := A.positive_charge_of_use T r a member needed positive
  rw [no_waste _ missing] at hp
  exact lt_irrefl _ hp

theorem singleton_resource_uses (T : Participants k)
    (no_waste : ∀ i, i ∉ A.completed T → A.charge T i = 0)
    (i : Fin n) (member : i ∈ A.completed T) (r : Fin m)
    (needed : D.needs i r = true) (positive : 0 < D.cost r)
    (single : (D.users (A.completed T) r).card < 2) :
    A.uses T i r = A.resources.users T r := by
  apply Finset.ext
  intro a
  constructor
  · intro ha
    obtain ⟨ha, _, hr⟩ := (A.mem_uses T i r a).mp ha
    exact Finset.mem_filter.mpr ⟨ha, hr⟩
  · intro ha
    obtain ⟨ha, hr⟩ := Finset.mem_filter.mp ha
    have present : A.owner a ∈ D.users (A.completed T) r :=
      Finset.mem_filter.mpr ⟨A.productive T no_waste a ha r hr positive, A.fragment a r hr⟩
    have hi : i ∈ D.users (A.completed T) r := Finset.mem_filter.mpr ⟨member, needed⟩
    have same : A.owner a = i := (Finset.card_le_one.mp (by omega)) _ present _ hi
    exact (A.mem_uses T i r a).mpr ⟨ha, same, hr⟩

/-- Collapsing aliases never increases an owner's required resource charge.
The zero-cost and incomplete-delivery cases are covered explicitly. -/
theorem collapse_resource (T : Participants k)
    (no_waste : ∀ i, i ∉ A.completed T → A.charge T i = 0)
    (i : Fin n) (member : i ∈ A.completed T) (r : Fin m) :
    (if D.needs i r then rate (D.cost r) (D.users (A.completed T) r).card else 0) ≤
      A.resourceCharge T i r := by
  by_cases needed : D.needs i r = true
  · simp only [needed, ↓reduceIte]
    have covered := (Finset.mem_filter.mp member).2 r needed
    have positive_count : 0 < (A.uses T i r).card := Finset.card_pos.mpr covered
    by_cases zero : D.cost r = 0
    · simp [zero, rate, resourceCharge]
    have positive : 0 < D.cost r := lt_of_le_of_ne (D.nonnegative r) (Ne.symm zero)
    by_cases single : (D.users (A.completed T) r).card < 2
    · rw [rate, if_pos single]
      have same := A.singleton_resource_uses T no_waste i member r needed positive single
      unfold resourceCharge
      rw [same]
      exact rate_covers _ (D.nonnegative r) _ (by rw [← same]; exact positive_count)
    · rw [rate, if_neg single]
      have count : (1 : ℚ) ≤ (A.uses T i r).card := by
        exact_mod_cast positive_count
      have nonnegative := rate_nonnegative (D.cost r) (D.nonnegative r)
        (A.resources.users T r).card
      have lower := rate_lower (D.cost r) (D.nonnegative r) (A.resources.users T r).card
      unfold resourceCharge
      nlinarith
  · simp only [needed, Bool.false_eq_true, ↓reduceIte]
    exact A.resourceCharge_nonnegative T i r

theorem collapse_charge (T : Participants k)
    (no_waste : ∀ i, i ∉ A.completed T → A.charge T i = 0)
    (i : Fin n) (member : i ∈ A.completed T) :
    share D (A.completed T) i ≤ A.charge T i := by
  rw [A.charge_sum]
  exact Finset.sum_le_sum (fun r _ => A.collapse_resource T no_waste i member r)

end Aliases
end Dovetail.Mechanisms.FragmentFunding
