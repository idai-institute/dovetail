import Dovetail.Mechanisms.FragmentFunding.Coalitions
import Dovetail.Mechanisms.CostSharing.Coalitions

/-! The identity population, fragmentation and reports may themselves be random
and correlated. The proof uses the union of complete or paying real owners over
the support, not the union of aliases or a deterministic-coalition shortcut. -/
namespace Dovetail.Mechanisms.FragmentFunding
open scoped BigOperators
open CostSharing
variable {n m k : ℕ} {D : Resources n m}

namespace Aliases
variable (A : Aliases D k)

def productiveOwners (T : Participants k) : Participants n :=
  Finset.univ.filter (fun i => i ∈ A.completed T ∨ 0 < A.charge T i)

/-- S may also include owners active in OTHER outcomes of a lottery. -/
theorem aggregate_resource (T : Participants k) (S : Participants n)
    (productive : ∀ a ∈ T, ∀ r, A.needs a r = true → 0 < D.cost r → A.owner a ∈ S)
    (i : Fin n) (member : i ∈ S) (complete : A.Complete T i) (r : Fin m) :
    (if D.needs i r then rate (D.cost r) (D.users S r).card else 0) ≤
      A.resourceCharge T i r := by
  by_cases needed : D.needs i r = true
  · simp only [needed, ↓reduceIte]
    have positive_count : 0 < (A.uses T i r).card := Finset.card_pos.mpr (complete r needed)
    by_cases zero : D.cost r = 0
    · simp [zero, rate, resourceCharge]
    have positive : 0 < D.cost r := lt_of_le_of_ne (D.nonnegative r) (Ne.symm zero)
    by_cases single : (D.users S r).card < 2
    · rw [rate, if_pos single]
      have same : A.uses T i r = A.resources.users T r := by
        apply Finset.ext
        intro a
        constructor
        · intro ha
          obtain ⟨ha, _, hr⟩ := (A.mem_uses T i r a).mp ha
          exact Finset.mem_filter.mpr ⟨ha, hr⟩
        · intro ha
          obtain ⟨ha, hr⟩ := Finset.mem_filter.mp ha
          have present : A.owner a ∈ D.users S r := Finset.mem_filter.mpr
            ⟨productive a ha r hr positive, A.fragment a r hr⟩
          have hi : i ∈ D.users S r := Finset.mem_filter.mpr ⟨member, needed⟩
          have owner : A.owner a = i := (Finset.card_le_one.mp (by omega)) _ present _ hi
          exact (A.mem_uses T i r a).mpr ⟨ha, owner, hr⟩
      unfold resourceCharge
      rw [same]
      exact rate_covers _ (D.nonnegative r) _ (by rw [← same]; exact positive_count)
    · rw [rate, if_neg single]
      have count : (1 : ℚ) ≤ (A.uses T i r).card := by exact_mod_cast positive_count
      have nonnegative := rate_nonnegative (D.cost r) (D.nonnegative r)
        (A.resources.users T r).card
      have lower := rate_lower (D.cost r) (D.nonnegative r) (A.resources.users T r).card
      unfold resourceCharge
      nlinarith
  · simp only [needed, Bool.false_eq_true, ↓reduceIte]
    exact A.resourceCharge_nonnegative T i r

theorem aggregate_charge (T : Participants k) (S : Participants n)
    (productive : ∀ a ∈ T, ∀ r, A.needs a r = true → 0 < D.cost r → A.owner a ∈ S)
    (i : Fin n) (member : i ∈ S) (complete : i ∈ A.completed T) :
    share D S i ≤ A.charge T i := by
  rw [A.charge_sum]
  exact Finset.sum_le_sum (fun r _ => A.aggregate_resource T S productive i member
    (Finset.mem_filter.mp complete).2 r)

end Aliases

noncomputable section
variable {X : Type}

/-- Union of physical beneficiaries and paying owners, over every supported
choice of alias population and reports. Negative partial-delivery outcomes stay
in this union and therefore cannot subsidize another outcome for free. -/
def supportOwners (p : PMF X) (count : X → ℕ) (A : ∀ x, Aliases D (count x))
    (bids : ∀ x, Values (count x)) : Participants n :=
  (rule D).supportUnion p (fun x => (A x).productiveOwners ((rule (A x).resources).choose (bids x)))

theorem mem_supportOwners (p : PMF X) (count : X → ℕ) (A : ∀ x, Aliases D (count x))
    (bids : ∀ x, Values (count x)) (i : Fin n) :
    i ∈ supportOwners p count A bids ↔ ∃ x ∈ p.support,
      i ∈ (A x).completed ((rule (A x).resources).choose (bids x)) ∨
      0 < (A x).charge ((rule (A x).resources).choose (bids x)) i := by
  simp only [supportOwners, Rule.mem_supportUnion, Aliases.productiveOwners,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem charge_dominates_union (p : PMF X) (count : X → ℕ) (A : ∀ x, Aliases D (count x))
    (bids : ∀ x, Values (count x)) (x : X) (possible : x ∈ p.support) (i : Fin n)
    (complete : i ∈ (A x).completed ((rule (A x).resources).choose (bids x))) :
    share D (supportOwners p count A bids) i ≤
      (A x).charge ((rule (A x).resources).choose (bids x)) i := by
  apply (A x).aggregate_charge _ _ _ i _ complete
  · intro a member r needed positive
    exact (mem_supportOwners p count A bids _).mpr ⟨x, possible, Or.inr
      ((A x).positive_charge_of_use _ r a member needed positive)⟩
  · exact (mem_supportOwners p count A bids i).mpr ⟨x, possible, Or.inl complete⟩

/-- Strong coalition resistance in expected utility, including arbitrary
correlated randomness in the NUMBER OF ALIASES, their owners, fragments, and bids.
True values and resource costs are fixed before taking the expectation. -/
theorem expected_false_name (v : Values n) (C : Set (Fin n)) (p : PMF X)
    (count : X → ℕ) (A : ∀ x, Aliases D (count x)) (bids : ∀ x, Values (count x))
    (honest : ∀ x ∈ p.support, (A x).HonestOutside v (bids x) C)
    (integrable : ∀ i, Summable (fun x => (p x).toReal *
      ((A x).utility v ((rule (A x).resources).choose (bids x)) i : ℝ)))
    (no_harm : ∀ i ∈ C, ((rule D).utility v ((rule D).choose v) i : ℝ) ≤
      Probability.expectation p
        (fun x => ((A x).utility v ((rule (A x).resources).choose (bids x)) i : ℝ)) (integrable i)) :
    ∀ i ∈ C, Probability.expectation p
      (fun x => ((A x).utility v ((rule (A x).resources).choose (bids x)) i : ℝ)) (integrable i) =
      ((rule D).utility v ((rule D).choose v) i : ℝ) := by
  let S := supportOwners p count A bids
  have affordable : (rule D).Affordable v S := by
    intro i member
    obtain ⟨x, possible, active⟩ := (mem_supportOwners p count A bids i).mp member
    by_cases colluder : i ∈ C
    · by_contra not_affordable
      have underbid : v i < share D S i := lt_of_not_ge not_affordable
      have negative : ∀ y ∈ p.support,
          i ∈ (A y).completed ((rule (A y).resources).choose (bids y)) →
          (A y).utility v ((rule (A y).resources).choose (bids y)) i < 0 := by
        intro y hy complete
        have price := charge_dominates_union p count A bids y hy i complete
        simp only [Aliases.utility, if_pos complete, sub_neg]
        exact underbid.trans_le price
      have nonpositive : ∀ y ∈ p.support,
          ((A y).utility v ((rule (A y).resources).choose (bids y)) i : ℝ) ≤ 0 := by
        intro y hy
        by_cases complete : i ∈ (A y).completed ((rule (A y).resources).choose (bids y))
        · exact (Rat.cast_lt_zero.mpr (negative y hy complete)).le
        · apply Rat.cast_nonpos.mpr
          simp only [Aliases.utility, if_neg complete, zero_sub, neg_nonpos]
          exact (A y).charge_nonnegative _ i
      have strict : (A x).utility v ((rule (A x).resources).choose (bids x)) i < 0 := by
        rcases active with complete | paying
        · exact negative x possible complete
        · by_cases complete : i ∈ (A x).completed ((rule (A x).resources).choose (bids x))
          · exact negative x possible complete
          · simpa only [Aliases.utility, if_neg complete, zero_sub, neg_neg_iff_pos] using paying
      have h := expectation_negative p _ (integrable i) nonpositive
        ⟨x, possible, Rat.cast_lt_zero.mpr strict⟩
      have ir : (0 : ℝ) ≤ ((rule D).utility v ((rule D).choose v) i : ℝ) :=
        Rat.cast_nonneg.mpr ((rule D).individually_rational v i)
      linarith [no_harm i colluder]
    · have complete : i ∈ (A x).completed ((rule (A x).resources).choose (bids x)) := by
        rcases active with h | paying
        · exact h
        · by_contra missing
          rw [(A x).honest_incomplete_free (honest x possible) _ i colluder missing] at paying
          exact lt_irrefl _ paying
      exact (charge_dominates_union p count A bids x possible i complete).trans
        ((A x).honest_affordable (honest x possible) i complete colluder)
  have inside := (rule D).greatest v S affordable
  intro i colluder
  apply le_antisymm _ (no_harm i colluder)
  apply Probability.expectation_upper
  intro x possible
  apply Rat.cast_le.mpr
  by_cases complete : i ∈ (A x).completed ((rule (A x).resources).choose (bids x))
  · have member : i ∈ S := (mem_supportOwners p count A bids i).mpr
      ⟨x, possible, Or.inl complete⟩
    calc
      _ ≤ (rule D).utility v S i := by
        simp only [Aliases.utility, Rule.utility, if_pos complete, if_pos member]
        exact sub_le_sub_left (charge_dominates_union p count A bids x possible i complete) _
      _ ≤ _ := (rule D).subset_utility v S inside i
  · have nonnegative := (A x).charge_nonnegative ((rule (A x).resources).choose (bids x)) i
    have ir := (rule D).individually_rational v i
    simp only [Aliases.utility, if_neg complete, zero_sub]
    linarith

end
end Dovetail.Mechanisms.FragmentFunding
