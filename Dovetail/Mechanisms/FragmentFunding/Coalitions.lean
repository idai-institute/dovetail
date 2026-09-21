import Dovetail.Mechanisms.FragmentFunding.Aliases

namespace Dovetail.Mechanisms.FragmentFunding
open scoped BigOperators
open CostSharing
variable {n m k : ℕ} {D : Resources n m}

namespace Aliases
variable (A : Aliases D k)

/-- The adversary may create, remove, split, and misreport its own identities.
Every outsider retains exactly one identity with its full public demand and its
truthful report. No restriction is placed on the number of coalition aliases. -/
structure HonestOutside (v : Values n) (bids : Values k) (C : Set (Fin n)) : Prop where
  present : ∀ i, i ∉ C → ∃ a, A.owner a = i
  unique : ∀ a b, A.owner a ∉ C → A.owner b = A.owner a → b = a
  whole : ∀ a, A.owner a ∉ C → A.needs a = D.needs (A.owner a)
  reports : ∀ a, A.owner a ∉ C → bids a = v (A.owner a)

theorem honest_complete {v : Values n} {bids : Values k} {C : Set (Fin n)}
    (honest : A.HonestOutside v bids C) (T : Participants k)
    (a : Fin k) (member : a ∈ T) (outside : A.owner a ∉ C) :
    A.owner a ∈ A.completed T := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, member, rfl⟩, ?_⟩
  intro r needed
  refine ⟨a, (A.mem_uses T _ r a).mpr ⟨member, rfl, ?_⟩⟩
  simpa [honest.whole a outside] using needed

theorem honest_charge {v : Values n} {bids : Values k} {C : Set (Fin n)}
    (honest : A.HonestOutside v bids C) (T : Participants k)
    (a : Fin k) (member : a ∈ T) (outside : A.owner a ∉ C) :
    A.charge T (A.owner a) = share A.resources T a := by
  have singleton : A.owned T (A.owner a) = {a} := by
    apply Finset.ext
    intro b
    simp only [owned, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => honest.unique a b outside h.2
    · rintro rfl
      exact ⟨member, rfl⟩
  simp [charge, singleton]

theorem honest_incomplete_free {v : Values n} {bids : Values k} {C : Set (Fin n)}
    (honest : A.HonestOutside v bids C) (T : Participants k) (i : Fin n)
    (outside : i ∉ C) (missing : i ∉ A.completed T) : A.charge T i = 0 := by
  have empty : A.owned T i = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro a member
    obtain ⟨member, owner⟩ := Finset.mem_filter.mp member
    have complete := A.honest_complete honest T a member (by simpa [owner] using outside)
    exact missing (by simpa [owner] using complete)
  simp [charge, empty]

theorem honest_affordable {v : Values n} {bids : Values k} {C : Set (Fin n)}
    (honest : A.HonestOutside v bids C) (i : Fin n)
    (member : i ∈ A.completed ((rule A.resources).choose bids)) (outside : i ∉ C) :
    A.charge ((rule A.resources).choose bids) i ≤ v i := by
  obtain ⟨a, served, owner⟩ := Finset.mem_image.mp (Finset.mem_filter.mp member).1
  have outside' : A.owner a ∉ C := by simpa [owner] using outside
  rw [← owner, A.honest_charge honest _ a served outside']
  have affordable := (rule A.resources).choose_affordable bids a served
  simpa only [rule, honest.reports a outside'] using affordable

/-- In a no-harm coalition deviation, incomplete bundles have zero total charge.
This fact is derived from utility and outsider honesty, not assumed. -/
theorem no_waste_of_no_harm (v : Values n) (bids : Values k) (C : Set (Fin n))
    (honest : A.HonestOutside v bids C)
    (no_harm : ∀ i ∈ C, (rule D).utility v ((rule D).choose v) i ≤
      A.utility v ((rule A.resources).choose bids) i) :
    ∀ i, i ∉ A.completed ((rule A.resources).choose bids) →
      A.charge ((rule A.resources).choose bids) i = 0 := by
  intro i missing
  by_cases colluder : i ∈ C
  · have ir := (rule D).individually_rational v i
    have h := no_harm i colluder
    have nonnegative := A.charge_nonnegative ((rule A.resources).choose bids) i
    simp only [utility, if_neg missing, zero_sub] at h
    linarith
  · exact A.honest_incomplete_free honest _ i colluder missing

theorem collapse_affordable (v : Values n) (bids : Values k) (C : Set (Fin n))
    (honest : A.HonestOutside v bids C)
    (no_harm : ∀ i ∈ C, (rule D).utility v ((rule D).choose v) i ≤
      A.utility v ((rule A.resources).choose bids) i) :
    (rule D).Affordable v (A.completed ((rule A.resources).choose bids)) := by
  intro i member
  have price := A.collapse_charge _ (A.no_waste_of_no_harm v bids C honest no_harm) i member
  apply price.trans
  by_cases colluder : i ∈ C
  · have h := ((rule D).individually_rational v i).trans (no_harm i colluder)
    simpa only [utility, if_pos member, sub_nonneg] using h
  · exact A.honest_affordable honest i member colluder

/-- Strong ex-post Pareto resistance across DIFFERENT identity populations.
Aliases may overlap, split a workload, abstain, or bid arbitrary rational values.
If every coalition member weakly improves, nobody can strictly improve. -/
theorem group_false_name (v : Values n) (bids : Values k) (C : Set (Fin n))
    (honest : A.HonestOutside v bids C)
    (no_harm : ∀ i ∈ C, (rule D).utility v ((rule D).choose v) i ≤
      A.utility v ((rule A.resources).choose bids) i) :
    ∀ i ∈ C, A.utility v ((rule A.resources).choose bids) i =
      (rule D).utility v ((rule D).choose v) i := by
  have no_waste := A.no_waste_of_no_harm v bids C honest no_harm
  have inside := (rule D).greatest v _ (A.collapse_affordable v bids C honest no_harm)
  intro i colluder
  apply le_antisymm _ (no_harm i colluder)
  by_cases member : i ∈ A.completed ((rule A.resources).choose bids)
  · calc
      _ ≤ (rule D).utility v (A.completed ((rule A.resources).choose bids)) i := by
        simp only [utility, Rule.utility, if_pos member]
        change v i - A.charge ((rule A.resources).choose bids) i ≤
          v i - share D (A.completed ((rule A.resources).choose bids)) i
        exact sub_le_sub_left (A.collapse_charge _ no_waste i member) _
      _ ≤ _ := (rule D).subset_utility v _ inside i
  · simp only [utility, if_neg member, no_waste i member, sub_self]
    exact (rule D).individually_rational v i

/-- False-name dominance for one principal includes every finite number of
aliases and every allowed division of its public workload among those aliases. -/
theorem unilateral_false_name (v : Values n) (bids : Values k) (i : Fin n)
    (honest : A.HonestOutside v bids {i}) :
    A.utility v ((rule A.resources).choose bids) i ≤
      (rule D).utility v ((rule D).choose v) i := by
  by_contra not_le
  have gain := lt_of_not_ge not_le
  have same := A.group_false_name v bids {i} honest
    (by intro j hj; have eq : j = i := hj; subst j; exact gain.le) i rfl
  exact (ne_of_gt gain) same

end Aliases
end Dovetail.Mechanisms.FragmentFunding
