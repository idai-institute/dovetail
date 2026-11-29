import Dovetail.BoundedUtility
import Mathlib.Data.Finset.Card

/-! Executable Moulin elimination for a cross-monotone cost-sharing rule.
The rule itself does not assume incentive compatibility. Removing bidders who
cannot afford their current shares computes the greatest affordable set. -/
namespace Dovetail.Mechanisms.CostSharing
open scoped BigOperators
variable {n : ℕ}

abbrev Participants (n : ℕ) := Finset (Fin n)
abbrev Values (n : ℕ) := Fin n → ℚ

structure Rule (n : ℕ) where
  share : Participants n → Fin n → ℚ
  nonnegative : ∀ S i, 0 ≤ share S i
  cross : ∀ S T, S ⊆ T → ∀ i ∈ S, share T i ≤ share S i

namespace Rule
variable (R : Rule n)

def Affordable (v : Values n) (S : Participants n) : Prop :=
  ∀ i ∈ S, R.share S i ≤ v i

def prune (v : Values n) (S : Participants n) : Participants n :=
  S.filter (fun i => R.share S i ≤ v i)

def eliminate (v : Values n) : ℕ → Participants n → Participants n
  | 0, S => S
  | fuel + 1, S =>
      let next := R.prune v S
      if next = S then S else eliminate v fuel next

def choose (v : Values n) : Participants n := R.eliminate v n Finset.univ

def payment (S : Participants n) (i : Fin n) : ℚ :=
  if i ∈ S then R.share S i else 0

def utility (v : Values n) (S : Participants n) (i : Fin n) : ℚ :=
  if i ∈ S then v i - R.share S i else 0

theorem prune_subset (v : Values n) (S : Participants n) : R.prune v S ⊆ S :=
  Finset.filter_subset _ _

theorem prune_eq_iff (v : Values n) (S : Participants n) :
    R.prune v S = S ↔ R.Affordable v S := by
  simp [prune, Affordable, Finset.filter_eq_self]

theorem eliminate_subset (v : Values n) (fuel : ℕ) (S : Participants n) :
    R.eliminate v fuel S ⊆ S := by
  induction fuel generalizing S with
  | zero => exact Finset.Subset.refl _
  | succ fuel ih =>
    simp only [eliminate]
    split
    · exact Finset.Subset.refl _
    · exact (ih _).trans (R.prune_subset v S)

theorem eliminate_affordable (v : Values n) (fuel : ℕ) (S : Participants n)
    (enough : S.card ≤ fuel) : R.Affordable v (R.eliminate v fuel S) := by
  induction fuel generalizing S with
  | zero =>
    have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [eliminate, empty, Affordable]
  | succ fuel ih =>
    simp only [eliminate]
    split
    · next stable => exact (R.prune_eq_iff v S).mp stable
    · next changing =>
      apply ih
      have strict := Finset.card_lt_card
        ((Finset.ssubset_iff_subset_ne).mpr ⟨R.prune_subset v S, changing⟩)
      omega

/-- No affordable set loses a participant during an elimination pass. -/
theorem affordable_survives (v : Values n) (T S : Participants n)
    (affordable : R.Affordable v T) (inside : T ⊆ S) : T ⊆ R.prune v S := by
  intro i member
  exact Finset.mem_filter.mpr ⟨inside member,
    (R.cross T S inside i member).trans (affordable i member)⟩

theorem greatest_eliminate (v : Values n) (T : Participants n)
    (affordable : R.Affordable v T) (fuel : ℕ) (S : Participants n) (inside : T ⊆ S) :
    T ⊆ R.eliminate v fuel S := by
  induction fuel generalizing S with
  | zero => exact inside
  | succ fuel ih =>
    simp only [eliminate]
    split
    · exact inside
    · exact ih _ (R.affordable_survives v T S affordable inside)

/-- Every member of the chosen group can afford its share. -/
theorem choose_affordable (v : Values n) : R.Affordable v (R.choose v) :=
  R.eliminate_affordable v n Finset.univ (by simp)

/-- The chosen group is the largest affordable group: it contains every affordable group. -/
theorem greatest (v : Values n) (T : Participants n) (affordable : R.Affordable v T) :
    T ⊆ R.choose v :=
  R.greatest_eliminate v T affordable n Finset.univ (Finset.subset_univ _)

/-- Under the chosen group, every participant's utility is nonnegative. -/
theorem individually_rational (v : Values n) (i : Fin n) :
    0 ≤ R.utility v (R.choose v) i := by
  by_cases member : i ∈ R.choose v
  · simp only [utility, if_pos member]
    exact sub_nonneg.mpr (R.choose_affordable v i member)
  · simp [utility, member]

theorem subset_utility (v : Values n) (T : Participants n) (inside : T ⊆ R.choose v)
    (i : Fin n) : R.utility v T i ≤ R.utility v (R.choose v) i := by
  by_cases member : i ∈ T
  · simp only [utility, if_pos member, if_pos (inside member)]
    exact sub_le_sub_left (R.cross T (R.choose v) inside i member) _
  · simpa [utility, member] using R.individually_rational v i

/-- A coalition contained in the truthful served set cannot enlarge that set,
even if its members accept losses. Outsiders still require affordable service. -/
theorem served_coalition_subset (v : Values n) (C : Set (Fin n)) (T : Participants n)
    (members : ∀ i ∈ C, i ∈ R.choose v)
    (outsiders : ∀ i ∈ T, i ∉ C → R.share T i ≤ v i) : T ⊆ R.choose v := by
  let U := R.choose v ∪ T
  have left : R.choose v ⊆ U := Finset.subset_union_left
  have right : T ⊆ U := Finset.subset_union_right
  have affordable : R.Affordable v U := by
    intro i member
    rcases Finset.mem_union.mp member with honest | deviating
    · exact (R.cross (R.choose v) U left i honest).trans (R.choose_affordable v i honest)
    · by_cases colluder : i ∈ C
      · have honest := members i colluder
        exact (R.cross (R.choose v) U left i honest).trans (R.choose_affordable v i honest)
      · exact (R.cross T U right i deviating).trans (outsiders i deviating colluder)
  exact right.trans (R.greatest v U affordable)

/-- Strong group strategyproofness: weak gains for every coalition member
force equality for every member. Outsiders may report arbitrary values, fixed
between the two profiles; only coalition members' baseline reports are true. -/
theorem group_strategyproof (v reports : Values n) (C : Set (Fin n))
    (outsiders : ∀ i, i ∉ C → reports i = v i)
    (no_harm : ∀ i ∈ C, R.utility v (R.choose v) i ≤ R.utility v (R.choose reports) i) :
    ∀ i ∈ C, R.utility v (R.choose reports) i = R.utility v (R.choose v) i := by
  have affordable : R.Affordable v (R.choose reports) := by
    intro i member
    by_cases colluder : i ∈ C
    · have h := (R.individually_rational v i).trans (no_harm i colluder)
      simpa only [utility, if_pos member, sub_nonneg] using h
    · simpa [outsiders i colluder] using R.choose_affordable reports i member
  intro i colluder
  exact le_antisymm (R.subset_utility v _ (R.greatest v _ affordable) i) (no_harm i colluder)

theorem choose_mono (v w : Values n) (larger : ∀ i, v i ≤ w i) :
    R.choose v ⊆ R.choose w := by
  apply R.greatest
  intro i member
  exact (R.choose_affordable v i member).trans (larger i)

theorem standalone_admission (v : Values n) (i : Fin n) (willing : R.share {i} i ≤ v i) :
    i ∈ R.choose v := by
  apply R.greatest v {i} _ (Finset.mem_singleton_self i)
  intro j member
  simpa only [Finset.mem_singleton.mp member] using willing

/-- Dominance against arbitrary outsiders' reports, derived from the stronger
coalition theorem without assuming outsiders report their actual valuations. -/
theorem strategyproof (v r : Values n) (i : Fin n) (alternative : ℚ) :
    R.utility v (R.choose (Function.update r i alternative)) i ≤
      R.utility v (R.choose (Function.update r i (v i))) i := by
  by_contra profitable
  have gain := lt_of_not_ge profitable
  have same := R.group_strategyproof (Function.update r i (v i))
    (Function.update r i alternative) {i}
    (by intro j outside; simp only [Set.mem_singleton_iff] at outside; simp [Function.update_of_ne outside])
    (by intro j member; have eq : j = i := member; subst j
        simpa [utility] using le_of_lt gain)
  have eq := same i rfl
  simp only [utility, Function.update_self] at eq
  unfold utility at gain
  exact (ne_of_gt gain) eq

end Rule
end Dovetail.Mechanisms.CostSharing
