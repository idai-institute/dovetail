import Dovetail.Privacy.DiningCryptographersArc

/-! Where the dining-cryptographers guarantees stop. Each result here is a
limit of a positive result in `Privacy.DiningCryptographers` or
`Privacy.DiningCryptographersArc`:

* correctness assumes every party announces honestly: a false announcement is
  indistinguishable from an honest run with another message;
* the result needs every party: without one announcement the others are
  consistent with any message of a remaining party;
* ring anonymity needs at least two adjacent honest parties: a party whose two
  neighbours collude is exposed. -/
namespace Dovetail.Privacy.DiningCryptographers

section Disruption
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- A party that publishes `x` in place of its announcement produces exactly the
transcript of an honest run in which its own message was different. Nobody,
inside or outside a coalition, can tell the two runs apart. -/
theorem disruption_is_undetectable (m : ι → G) (k : Keys ι G) (i : ι) (x : G) :
    Function.update (announce m k) i x =
      announce (Function.update m i (m i + (x - announce m k i))) k := by
  funext j
  by_cases here : j = i
  · rw [here, Function.update_self]
    show x = Function.update m i (m i + (x - announce m k i)) i + pad k i
    rw [Function.update_self]
    show x = m i + (x - (m i + pad k i)) + pad k i
    abel
  · rw [Function.update_of_ne here]
    show m j + pad k j = Function.update m i (m i + (x - announce m k i)) j + pad k j
    rw [Function.update_of_ne here]

/-- The result after a false announcement is the honest result for the other
message vector: integrity fails without any visible sign. -/
theorem disruption_changes_result (m : ι → G) (k : Keys ι G) (i : ι) (x : G) :
    result (Function.update (announce m k) i x) =
      ∑ j, Function.update m i (m i + (x - announce m k i)) j := by
  rw [disruption_is_undetectable, result_announce]

end Disruption

section Dropout
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- Adjustment of the single key that `d` adds and `r` subtracts. -/
def bump (d r : ι) (g : G) : Keys ι G := fun i j => if i = d ∧ j = r then g else 0

/-- If the adjusted key is one that the absent party `d` holds, every other
party's announcement is unchanged when the message of `r` moves by `g`. -/
theorem dropout_announcements (m : ι → G) (k : Keys ι G) (d r : ι) (g : G) :
    ∀ j, j ≠ d →
      announce (fun i => m i + if i = r then g else 0) (k + bump d r g) j = announce m k j := by
  intro j alive
  have row : ∑ t, bump d r g j t = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    show (if j = d ∧ t = r then g else 0) = 0
    exact ite_eq_right (fun h => alive h.1)
  have col : ∑ t, bump d r g t j = if j = r then g else 0 := by
    have single : ∑ t, bump d r g t j = bump d r g d j := by
      refine Finset.sum_eq_single d ?_ ?_
      · intro t _ other
        show (if t = d ∧ j = r then g else 0) = 0
        exact ite_eq_right (fun h => other h.1)
      · intro absent
        exact absurd (Finset.mem_univ d) absent
    rw [single]
    show (if d = d ∧ j = r then g else 0) = if j = r then g else 0
    by_cases target : j = r
    · rw [ite_eq_left (⟨rfl, target⟩ : d = d ∧ j = r), ite_eq_left target]
    · rw [ite_eq_right (fun h : d = d ∧ j = r => target h.2), ite_eq_right target]
  have bumped : pad (bump d r g) j = -(if j = r then g else 0) := by
    show (∑ t, bump d r g j t) - ∑ t, bump d r g t j = -(if j = r then g else 0)
    rw [row, col, zero_sub]
  show (m j + if j = r then g else 0) + pad (k + bump d r g) j = m j + pad k j
  rw [pad_add, bumped]
  abel

/-- Dropout: when party `d` never announces, the announcements of all the others
are consistent with the message of any remaining party `r` shifted by any `g`.
The remaining parties cannot recover their own sum. -/
theorem dropout_hides_messages (m : ι → G) (k : Keys ι G) (d r : ι) (_remaining : r ≠ d)
    (g : G) :
    ∃ (m' : ι → G) (k' : Keys ι G),
      (∀ j, j ≠ d → announce m' k' j = announce m k j) ∧
      m' r = m r + g ∧ ∀ j, j ≠ r → m' j = m j := by
  refine ⟨fun i => m i + if i = r then g else 0, k + bump d r g,
    dropout_announcements m k d r g, ?_, ?_⟩
  · show m r + (if r = r then g else 0) = m r + g
    rw [ite_eq_left (rfl : r = r)]
  · intro j other
    show m j + (if j = r then g else 0) = m j
    rw [ite_eq_right other, add_zero]

end Dropout

namespace Arc

/-- Ring collusion: an honest party whose two neighbours both belong to the
coalition is an arc of length one, and one observation determines its message. -/
theorem single_party_exposed {G Ω : Type} [AddCommGroup G] (m m' : Fin 1 → G)
    (s s' : Ω × Coins 0 G) (same : view (n := 0) m s = view (n := 0) m' s') :
    m 0 = m' 0 := by
  have total : ∑ t : Fin 1, m t = ∑ t : Fin 1, m' t :=
    view_determines (n := 0) m m' s s' same
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at total
  exact total

end Arc
end Dovetail.Privacy.DiningCryptographers
