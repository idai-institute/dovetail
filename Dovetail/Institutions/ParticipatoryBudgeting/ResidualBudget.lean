import Dovetail.Institutions.ParticipatoryBudgeting.ResidualPayments

/-! Residual-Budget Greedy for approval budgeting (Teh, 2026, Algorithm 3).
Balances are scaled by the original treasury B and prices by n, avoiding division
by B and allowing free projects and a zero treasury. Arithmetic is exact. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators

structure ResidualState (n m : ℕ) where
  chosen : Projects m
  funds : Vector ℚ n

def ResidualState.balance {n m : ℕ} (s : ResidualState n m) (i : Fin n) : ℚ :=
  s.funds[i.val]

@[simp] theorem ResidualState.balance_mk {n m : ℕ} (P : Projects m) (f : Fin n → ℚ) (i : Fin n) :
    (ResidualState.mk P (Vector.ofFn f)).balance i = f i := by simp [ResidualState.balance]

namespace Election
variable {n m : ℕ} (E : Election n m)

def IsApproval : Prop := ∀ i p, E.value i p ≤ 1
instance : Decidable E.IsApproval := inferInstanceAs (Decidable (∀ i p, E.value i p ≤ 1))

def residualInitial : ResidualState n m := ⟨∅, Vector.ofFn (fun _ => E.budget)⟩

def price (p : Fin m) : ℚ := (n : ℚ) * E.cost p

def capacity (h : ℕ) (s : ResidualState n m) (p : Fin m) (i : Fin n) : ℚ :=
  if E.value i p = 1 ∧ E.utility i s.chosen < h then
    s.balance i / ((h : ℚ) - E.utility i s.chosen) else 0

def Affordable (h : ℕ) (s : ResidualState n m) (p : Fin m) : Prop :=
  p ∉ s.chosen ∧ E.price p ≤ ∑ i, E.capacity h s p i
instance (h : ℕ) (s : ResidualState n m) (p : Fin m) : Decidable (E.Affordable h s p) :=
  inferInstanceAs (Decidable (p ∉ s.chosen ∧ E.price p ≤ ∑ i, E.capacity h s p i))

/-- Concrete arrays are essential: function-valued caches can be eta-expanded
by the compiler, deferring their construction until every lookup. -/
def chargeVector (h : ℕ) (s : ResidualState n m) (p : Fin m) : Vector ℚ n :=
  ⟨(cappedPaymentList (List.ofFn (E.capacity h s p)) (E.price p)).toArray, by simp⟩

def charges (h : ℕ) (s : ResidualState n m) (p : Fin m) (i : Fin n) : ℚ :=
  (E.chargeVector h s p)[i.val]

def buy (h : ℕ) (s : ResidualState n m) (p : Fin m) : ResidualState n m :=
  let paid := E.chargeVector h s p
  ⟨insert p s.chosen, Vector.ofFn (fun i => s.balance i - paid[i.val])⟩

@[simp] theorem buy_balance (h : ℕ) (s : ResidualState n m) (p : Fin m) (i : Fin n) :
    (E.buy h s p).balance i = s.balance i - E.charges h s p i := by
  simp [buy, charges]

@[simp] theorem buy_chosen (h : ℕ) (s : ResidualState n m) (p : Fin m) :
    (E.buy h s p).chosen = insert p s.chosen := rfl

def ResidualValid (s : ResidualState n m) : Prop :=
  (∀ i, 0 ≤ s.balance i) ∧
  (∑ i, s.balance i) + (n : ℚ) * E.expense s.chosen = (n : ℚ) * E.budget

theorem residualInitial_valid : E.ResidualValid E.residualInitial := by
  constructor
  · intro i; simp [residualInitial]
  · simp [residualInitial]

theorem capacity_bounds (h : ℕ) (s : ResidualState n m) (p : Fin m)
    (valid : E.ResidualValid s) (i : Fin n) :
    0 ≤ E.capacity h s p i ∧ E.capacity h s p i ≤ s.balance i := by
  unfold capacity
  split
  · rename_i eligible
    have den : (1 : ℚ) ≤ (h : ℚ) - E.utility i s.chosen := by
      have hn : E.utility i s.chosen + 1 ≤ h := eligible.2
      have cast : (E.utility i s.chosen : ℚ) + 1 ≤ h := by exact_mod_cast hn
      linarith
    have pos : (0 : ℚ) < (h : ℚ) - E.utility i s.chosen := by linarith
    exact ⟨div_nonneg (valid.1 i) (le_of_lt pos),
      (div_le_iff₀ pos).mpr (by nlinarith [valid.1 i])⟩
  · exact ⟨le_refl _, valid.1 i⟩

theorem charges_spec (h : ℕ) (s : ResidualState n m) (p : Fin m)
    (valid : E.ResidualValid s) (affordable : E.Affordable h s p) :
    (∀ i, 0 ≤ E.charges h s p i ∧ E.charges h s p i ≤ E.capacity h s p i) ∧
    (∑ i, E.charges h s p i) = E.price p := by
  have hp : 0 ≤ E.price p := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have result := cappedPayments_spec n (E.capacity h s p) (E.price p)
    (fun i => (E.capacity_bounds h s p valid i).1) hp
  simpa [charges, chargeVector, cappedPaymentList_ofFn, min_eq_left affordable.2] using result

theorem buy_valid (h : ℕ) (s : ResidualState n m) (p : Fin m)
    (valid : E.ResidualValid s) (affordable : E.Affordable h s p) :
    E.ResidualValid (E.buy h s p) := by
  have pay := E.charges_spec h s p valid affordable
  refine ⟨?_, ?_⟩
  · intro i
    simp only [buy_balance]
    exact sub_nonneg.mpr ((pay.1 i).2.trans (E.capacity_bounds h s p valid i).2)
  · have cost : E.expense (insert p s.chosen) = E.cost p + E.expense s.chosen :=
      Finset.sum_insert affordable.1
    simp only [buy_balance, buy_chosen, Finset.sum_sub_distrib, cost, Nat.cast_add, pay.2]
    dsimp [price]
    linarith [valid.2]

def affordableProject (h : ℕ) (s : ResidualState n m) : Option (Fin m) :=
  (List.finRange m).find? (fun p => E.Affordable h s p)

theorem affordableProject_some (h : ℕ) (s : ResidualState n m) (p : Fin m)
    (found : E.affordableProject h s = some p) : E.Affordable h s p :=
  of_decide_eq_true (List.find?_some (p := fun q => decide (E.Affordable h s q)) found)

theorem affordableProject_none (h : ℕ) (s : ResidualState n m)
    (stopped : E.affordableProject h s = none) : ∀ p, ¬ E.Affordable h s p := by
  simpa [affordableProject, List.find?_eq_none] using stopped

/-- A level purchases at most m fresh projects; fuel is a structural bound. -/
def residualLevel (E : Election n m) (h : ℕ) : ℕ → ResidualState n m → ResidualState n m
  | 0, s => s
  | fuel + 1, s => match E.affordableProject h s with
    | none => s
    | some p => E.residualLevel h fuel (E.buy h s p)

/-- The levels descend from m through 1, never through score magnitudes. -/
def residualLevels (E : Election n m) : ℕ → ResidualState n m → ResidualState n m
  | 0, s => s
  | h + 1, s => E.residualLevels h (E.residualLevel (h + 1) m s)

def residualAllocate : Projects m := (E.residualLevels m E.residualInitial).chosen

/-- Any invariant preserved by a legal purchase is preserved by the executable
scan. The fuel bound guarantees a genuine stopping condition, not early exit. -/
theorem residualLevel_spec (h fuel : ℕ) (s : ResidualState n m)
    (enough : m ≤ s.chosen.card + fuel) (Inv : ResidualState n m → Prop) (initial : Inv s)
    (step : ∀ s p, Inv s → E.Affordable h s p → Inv (E.buy h s p)) :
    Inv (E.residualLevel h fuel s) ∧ s.chosen ⊆ (E.residualLevel h fuel s).chosen ∧
    ∀ p, ¬ E.Affordable h (E.residualLevel h fuel s) p := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨initial, Finset.Subset.refl _, ?_⟩
    intro p affordable
    have card : s.chosen.card ≤ m := by simpa using Finset.card_le_univ s.chosen
    have all : s.chosen = Finset.univ := Finset.eq_univ_of_card s.chosen (by simpa using (by omega : s.chosen.card = m))
    have absent : p ∉ s.chosen := affordable.1
    exact absent (by simp [all])
  | succ fuel ih =>
    cases found : E.affordableProject h s with
    | none =>
      simpa [residualLevel, found] using
        And.intro initial (And.intro (Finset.Subset.refl s.chosen) (E.affordableProject_none h s found))
    | some p =>
      have affordable := E.affordableProject_some h s p found
      have more : (E.buy h s p).chosen.card = s.chosen.card + 1 := by
        simp [buy, Finset.card_insert_of_not_mem affordable.1]
      have result := ih (E.buy h s p) (by omega) (step s p initial affordable)
      simp only [residualLevel, found]
      exact ⟨result.1, (Finset.subset_insert p s.chosen).trans result.2.1, result.2.2⟩

end Election
end Dovetail.Institutions.ParticipatoryBudgeting
