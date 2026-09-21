import Dovetail.Mechanisms.MultiUnit.Model
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A restricted lower bound, NOT a solution of the unrestricted open problem.
A better-than-half allocation has every interior complete two-bidder split in
its image. If it maximizes welfare over a report-independent range, an adaptive
value-query implementation needs at least m - 2 queries on a linear profile.
This formalizes the known fixed-range obstruction, with a direct value-query
adversary instead of importing a communication-complexity theorem. -/
noncomputable section
namespace Dovetail.Mechanisms.MultiUnit
open scoped BigOperators

def splitAllocation {m : ℕ} (k : Quantity m) : Allocation 2 m where
  quantity := ![k, ⟨m - k.val, by omega⟩]
  feasible := by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]; have := k.isLt; omega

theorem splitAllocation_zero {m : ℕ} (k : Quantity m) :
    (splitAllocation k).quantity 0 = k := rfl

theorem two_feasible {m : ℕ} (a : Allocation 2 m) :
    (a.quantity 0).val + (a.quantity 1).val ≤ m := by
  simpa only [Fin.sum_univ_two] using a.feasible

def thresholdValue {m : ℕ} (demand : ℕ) (positive : 0 < demand) : Valuation m where
  value q := if demand ≤ q.val then 1 else 0
  zero := by simp; omega
  monotone := by
    intro a b hab
    have h : a.val ≤ b.val := hab
    dsimp only
    split_ifs <;> norm_num
    omega

def splitProfile {m : ℕ} (k : Quantity m) (positive : 0 < k.val) (interior : k.val < m) :
    Profile 2 m :=
  ![thresholdValue k.val positive, thresholdValue (m - k.val) (by omega)]

theorem splitProfile_optimum {m : ℕ} (k : Quantity m) (hp : 0 < k.val) (hi : k.val < m) :
    welfare (splitProfile k hp hi) (splitAllocation k) = 2 := by
  have h : m ≤ m - k.val + k.val := by omega
  norm_num [welfare, splitProfile, splitAllocation, thresholdValue, Fin.sum_univ_two, h]

theorem splitProfile_other {m : ℕ} (k : Quantity m) (hp : 0 < k.val) (hi : k.val < m)
    (a : Allocation 2 m) (hne : a ≠ splitAllocation k) :
    welfare (splitProfile k hp hi) a ≤ 1 := by
  have feasible := two_feasible a
  have cannot : ¬ (k.val ≤ (a.quantity 0).val ∧ m - k.val ≤ (a.quantity 1).val) := by
    rintro ⟨h0, h1⟩
    apply hne
    ext i
    fin_cases i <;> simp [splitAllocation] <;> omega
  simp only [welfare, Fin.sum_univ_two, splitProfile, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, thresholdValue]
  split_ifs <;> norm_num
  tauto

/-- This range-richness fact holds even without truthfulness. It does NOT say
that an arbitrary truthful mechanism maximizes welfare over its image. -/
theorem better_half_forces_split {m : ℕ} {allocate : Profile 2 m → Allocation 2 m}
    {α : ℝ} (better : 1 / 2 < α) (approx : Approximates allocate α)
    (k : Quantity m) (hp : 0 < k.val) (hi : k.val < m) :
    allocate (splitProfile k hp hi) = splitAllocation k := by
  by_contra h
  have upper := splitProfile_other k hp hi _ h
  have lower := approx (splitProfile k hp hi) (splitAllocation k)
  rw [splitProfile_optimum] at lower
  linarith

/-- The range is independent of reports; exact maximization is a substantive
restriction. DSIC by itself does not supply this hypothesis. -/
def MaximalInRange {n m : ℕ} (allocate : Profile n m → Allocation n m) : Prop :=
  ∃ range : Set (Allocation n m),
    (∀ v, allocate v ∈ range) ∧
    ∀ v a, a ∈ range → welfare v a ≤ welfare v (allocate v)

theorem maximalInRange_compares_splits {m : ℕ} {allocate : Profile 2 m → Allocation 2 m}
    {α : ℝ} (better : 1 / 2 < α) (approx : Approximates allocate α)
    (mir : MaximalInRange allocate) (v : Profile 2 m)
    (k : Quantity m) (hp : 0 < k.val) (hi : k.val < m) :
    welfare v (splitAllocation k) ≤ welfare v (allocate v) := by
  obtain ⟨range, member, optimal⟩ := mir
  apply optimal v
  rw [← better_half_forces_split better approx k hp hi]
  exact member _

def linearValue (m : ℕ) : Valuation m where
  value q := q.val
  zero := by simp
  monotone := by
    intro a b h
    dsimp only
    exact_mod_cast (show a.val ≤ b.val from h)

def linearProfile (m : ℕ) : Profile 2 m := fun _ => linearValue m

/-- A unit bump at one positive quantity remains monotone: its next value is
the same or larger. It need not have diminishing marginal values. -/
def bumpedValue {m : ℕ} (k : Quantity m) (hp : 0 < k.val) : Valuation m where
  value q := (q.val : ℝ) + if q = k then 1 else 0
  zero := by
    have h : (0 : Quantity m) ≠ k := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [h]
  monotone := by
    intro a b hab
    by_cases eq : a = b
    · simp [eq]
    have gap : a.val + 1 ≤ b.val := by
      have h : a.val ≤ b.val := hab
      have hne : a.val ≠ b.val := fun e => eq (Fin.ext e)
      omega
    have gapR : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast gap
    dsimp only
    split_ifs <;> linarith

def bumpedProfile {m : ℕ} (k : Quantity m) (hp : 0 < k.val) : Profile 2 m :=
  ![bumpedValue k hp, linearValue m]

theorem bumped_welfare_at_split {m : ℕ} (k : Quantity m) (hp : 0 < k.val) :
    welfare (bumpedProfile k hp) (splitAllocation k) = (m : ℝ) + 1 := by
  have hk : k.val ≤ m := by have := k.isLt; omega
  simp [welfare, bumpedProfile, bumpedValue, linearValue, splitAllocation,
    Fin.sum_univ_two, Nat.cast_sub hk]
  linarith

theorem bumped_welfare_elsewhere {m : ℕ} (k : Quantity m) (hp : 0 < k.val)
    (a : Allocation 2 m) (hne : a.quantity 0 ≠ k) :
    welfare (bumpedProfile k hp) a ≤ m := by
  have feasible : ((a.quantity 0).val : ℝ) + (a.quantity 1).val ≤ m := by
    exact_mod_cast two_feasible a
  simpa [welfare, bumpedProfile, bumpedValue, linearValue, Fin.sum_univ_two, hne] using feasible

theorem bump_unobserved {m : ℕ} (k : Quantity m) (hp : 0 < k.val)
    (q : ValueQuestion 2 m) (hne : q ≠ (0, k)) :
    oracle (linearProfile m) q = oracle (bumpedProfile k hp) q := by
  rcases q with ⟨i, q⟩
  fin_cases i
  · have hq : q ≠ k := by intro e; exact hne (by simp [e])
    simp [oracle, linearProfile, bumpedProfile, linearValue, bumpedValue, hq]
  · simp [oracle, linearProfile, bumpedProfile, linearValue]

/-- Any algorithm that dominates every complete interior split, on every
profile, must ask about each positive interior quantity except possibly its
chosen quantity on the linear input. Adaptivity is covered by indistinguishability. -/
theorem query_or_output {m budget : ℕ}
    (p : Query.Program (ValueQuestion 2 m) ℝ (Outcome 2 m) budget)
    (optimal : ∀ v (k : Quantity m), 0 < k.val → k.val < m →
      welfare v (splitAllocation k) ≤ welfare v (induced p v).allocation)
    (k : Quantity m) (hp : 0 < k.val) (hi : k.val < m) :
    (0, k) ∈ p.queries (oracle (linearProfile m)) ∨
      (induced p (linearProfile m)).allocation.quantity 0 = k := by
  by_contra h
  push_neg at h
  have same := (p.indistinguishable (oracle (linearProfile m))
    (oracle (bumpedProfile k hp)) (fun q member => bump_unobserved k hp q
      (by intro eq; subst q; exact h.1 member))).1
  change induced p (linearProfile m) = induced p (bumpedProfile k hp) at same
  have lower := optimal (bumpedProfile k hp) k hp hi
  rw [bumped_welfare_at_split, ← same] at lower
  have upper := bumped_welfare_elsewhere k hp
    (induced p (linearProfile m)).allocation h.2
  linarith

theorem split_comparison_query_bound {m budget : ℕ}
    (p : Query.Program (ValueQuestion 2 m) ℝ (Outcome 2 m) budget)
    (optimal : ∀ v (k : Quantity m), 0 < k.val → k.val < m →
      welfare v (splitAllocation k) ≤ welfare v (induced p v).allocation) :
    m ≤ (p.queries (oracle (linearProfile m))).length + 2 := by
  classical
  let trace := p.queries (oracle (linearProfile m))
  let chosen := (induced p (linearProfile m)).allocation.quantity 0
  let seen : Finset ℕ := (trace.map (fun q => q.2.val)).toFinset
  have cover : Finset.Ioo 0 m ⊆ insert chosen.val seen := by
    intro j hj
    obtain ⟨hp, hi⟩ := Finset.mem_Ioo.mp hj
    let k : Quantity m := ⟨j, by omega⟩
    rcases query_or_output p optimal k hp hi with asked | output
    · apply Finset.mem_insert_of_mem
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨(0, k), asked, rfl⟩
    · apply Finset.mem_insert.mpr
      exact Or.inl (congrArg Fin.val output).symm
  have card := Finset.card_le_card cover
  have ins := Finset.card_insert_le chosen.val seen
  have seen_le : seen.card ≤ trace.length := by
    exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  simp only [Nat.card_Ioo, Nat.sub_zero] at card
  change m ≤ trace.length + 2
  omega

/-- Known fixed-range barrier, proved here in the adaptive value-query model.
There is deliberately no theorem asserting this for every DSIC mechanism. -/
theorem maximalInRange_query_bound {m budget : ℕ}
    (p : Query.Program (ValueQuestion 2 m) ℝ (Outcome 2 m) budget)
    {α : ℝ} (better : 1 / 2 < α)
    (approx : Approximates (fun v => (induced p v).allocation) α)
    (mir : MaximalInRange (fun v => (induced p v).allocation)) :
    m ≤ (p.queries (oracle (linearProfile m))).length + 2 :=
  split_comparison_query_bound p (maximalInRange_compares_splits better approx mir)

theorem maximalInRange_budget_bound {m budget : ℕ}
    (p : Query.Program (ValueQuestion 2 m) ℝ (Outcome 2 m) budget)
    {α : ℝ} (better : 1 / 2 < α)
    (approx : Approximates (fun v => (induced p v).allocation) α)
    (mir : MaximalInRange (fun v => (induced p v).allocation)) : m ≤ budget + 2 := by
  have := maximalInRange_query_bound p better approx mir
  have := p.queries_length_le (oracle (linearProfile m))
  omega

end Dovetail.Mechanisms.MultiUnit
