import Dovetail.Institutions.ParticipatoryBudgeting.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact, capped payments in fixed voter order. These are virtual balances used
by the approval allocator, not transfers by the settlement service. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators

/-- Indexed payment specification. The allocator uses the list implementation
below: evaluating nested `Fin.cons` functions repeatedly is expensive. -/
def cappedPayments : (n : ℕ) → (Fin n → ℚ) → ℚ → (Fin n → ℚ)
  | 0, _, _ => Fin.elim0
  | n + 1, cap, due =>
    let paid := min (cap 0) due
    Fin.cons paid (cappedPayments n (fun i => cap i.succ) (due - paid))

theorem cappedPayments_spec (n : ℕ) (cap : Fin n → ℚ) (due : ℚ)
    (nonnegative : ∀ i, 0 ≤ cap i) (due_nonnegative : 0 ≤ due) :
    (∀ i, 0 ≤ cappedPayments n cap due i ∧ cappedPayments n cap due i ≤ cap i) ∧
    (∑ i, cappedPayments n cap due i) = min due (∑ i, cap i) := by
  induction n generalizing due with
  | zero => simpa using due_nonnegative
  | succ n ih =>
    have rest_nonneg : 0 ≤ due - min (cap 0) due := sub_nonneg.mpr (min_le_right _ _)
    obtain ⟨bounds, total⟩ := ih (fun i => cap i.succ) (due - min (cap 0) due)
      (fun i => nonnegative i.succ) rest_nonneg
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨le_min (nonnegative 0) due_nonnegative, min_le_left _ _⟩
      · exact bounds j
    · simp only [cappedPayments, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, total]
      have rest := Finset.sum_nonneg (s := Finset.univ)
        (f := fun i : Fin n => cap i.succ) (fun i _ => nonnegative i.succ)
      rcases le_total due (cap 0) with h | h
      · rw [min_eq_right h, sub_self, min_eq_left rest,
          min_eq_left (by linarith : due ≤ cap 0 + ∑ i : Fin n, cap i.succ)]
        ring
      · rw [min_eq_left h]
        rcases le_total (due - cap 0) (∑ i : Fin n, cap i.succ) with h' | h'
        · rw [min_eq_left h', min_eq_left (by linarith : due ≤ cap 0 + ∑ i : Fin n, cap i.succ)]
          ring
        · rw [min_eq_right h', min_eq_right (by linarith : cap 0 + ∑ i : Fin n, cap i.succ ≤ due)]

/-- Materialized linear traversal, used by the executable allocator. -/
def cappedPaymentList : List ℚ → ℚ → List ℚ
  | [], _ => []
  | cap :: rest, due =>
    let paid := min cap due
    paid :: cappedPaymentList rest (due - paid)

@[simp] theorem cappedPaymentList_length (cap : List ℚ) (due : ℚ) :
    (cappedPaymentList cap due).length = cap.length := by
  induction cap generalizing due with
  | nil => rfl
  | cons cap rest ih => simp [cappedPaymentList, ih]

/-- The fast traversal computes exactly the indexed specification. -/
theorem cappedPaymentList_ofFn (n : ℕ) (cap : Fin n → ℚ) (due : ℚ) :
    cappedPaymentList (List.ofFn cap) due = List.ofFn (cappedPayments n cap due) := by
  induction n generalizing due with
  | zero => simp [cappedPaymentList]
  | succ n ih => simp [List.ofFn_succ, cappedPaymentList, cappedPayments, ih]

/-- The scalar potential inequality underlying residual-budget fairness. -/
theorem residual_potential_step (a b t x p : ℚ) (ha : 1 < a)
    (hpay : a * p ≤ b) (ht : a * x ≤ t) :
    b * t / a ≤ (b - p) * (t - x) / (a - 1) + x * p := by
  have a_pos : 0 < a := by linarith
  have a1_pos : 0 < a - 1 := by linarith
  have identity : (b - p) * (t - x) / (a - 1) + x * p - b * t / a =
      (b - a * p) * (t - a * x) / (a * (a - 1)) := by
    field_simp [ne_of_gt a_pos, ne_of_gt a1_pos]
    ring
  have prod : 0 ≤ (b - a * p) * (t - a * x) :=
    mul_nonneg (sub_nonneg.mpr hpay) (sub_nonneg.mpr ht)
  have positive := div_nonneg prod (le_of_lt (mul_pos a_pos a1_pos))
  rw [← identity] at positive
  linarith

end Dovetail.Institutions.ParticipatoryBudgeting
