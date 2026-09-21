import Dovetail.Query
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! The unrestricted multi-unit auction research question, with real-valued
monotone valuations and an explicit adaptive value-query interface. Definitions
of the research target are NOT proofs of existence or impossibility. -/
noncomputable section
namespace Dovetail.Mechanisms.MultiUnit
open scoped BigOperators

abbrev Quantity (m : ℕ) := Fin (m + 1)

structure Valuation (m : ℕ) where
  value : Quantity m → ℝ
  zero : value 0 = 0
  monotone : Monotone value

theorem Valuation.nonnegative {m : ℕ} (v : Valuation m) (q : Quantity m) :
    0 ≤ v.value q := by
  simpa only [v.zero] using v.monotone (show (0 : Quantity m) ≤ q from Fin.zero_le q)

abbrev Profile (n m : ℕ) := Fin n → Valuation m

@[ext] structure Allocation (n m : ℕ) where
  quantity : Fin n → Quantity m
  feasible : (∑ i, (quantity i).val) ≤ m

def welfare {n m : ℕ} (v : Profile n m) (a : Allocation n m) : ℝ :=
  ∑ i, (v i).value (a.quantity i)

structure Outcome (n m : ℕ) where
  allocation : Allocation n m
  payment : Fin n → ℝ

abbrev Mechanism (n m : ℕ) := Profile n m → Outcome n m

def utility {n m : ℕ} (v : Valuation m) (o : Outcome n m) (i : Fin n) : ℝ :=
  v.value (o.allocation.quantity i) - o.payment i

/-- All other reports are arbitrary; both truthful and alternative reports range
over every normalized monotone real valuation, without a magnitude bound. -/
def DSIC {n m : ℕ} (M : Mechanism n m) : Prop :=
  ∀ (reports : Profile n m) (i : Fin n) (truth alternative : Valuation m),
    utility truth (M (Function.update reports i alternative)) i ≤
      utility truth (M (Function.update reports i truth)) i

/-- Comparison with every feasible allocation is equivalent to comparison with
the optimum, and does not assume a cost-free optimization oracle. -/
def Approximates {n m : ℕ} (allocate : Profile n m → Allocation n m) (α : ℝ) : Prop :=
  ∀ v a, α * welfare v a ≤ welfare v (allocate v)

abbrev ValueQuestion (n m : ℕ) := Fin n × Quantity m

def oracle {n m : ℕ} (v : Profile n m) (q : ValueQuestion n m) : ℝ :=
  (v q.1).value q.2

def induced {n m budget : ℕ}
    (p : Query.Program (ValueQuestion n m) ℝ (Outcome n m) budget) : Mechanism n m :=
  fun v => p.run (oracle v)

/-- A single polynomial bounds queries uniformly over sizes and valuations.
This is query complexity, not a bound on running time or real-number precision. -/
def queryBudget (coefficient degree n m : ℕ) : ℕ :=
  coefficient * (n + Nat.log2 (m + 1) + 1) ^ degree

/-- OPEN: the existence question as published in the EC 2026 problem collection.
The same tree for a given (n,m) must work on every profile. No fixed-range,
scalability, concavity, or mandatory-full-allocation assumption is included. -/
def BetterThanHalfExists : Prop :=
  ∃ (α : ℝ), 1 / 2 < α ∧ ∃ (coefficient degree : ℕ),
    ∃ (program : (n m : ℕ) → Query.Program (ValueQuestion n m) ℝ
      (Outcome n m) (queryBudget coefficient degree n m)),
    ∀ n m, DSIC (induced (program n m)) ∧
      Approximates (fun v => (induced (program n m) v).allocation) α

/-- A necessary incentive constraint, with payments eliminated. It is not
sufficient for DSIC in this multidimensional domain. -/
theorem DSIC.weak_monotonicity {n m : ℕ} {M : Mechanism n m} (h : DSIC M)
    (reports : Profile n m) (i : Fin n) (v w : Valuation m) :
    v.value ((M (Function.update reports i w)).allocation.quantity i) +
      w.value ((M (Function.update reports i v)).allocation.quantity i) ≤
    v.value ((M (Function.update reports i v)).allocation.quantity i) +
      w.value ((M (Function.update reports i w)).allocation.quantity i) := by
  have hv := h reports i v w
  have hw := h reports i w v
  dsimp [utility] at hv hw
  linarith

end Dovetail.Mechanisms.MultiUnit
