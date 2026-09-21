import Dovetail.Mechanisms.MultiUnit.RangeBarrier

/-! A sanity-check baseline for TWO bidders: sell all units together by a
second-price auction. It uses two value queries, is DSIC, and obtains exactly
the known one-half boundary in the worst case. It does not solve the open
problem, nor give a one-half guarantee for arbitrary bidder counts. -/
noncomputable section
namespace Dovetail.Mechanisms.MultiUnit
open scoped BigOperators

def lastQuantity (m : ℕ) : Quantity m := ⟨m, by omega⟩

def settleBundle (m : ℕ) (b0 b1 : ℝ) : Outcome 2 m :=
  if b1 ≤ b0 then
    ⟨splitAllocation (lastQuantity m), ![b1, 0]⟩
  else
    ⟨splitAllocation 0, ![0, b0]⟩

def bundledProgram (m : ℕ) : Query.Program (ValueQuestion 2 m) ℝ (Outcome 2 m) 2 :=
  .ask (0, lastQuantity m) fun b0 =>
    .ask (1, lastQuantity m) fun b1 => .done (settleBundle m b0 b1)

def bundled (m : ℕ) : Mechanism 2 m := induced (bundledProgram m)

theorem bundled_run {m : ℕ} (v : Profile 2 m) :
    bundled m v = settleBundle m ((v 0).value (lastQuantity m))
      ((v 1).value (lastQuantity m)) := rfl

theorem bundled_queries {m : ℕ} (v : Profile 2 m) :
    (bundledProgram m).queries (oracle v) = [(0, lastQuantity m), (1, lastQuantity m)] := rfl

theorem utility_bundle_zero {m : ℕ} (v : Valuation m) (b0 b1 : ℝ) :
    utility v (settleBundle m b0 b1) 0 =
      if b1 ≤ b0 then v.value (lastQuantity m) - b1 else 0 := by
  by_cases h : b1 ≤ b0 <;> simp [settleBundle, h, utility, splitAllocation, v.zero]

theorem utility_bundle_one {m : ℕ} (v : Valuation m) (b0 b1 : ℝ) :
    utility v (settleBundle m b0 b1) 1 =
      if b1 ≤ b0 then 0 else v.value (lastQuantity m) - b0 := by
  by_cases h : b1 ≤ b0 <;>
    simp [settleBundle, h, utility, splitAllocation, lastQuantity, v.zero]

theorem bundled_dsic (m : ℕ) : DSIC (bundled m) := by
  intro r i truth alternative
  fin_cases i
  · change utility truth (bundled m (Function.update r 0 alternative)) 0 ≤
      utility truth (bundled m (Function.update r 0 truth)) 0
    simp only [bundled_run, utility_bundle_zero, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    split_ifs <;> linarith
  · change utility truth (bundled m (Function.update r 1 alternative)) 1 ≤
      utility truth (bundled m (Function.update r 1 truth)) 1
    simp only [bundled_run, utility_bundle_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    split_ifs <;> linarith

theorem bundled_individually_rational {m : ℕ} (v : Profile 2 m) (i : Fin 2) :
    0 ≤ utility (v i) (bundled m v) i := by
  fin_cases i
  · change 0 ≤ utility (v 0) (bundled m v) 0
    rw [bundled_run, utility_bundle_zero]
    split_ifs <;> linarith
  · change 0 ≤ utility (v 1) (bundled m v) 1
    rw [bundled_run, utility_bundle_one]
    split_ifs <;> linarith

theorem bundled_nonnegative_payments {m : ℕ} (v : Profile 2 m) (i : Fin 2) :
    0 ≤ (bundled m v).payment i := by
  have h0 := (v 0).nonnegative (lastQuantity m)
  have h1 := (v 1).nonnegative (lastQuantity m)
  rw [bundled_run]
  unfold settleBundle
  split_ifs <;> fin_cases i <;> simp_all

theorem bundled_half (m : ℕ) :
    Approximates (fun v => (bundled m v).allocation) (1 / 2) := by
  intro v a
  change (1 / 2 : ℝ) * welfare v a ≤ welfare v (bundled m v).allocation
  have h0 := (v 0).monotone (show a.quantity 0 ≤ lastQuantity m by
    change (a.quantity 0).val ≤ m; have := (a.quantity 0).isLt; omega)
  have h1 := (v 1).monotone (show a.quantity 1 ≤ lastQuantity m by
    change (a.quantity 1).val ≤ m; have := (a.quantity 1).isLt; omega)
  rw [bundled_run]
  unfold settleBundle
  split_ifs with h
  · simp [welfare, splitAllocation, lastQuantity, Fin.sum_univ_two, (v 1).zero]
    dsimp [lastQuantity] at h0 h1 h
    linarith
  · simp [welfare, splitAllocation, lastQuantity, Fin.sum_univ_two, (v 0).zero]
    dsimp [lastQuantity] at h0 h1 h
    linarith

/-- Two bidders each want one of two units. Bundling delivers welfare one;
the feasible split delivers two. This is a counterexample, not just a missing proof. -/
theorem bundled_not_better_half (α : ℝ) (better : 1 / 2 < α) :
    ¬ Approximates (fun v => (bundled 2 v).allocation) α := by
  intro approx
  let v : Profile 2 2 := splitProfile 1 (by decide) (by decide)
  have h := approx v (splitAllocation 1)
  have opt : welfare v (splitAllocation 1) = 2 := splitProfile_optimum _ _ _
  have got : welfare v (bundled 2 v).allocation = 1 := by
    norm_num [v, bundled_run, settleBundle, welfare, splitAllocation, splitProfile,
      thresholdValue, lastQuantity, Fin.sum_univ_two]
  rw [opt, got] at h
  linarith

end Dovetail.Mechanisms.MultiUnit
