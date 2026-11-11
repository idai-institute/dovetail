import Dovetail.Institutions.ParticipatoryBudgeting.Allocation

/-! Search-work bounds and the exact general-score complexity boundary.
The meter counts calls to the project scan, not seconds or machine instructions.
Its state projection is proved equal to the allocator used by the DSL service. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators
namespace Election
variable {n m : ℕ} (E : Election n m)

/-- The raw score search proposes n thresholds per project bundle. -/
theorem proposal_count (remaining : Voters n) :
    ((subsets m).flatMap fun T => (List.finRange n).map (E.proposal remaining T)).length =
      n * 2 ^ m := by
  simp [subsets, List.length_flatMap, List.map_const', List.length_sublists, Nat.mul_comm, Function.comp_def]

theorem candidate_count_le (remaining : Voters n) :
    (E.candidates remaining).length ≤ n * 2 ^ m := by
  exact (List.length_filter_le _ _).trans_eq (E.proposal_count remaining)

/-- Count one scan each time affordableProject is called. Returning a state and
counter together permits a proof of correspondence with the unmetered program. -/
def residualLevelMetered (E : Election n m) (h : ℕ) :
    ℕ → ResidualState n m → ResidualState n m × ℕ
  | 0, s => (s, 0)
  | fuel + 1, s => match E.affordableProject h s with
    | none => (s, 1)
    | some p =>
      let next := E.residualLevelMetered h fuel (E.buy h s p)
      (next.1, next.2 + 1)

theorem residualLevelMetered_state (h fuel : ℕ) (s : ResidualState n m) :
    (E.residualLevelMetered h fuel s).1 = E.residualLevel h fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases found : E.affordableProject h s <;> simp [residualLevelMetered, residualLevel, found, ih]

/-- Each successful scan adds a fresh project; at most one scan fails per level. -/
theorem residualLevelMetered_work (h fuel : ℕ) (s : ResidualState n m) :
    s.chosen.card + (E.residualLevelMetered h fuel s).2 ≤
      (E.residualLevelMetered h fuel s).1.chosen.card + 1 := by
  induction fuel generalizing s with
  | zero => simp [residualLevelMetered]
  | succ fuel ih =>
    cases found : E.affordableProject h s with
    | none => simp [residualLevelMetered, found]
    | some p =>
      have fresh := (E.affordableProject_some h s p found).1
      have card : (E.buy h s p).chosen.card = s.chosen.card + 1 := by
        simp [Finset.card_insert_of_notMem fresh]
      have next := ih (E.buy h s p)
      simp only [residualLevelMetered, found]
      omega

def residualLevelsMetered (E : Election n m) :
    ℕ → ResidualState n m → ResidualState n m × ℕ
  | 0, s => (s, 0)
  | h + 1, s =>
    let level := E.residualLevelMetered (h + 1) m s
    let rest := E.residualLevelsMetered h level.1
    (rest.1, level.2 + rest.2)

theorem residualLevelsMetered_state (h : ℕ) (s : ResidualState n m) :
    (E.residualLevelsMetered h s).1 = E.residualLevels h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp [residualLevelsMetered, residualLevels, ih, residualLevelMetered_state]

theorem residualLevelsMetered_work (h : ℕ) (s : ResidualState n m) :
    s.chosen.card + (E.residualLevelsMetered h s).2 ≤
      (E.residualLevelsMetered h s).1.chosen.card + h := by
  induction h generalizing s with
  | zero => simp [residualLevelsMetered]
  | succ h ih =>
    have level := E.residualLevelMetered_work (h + 1) m s
    have rest := ih (E.residualLevelMetered (h + 1) m s).1
    simp only [residualLevelsMetered]
    omega

/-- At most 2m scans over the entire run, independent of voter counts, costs and
budget magnitudes. Each scan visits at most the m entries of finRange m. -/
theorem residual_scan_bound :
    (E.residualLevelsMetered m E.residualInitial).2 ≤ 2 * m := by
  have work := E.residualLevelsMetered_work m E.residualInitial
  have card : (E.residualLevelsMetered m E.residualInitial).1.chosen.card ≤ m := by
    simpa using Finset.card_le_univ (E.residualLevelsMetered m E.residualInitial).1.chosen
  have empty : E.residualInitial.chosen.card = 0 := rfl
  rw [empty, zero_add] at work
  omega

theorem residual_affordability_budget :
    m * (E.residualLevelsMetered m E.residualInitial).2 ≤ 2 * m ^ 2 := by
  have bound := Nat.mul_le_mul_left m E.residual_scan_bound
  nlinarith

/-- The meter bounds the approval core actually selected by the service. -/
theorem approval_core_metered (population : 0 < n) (approval : E.IsApproval) :
    (E.residualLevelsMetered m E.residualInitial).1.chosen = E.allocationCore ∧
    (E.residualLevelsMetered m E.residualInitial).2 ≤ 2 * m := by
  refine ⟨?_, E.residual_scan_bound⟩
  simp [allocationCore, population, approval, residualAllocate, residualLevelsMetered_state]

end Election

/-- Even with one voter, exact FJR for general scores requires an optimal
0/1-knapsack bundle. This is a mathematical reduction, not a P≠NP theorem. -/
theorem single_voter_fjr_optimal {m : ℕ} (E : Election 1 m) (W : Projects m)
    (fair : E.FJR W) (T : Projects m) (feasible : E.Feasible T) :
    E.utility 0 T ≤ E.utility 0 W := by
  have cohesive : E.Cohesive Finset.univ T (E.utility 0 T) := by
    refine ⟨Finset.univ_nonempty, ?_, ?_⟩
    · have bound : E.expense T ≤ E.budget := feasible
      simpa using bound
    · intro i _
      have equal : i = 0 := Subsingleton.elim _ _
      simp [equal]
  obtain ⟨i, _, good⟩ := fair Finset.univ T (E.utility 0 T) cohesive
  have equal : i = 0 := Subsingleton.elim _ _
  simpa [equal] using good

end Dovetail.Institutions.ParticipatoryBudgeting
