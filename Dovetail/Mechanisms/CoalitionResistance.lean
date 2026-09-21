import Dovetail.Mechanisms.Sealed

/-! Expected-payoff coalition resistance is different from unilateral dominance
and from pointwise resistance of deterministic report profiles. This bridge
connects a proved correlated-report theorem to actual private-memory controllers. -/
noncomputable section
namespace Dovetail.Mechanisms.Sealed
variable {n : ℕ} (M : Sealed n)

def ExpectedReportCoalitionResistance : Prop :=
  ∀ (values : Fin n → M.Private) (C : Set (Fin n)) (X : Type) (p : PMF X)
    (reports : X → Fin n → Option M.Report),
    (∀ x ∈ p.support, ∀ i, i ∉ C → reports x i = M.honestReports values i) →
    ∀ (integrable : ∀ i, Summable (fun x => (p x).toReal * (M.reportUtility values (reports x) i : ℝ))),
    (∀ i ∈ C, (M.reportUtility values (M.honestReports values) i : ℝ) ≤
      Probability.expectation p (fun x => (M.reportUtility values (reports x) i : ℝ)) (integrable i)) →
    ∀ i ∈ C, Probability.expectation p (fun x => (M.reportUtility values (reports x) i : ℝ)) (integrable i) =
      (M.reportUtility values (M.honestReports values) i : ℝ)

namespace Setup
variable {M} (S : M.Setup)

def attackPayoff (values : M.arena.Types) (C : Set (Fin n)) {Memory : Type}
    (attack : M.arena.CoalitionPolicy C Memory) (i : Fin n) : ℝ :=
  M.arena.coalitionPayoff values M.honest M.service attack (fun _ => true) (fun _ => .silence) 2
    (fun h => M.terminalUtility values (History.current h) i)
    (Probability.bounded_summable _ _ S.bound
      (fun w => M.terminal_bounded S.bound S.bound_nonnegative S.utility_bounded values (History.current w.1) i))

/-- Strong Pareto resistance: at least one strict gain and no losses is forbidden.
Coalitions pool information, correlate moves, and carry arbitrary private memory. -/
def ExpectedCoalitionResistance : Prop := ∀ (values : M.arena.Types) (C : Set (Fin n))
    (Memory : Type) (attack : M.arena.CoalitionPolicy C Memory),
    ¬ ((∀ i ∈ C, (M.reportUtility values (M.honestReports values) i : ℝ) ≤ S.attackPayoff values C attack i) ∧
      ∃ i ∈ C, (M.reportUtility values (M.honestReports values) i : ℝ) < S.attackPayoff values C attack i)

theorem expected_coalition_of_reports (report_proof : M.ExpectedReportCoalitionResistance) :
    S.ExpectedCoalitionResistance := by
  intro values C Memory attack ⟨no_harm, i, member, gain⟩
  let p := M.arena.runCoalition values M.honest M.service attack (fun _ => true) (fun _ => .silence) 2
  let reports := fun w : M.arena.CoalitionWorld Memory => (History.current w.1).reports
  have integrable : ∀ j, Summable (fun w => (p w).toReal * (M.reportUtility values (reports w) j : ℝ)) :=
    fun j => Probability.bounded_summable _ _ S.bound (fun w => S.utility_bounded values (M.settle (reports w)) j)
  have equality : ∀ j, S.attackPayoff values C attack j =
      Probability.expectation p (fun w => (M.reportUtility values (reports w) j : ℝ)) (integrable j) := by
    intro j
    unfold attackPayoff Arena.coalitionPayoff Probability.expectation
    apply tsum_congr
    intro w
    by_cases zero : p w = 0
    · change (p w).toReal * _ = (p w).toReal * _
      simp [zero]
    · have closed := (M.coalition_settled values attack w ((PMF.mem_support_iff p w).mpr zero)).1
      change (p w).toReal * (M.terminalUtility values (History.current w.1) j : ℝ) = _
      simp [terminalUtility, outcome, closed, reportUtility, reports]
  have equal := report_proof values C _ p reports
    (fun w possible j outside => (M.coalition_settled values attack w possible).2 j outside)
    integrable (by intro j hj; rw [← equality j]; exact no_harm j hj) i member
  rw [← equality i] at equal
  exact (ne_of_gt gain) equal

end Setup
end Dovetail.Mechanisms.Sealed
