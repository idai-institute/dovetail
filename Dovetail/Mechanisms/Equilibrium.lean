import Dovetail.Mechanisms.Sealed

/-! Operational equilibrium transport needs only best responses against the
recommended opponents. Dominant reporting is sufficient, but unnecessarily strong
for routing, resource markets and coordination protocols. -/
noncomputable section
namespace Dovetail.Mechanisms.Sealed
open scoped Classical
variable {n : ℕ} (M : Sealed n)

def ReportNash : Prop := ∀ values i alternative,
  M.reportUtility values (Function.update (M.honestReports values) i alternative) i ≤
    M.reportUtility values (M.honestReports values) i

theorem dominant_implies_reportNash (dominant : M.Dominant) : M.ReportNash := by
  intro values i alternative
  have h := dominant values (M.honestReports values) i alternative
  simpa only [Function.update_eq_self] using h

theorem nash_settled_bound (equilibrium : M.ReportNash) (values : M.arena.Types) (i : Fin n)
    (s : M.State) (closed : s.phase = .closed) (admitted : M.Admitted values {i} s) :
    M.terminalUtility values s i ≤ M.reportUtility values (M.honestReports values) i := by
  have reports : s.reports = Function.update (M.honestReports values) i (s.reports i) := by
    funext j
    by_cases eq : j = i
    · subst j; simp
    · simp [Function.update_of_ne eq, admitted j eq]
  have bound := equilibrium values i (s.reports i)
  rw [← reports] at bound
  simpa [terminalUtility, outcome, closed, reportUtility] using bound

theorem Setup.nash_memory_incentive {M : Sealed n} (S : M.Setup) (equilibrium : M.ReportNash) : S.MemoryIncentive := by
  apply S.memory_incentive_of_bound
  intro values i Memory attack
  apply Probability.expectation_upper
  intro w hw
  obtain ⟨closed, admitted⟩ := M.coalition_settled values attack w hw
  change (M.terminalUtility values (History.current w.1) i : ℝ) ≤ _
  exact Rat.cast_le.mpr (M.nash_settled_bound equilibrium values i _ closed admitted)
end Dovetail.Mechanisms.Sealed
