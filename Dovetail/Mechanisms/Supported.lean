import Dovetail.Mechanisms.Equilibrium

/-! Some recommendations are best responses only on a prior's support. Keep the
support premise explicit; never strengthen such a result to ex-post incentives
at impossible type profiles. Deviations still include randomized private memory. -/
noncomputable section
namespace Dovetail.Mechanisms.Sealed
open scoped Classical
variable {n : ℕ} {M : Sealed n}

def ReportNashAt (M : Sealed n) (values : M.arena.Types) : Prop := ∀ i alternative,
  M.reportUtility values (Function.update (M.honestReports values) i alternative) i ≤
    M.reportUtility values (M.honestReports values) i

def Setup.SupportedMemoryIncentive (S : M.Setup) : Prop :=
  S.model.SupportedIncentive (fun _ => .silence) 0

theorem Setup.supported_memory_incentive (S : M.Setup)
    (equilibrium : ∀ values ∈ S.prior.support, M.ReportNashAt values) : S.SupportedMemoryIncentive := by
  refine ⟨le_rfl, S.prior.support_nonempty, ?_⟩
  intro values supported η hη i Memory attack
  have env : η = M.service := hη
  subst η
  refine ⟨Probability.bounded_summable _ _ S.bound
    (fun w => M.terminal_bounded S.bound S.bound_nonnegative S.utility_bounded values
      (History.current w.1) i), ?_⟩
  change _ ≤ (S.model.context.game values M.service (by rfl)).payoff M.honest i + 0
  rw [S.honest_payoff, add_zero]
  apply Probability.expectation_upper
  intro w hw
  obtain ⟨closed, admitted⟩ := M.coalition_settled values attack w hw
  let s := History.current w.1
  have reports : s.reports = Function.update (M.honestReports values) i (s.reports i) := by
    funext j
    by_cases eq : j = i
    · subst j; simp
    · simp [Function.update_of_ne eq, admitted j eq, s]
  have bound := equilibrium values supported i (s.reports i)
  rw [← reports] at bound
  have terminal : M.terminalUtility values s i ≤ M.reportUtility values (M.honestReports values) i := by
    simpa [terminalUtility, outcome, closed, reportUtility, s] using bound
  exact Rat.cast_le.mpr terminal
end Dovetail.Mechanisms.Sealed
