import Dovetail

/-! Regression obligations for the reviewed threat/refinement/privacy adapters.
These are positive and negative semantic claims, rather than snapshots of types. -/
namespace DovetailAuditExtensionTests
open Dovetail
open Examples.AuditExtensions

theorem extra_secret_port_rejected :
    ¬ Nonempty (Protocol.OpenRefinement Ports.leakingService Ports.secretFreeService) :=
  Ports.debug_prevents_refinement

theorem safe_retry_is_not_liveness :
    Temporal.Always (fun s : Retry.State => s.1 = 0) Retry.foreverRetry ∧
      ¬ Temporal.Eventually (fun s : Retry.State => 0 < s.1) Retry.foreverRetry :=
  ⟨Retry.foreverRetry_safe, Retry.foreverRetry_no_completion⟩

theorem directed_adjacency_cannot_supply_symmetric_package :
    ¬ ∃ A : Dovetail.Privacy.Adjacency Bool, A.neighbors = Privacy.oneWay := by
  rintro ⟨A, eq⟩
  exact Privacy.not_symmetric (eq ▸ A.symmetric)

theorem empty_adjacency_rejected :
    ¬ ∃ A : Dovetail.Privacy.Adjacency Bool, ∀ x y, ¬ A.neighbors x y := by
  rintro ⟨A, empty⟩
  obtain ⟨x, y, adjacent, _⟩ := A.meaningful
  exact empty x y adjacent

theorem no_private_alternatives_rejected {n : ℕ} {M : Verification.Model n}
    {T : Verification.ThreatContext M} (R : Dovetail.Privacy.ReleasePolicy T)
    (sameSecret : ∀ x ∈ T.types, ∀ y ∈ T.types, R.secret x = R.secret y) : False := by
  obtain ⟨_, _, x, y, _, hx, hy, _, _, different⟩ := R.meaningful
  exact different (sameSecret x hx y hy)

theorem leaking_bit_rejected_by_machine_class :
    ¬ Dovetail.Privacy.bitEncoding.Indistinguishable
      (fun _ => PMF.pure true) (fun _ => PMF.pure false) :=
  Dovetail.Privacy.leaked_bit_not_private

theorem survey_candidate_has_requested_privacy :
    Requests.BinarySurvey.neighbors.DifferentialPrivacy (Real.log 3) 0
      (fun input => (Examples.UseCases.RandomizedResponse.arena.run (fun _ => input)
        Examples.UseCases.RandomizedResponse.honest
        Examples.UseCases.RandomizedResponse.environment 1).map History.current) :=
  Requests.BinarySurvey.candidate_privacy _ (fun input =>
    Examples.UseCases.RandomizedResponse.actual_arena (fun _ => input))

/-- Observable inactive rounds cannot be silently dropped from an adaptive log. -/
theorem inactive_observation_retained {n : ℕ} (M : Protocol.Adaptive.Machine n)
    {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (w w' : M.World Memory)
    (supported : w' ∈ (M.next T attack environment w).support) :
    w.transcript.length < w'.transcript.length := by
  obtain ⟨tail, eq⟩ := M.next_records_observation T attack environment w w' supported
  simp [eq]

/-- Disabled deviations cannot establish the default incentive property. -/
theorem disabled_deviation_rejected {n : ℕ} {M : Verification.Model n}
    (T : Verification.ThreatContext M) (history : M.arena.Hist)
    (inactive : T.active history = false) (ε : ℝ) : ¬ T.Incentive ε := by
  intro claim
  have enabled := congrFun claim.1 history
  rw [inactive] at enabled
  exact Bool.false_ne_true enabled

/-- Native interpretation is tested independently of mathematical PMFs. -/
example : (Protocol.Executable.runTape Protocol.Executable.randomBitCode [] 4
    (Resources.initialConfig []) [1, 0, 0, 0]).result = some true := by decide +kernel

/-- Zero fuel is visibly unfinished rather than silently accepted as false. -/
example : (Protocol.Executable.runTape Protocol.Executable.randomBitCode [] 0
    (Resources.initialConfig []) []).result = none := rfl

end DovetailAuditExtensionTests
