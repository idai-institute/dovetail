import Dovetail.Examples.UseCases.CongestionRouting
import Dovetail.Examples.UseCases.PeerPrediction
import Dovetail.Examples.UseCases.FacilityLocation
import Dovetail.Examples.UseCases.CommitteeHandoverTrace
import Dovetail.Examples.UseCases.RandomizedResponse
import Dovetail.Protocol.AuditBackend

namespace DovetailUseCaseTests
open Dovetail Dovetail.Examples.UseCases
open Mechanisms

/-- Nash against recommended opponents must not be strengthened to dominance. -/
theorem routing_is_not_dominant : ¬ CongestionRouting.mechanism.Dominant := by
  intro claim
  have bad : (-3 : ℚ) ≤ -5 := claim (fun _ => ()) ![none, some true, some true] 0 (some false)
  norm_num at bad

/-- A prior-supported incentive claim must not silently gain impossible types. -/
theorem agreement_not_ex_post : ¬ PeerPrediction.mechanism.ReportNash := by
  intro claim
  have bad : (1 : ℚ) ≤ 0 := claim ![true, false] 0 (some false)
  norm_num at bad

theorem opposite_signals_excluded : ![true, false] ∉ PeerPrediction.prior.support := by
  intro supported
  obtain ⟨signal, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  have first := congrFun eq (0 : Fin 2)
  have second := congrFun eq (1 : Fin 2)
  have h0 : signal = true := by simpa using first
  have h1 : signal = false := by simpa using second
  cases h0.symm.trans h1

/-- Binding enrollment is not an available zero-utility outside option. -/
theorem facility_not_zero_outside_IR : ¬ FacilityLocation.mechanism.IndividuallyRational := by
  intro claim
  have bad : (0 : ℚ) ≤ -4 := claim (![0,4,4] : Fin 3 → Fin 5) 0
  norm_num at bad

/-- Valid new-committee signatures alone cannot manufacture an installed checkpoint. -/
theorem new_only_signers_cannot_install :
    (Consensus.Reconfiguration.invoke CommitteeHandover.splitTrace5 3
      (.installJoint 7 false [2,3])).installed 3 = none := by decide +kernel

/-- A checked finite script implies its actual DSL state/result law. -/
theorem handover_trace_runs_in_DSL :
    Protocol.Program.run Consensus.Reconfiguration.service
      (Consensus.Reconfiguration.program (CommitteeHandover.handover true)) =
      PMF.pure (CommitteeHandover.trueTrace6, ()) := CommitteeHandover.trueTrace.interpreter_eq

/-- A stopped service does not inherit the enabled-round settlement theorem. -/
theorem disabled_round_does_not_close :
    (FacilityLocation.mechanism.transition FacilityLocation.mechanism.initial false
      (fun _ => .submit (4 : Fin 5))).phase = .admission := rfl

/-- Adaptive-memory privacy is exposed at the precise pre-settlement horizon. -/
theorem coalition_privacy_uses_release_boundary (C : Set (Fin 3)) :
    FacilityLocation.setup.model.ConfidentialUntil 2 C (fun _ _ => True)
      (fun _ => true) (fun _ => .silence) := FacilityLocation.setup.active_privacy C
end DovetailUseCaseTests

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailUseCaseTests && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected use-case regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Use-case regression audit passed for {checked} declarations."
