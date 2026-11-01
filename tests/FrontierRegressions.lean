import Dovetail.Examples.ReliableBroadcastIntegration
import Dovetail.Examples.CombinatorialAuctionAssumptions
import Dovetail.Examples.PrivateSelectionAssumptions
import Dovetail.Protocol.AuditBackend

namespace FrontierRegressions
open Dovetail
open Consensus.ReliableBroadcast

/-- Compile the same input trace through actual participant handlers. -/
theorem actor_trace : Programs.run Scenarios.malicious initial Scenarios.recoveredScript =
    PMF.pure (execute Scenarios.malicious Scenarios.recoveredScript) :=
  Programs.run_refines _ _ _

def largePayload : Config 7 Nat := ⟨9001, 0, 123456789, {5, 6}, 2, fun _ => true⟩

theorem no_finite_alphabet_needed : Fair (CountableSchedules.fairRun largePayload) :=
  CountableSchedules.fairRun_fair _

def sessions : Bool → Config 4 Bool := fun b => {Scenarios.correct with session := if b then 11 else 12}

theorem no_cross_session_inbox_write (s : Bool → State 4 Bool) :
    Sessions.sharedReceive sessions s false 1 (message (sessions true) 0 .echo true) = s := by
  simp [Sessions.sharedReceive, sessions, message]

theorem restart_no_rollback (s : Protocol.Async.Suspension.Machine (State 4 Bool) (Fin 4)) :
    (Protocol.Async.Suspension.transition (step Scenarios.correct) (Recovery.owner Scenarios.correct)
      (Protocol.Async.Suspension.transition (step Scenarios.correct) (Recovery.owner Scenarios.correct) s (.crash 1)) (.restart 1)).durable = s.durable := rfl

/-- Symbolic bundle complementarities, with a much larger instance than the demo. -/
theorem arbitrary_bundle_reports (M : Optimization.Menu (Mechanisms.Combinatorial.Assignment 19 12))
    (v r : Fin 19 → Mechanisms.Combinatorial.Valuation 12) (i : Fin 19) (lie : Mechanisms.Combinatorial.Valuation 12) :
    Mechanisms.Combinatorial.payoff M (Mechanisms.Combinatorial.values v)
      (Mechanisms.Combinatorial.values (Function.update r i lie)) i ≤
    Mechanisms.Combinatorial.payoff M (Mechanisms.Combinatorial.values v)
      (Mechanisms.Combinatorial.values (Function.update r i (v i))) i :=
  Mechanisms.Combinatorial.bundle_truthfulness _ _ _ _ _

open Privacy.PrivateSelection

theorem gentle_privacy (q : Query String 12) :
    Properties.DifferentialPrivacy Scenarios.gentle.epsilon 0 (adjacent (N := 100))
      (rationalAnswer Scenarios.gentle q) := rational_privacy _ _

theorem hostile_client (p : Protocol.Program (API String 12) Nat) :
    Properties.DifferentialPrivacy
      (Output := Protocol.PrivateService.State (Query String 12) (Fin 12) × Nat)
      (5 * Scenarios.gentle.epsilon) 0 (adjacent (N := 100))
      (fun input => Protocol.Program.run (service Scenarios.gentle input 5) p) := by
  exact client_privacy Scenarios.gentle 5 p

theorem no_budget_refill (input : Database 100 String) (q : Query String 12) :
    (service Scenarios.gentle input 5).invoke q ⟨0, []⟩ = PMF.pure (⟨0, [(q, none)]⟩, none) := rfl

#print axioms actor_trace
#print axioms no_finite_alphabet_needed
#print axioms no_cross_session_inbox_write
#print axioms restart_no_rollback
#print axioms arbitrary_bundle_reports
#print axioms gentle_privacy
#print axioms hostile_client
#print axioms no_budget_refill
end FrontierRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `FrontierRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected frontier regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Frontier regression audit passed for {checked} declarations."
