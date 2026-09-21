import Dovetail.Examples.ReliableBroadcastAssumptions

namespace DovetailReliableBroadcastTests
open Dovetail Dovetail.Consensus.ReliableBroadcast

/-- Network send permission is insufficient: the node must have locally received
messages from distinct identities before becoming READY. -/
theorem local_inbox_required {n : ℕ} {Value : Type} [DecidableEq Value]
    (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value)
    (positive : C.faultBound < n) (empty : s.inbox i = ∅) : step C s (.ready i v) = s := by
  have threshold : ¬ n - C.faultBound ≤ 0 := by omega
  simp [step, ReadyEnabled, voters, empty, threshold]

theorem invalid_payload_rejected {n : ℕ} {Value : Type} [DecidableEq Value]
    (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) (invalid : C.valid v = false) :
    step C s (.echo i v) = s ∧ step C s (.ready i v) = s ∧ step C s (.deliver i v) = s := by
  simp [step, EchoEnabled, ReadyEnabled, DeliverEnabled, invalid]

/-- An actual DSL client returns the same recovered outputs as the reference
interpreter. This tests the final observation, not only transition-fold equality. -/
theorem dsl_recovers :
    (Protocol.Program.run (Protocol.commandService initial (step Scenarios.malicious))
      (Protocol.script Scenarios.recoveredScript)).map (fun out => Scenarios.outputs out.1) =
      PMF.pure [none, some true, some true, some true] := by
  rw [interpreter_eq, PMF.pure_map, Scenarios.recovery_after_equivocation.1]

/-- In particular, the unbounded theorem accepts natural-number payloads and
seven participants with two faults; Bool is only an executable test alphabet. -/
theorem seven_party_natural_payload :
    Correct (⟨12, 0, 42, {5,6}, 2, fun v : ℕ => v != 0⟩ : Config 7 ℕ) :=
  correct _ (by decide)
end DovetailReliableBroadcastTests

open Lean in
run_cmd do
  let env ← Lean.getEnv
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailReliableBroadcastTests && !info.isUnsafe then
      for ax in (← Lean.collectAxioms name) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  logInfo "Reliable-broadcast semantic regressions and axiom audit passed."
