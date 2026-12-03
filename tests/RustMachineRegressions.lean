import Dovetail.Protocol.AuditBackend
import Dovetail.Protocol.RustMachineProcess
import Dovetail.Protocol.RustSource
import Dovetail.Examples.RustAuction
import Dovetail.Protocol.ControllerRefinement
import Lean

open Dovetail.Protocol.RustMachine

example : (Expr.binary .add (.constant 18446744073709551615) (.constant 1)).eval [] = none := by decide
example : (Expr.binary .sub (.constant 0) (.constant 1)).eval [] = none := by decide
example : (Expr.binary .div (.constant 1) (.constant 0)).eval [] = none := by decide
example : (Expr.binary .and (.constant 0) (.binary .div (.constant 1) (.constant 0))).eval [] = some 0 := by decide

private def source : List Instruction := [.call .recv [.constant 0] 0 1, .halt (.register 0)]
private def initial : State := ⟨0, [0], .running, false⟩

example : (run source initial [.tick, .tick, .reply 42, .tick]).status = .returned 42 := by decide
example : (run source initial [.tick, .cancel, .reply 42, .tick]).status = .cancelled := by decide
example : (run source initial [.reply 42]).status = .fault 3 := by decide
example : action initial (step source initial .tick) = some ⟨.recv, [0]⟩ := by decide
example : action (step source initial .tick) (run source initial [.tick, .tick]) = none := by decide
example : (run [.set 2 (.constant 7) 0] initial [.tick]).status = .fault 1 := by decide
example : Certificate source (source.map encode) := decode_program source
example (startStates : Nat → State) :
    objectProcess (source.map encode) startStates = process source startStates :=
  process_correspondence (decode_program source) startStates
example : ¬ Certificate source [encode (.call .send [.constant 0, .constant 8] 0 1), encode (.halt (.register 0))] := by decide

/- keep: Audit all new safe declarations, rather than just the public theorem names. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut state : NameSet × NameSet := ({}, {})
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let fromModule := match env.getModuleIdxFor? name with
      | none => false
      | some index => #[`Dovetail.Protocol.RustMachine,
          `Dovetail.Protocol.RustMachineProcess, `Dovetail.Protocol.RustSource,
          `Dovetail.Examples.RustAuction, `Dovetail.Protocol.ControllerRefinement].contains env.header.moduleNames[index.toNat]!
    if fromModule && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, next) => state := next
      for ax in state.2.toArray do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      count := count + 1
  logInfo m!"Rust machine axiom audit passed for {count} declarations."
