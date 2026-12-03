import Blanc.Lift.TreePredicate
import Blanc.CompiledFixedInvariance

/-! Log preservation for the closed instruction subset used by constructors and getters. -/

namespace DovetailEthereum.LogPreserving

open Jaune Blanc Blanc.Lift
open scoped LogOutputHinv

/-- The non-logging instructions admitted by the ballot's constructor and getters. -/
def instruction : Ninst → Bool
  | .push _ _ => true
  | .reg regular => match regular with
    | .add | .mul | .sub | .div | .lt | .gt | .slt | .eq | .iszero | .and | .or | .not
    | .shl | .shr | .calldataload | .calldatasize | .caller | .callvalue | .chainid
    | .codesize | .codecopy | .pop | .mload | .mstore | .sload | .sstore | .pc
    | .dup _ | .swap _ => true
    | _ => false
  | _ => false

/-- Every admitted successful instruction preserves the complete log list. -/
theorem instruction_logs {environment : Sevm} {before after : Devm} {step : Ninst}
    (admitted : instruction step = true) (executed : Ninst.Run environment before step after) :
    after.logs = before.logs := by
  cases step with
  | reg regular =>
    obtain ⟨pc, run⟩ := of_run_reg executed
    cases regular <;> simp only [instruction] at admitted
    all_goals try exact absurd admitted (by decide +kernel)
    all_goals try exact (Rinst.Hinv.inv (f := Devm.logs) run).symm
    case slt =>
      simp only [Rinst.run, Rinst.runCore] at run
      exact (Devm.diffBurn_of_applyBinary run).choose_spec.choose_spec.logs.symm
    case codesize =>
      simp only [Rinst.run, Rinst.runCore] at run
      exact (Devm.pushBurn_of_pushItem run).logs.symm
    case pc =>
      simp only [Rinst.run, Rinst.runCore] at run
      exact (Devm.pushBurn_of_pushItem run).logs.symm
    case chainid =>
      simp only [Rinst.run, Rinst.runCore] at run
      split at run
      · exact (Devm.pushBurn_of_pushItem run).logs.symm
      · cases run
    case dup =>
      simp only [Rinst.run, Rinst.runCore] at run
      obtain ⟨middle, burn, run⟩ := Except.bind_eq_ok run
      split at run
      · cases run
      · exact ((Devm.burn_of_chargeGas burn).logs.trans (Devm.push_of_push run).logs).symm
    case codecopy =>
      simp only [Rinst.run, Rinst.runCore] at run
      obtain ⟨⟨offset, a⟩, popA, run⟩ := Except.bind_eq_ok run
      obtain ⟨⟨start, b⟩, popB, run⟩ := Except.bind_eq_ok run
      obtain ⟨⟨size, c⟩, popC, run⟩ := Except.bind_eq_ok run
      obtain ⟨d, burn, run⟩ := Except.bind_eq_ok run
      obtain ⟨_, aLogs⟩ := Devm.pop_of_popToNat popA
      obtain ⟨_, bLogs⟩ := Devm.pop_of_popToNat popB
      obtain ⟨_, cLogs⟩ := Devm.pop_of_popToNat popC
      cases run
      exact (aLogs.logs.trans (bLogs.logs.trans (cLogs.logs.trans (Devm.burn_of_chargeGas burn).logs))).symm
  | push _ _ => exact (Ninst.Hinv.inv (f := Devm.logs) executed).symm
  | exec _ => cases admitted
  | dupn _ => cases admitted
  | swapn _ => cases admitted
  | exchange _ => cases admitted

/-- The admitted terminals exclude SELFDESTRUCT and preserve logs on successful halts. -/
theorem terminal_logs {environment : Sevm} {before after : Devm} {step : Linst}
    (admitted : (step != .selfdestruct) = true)
    (executed : Linst.Run environment before step (.ok after)) : after.logs = before.logs := by
  cases step <;> first
    | exact absurd admitted (by decide +kernel)
    | exact (Linst.Hinv.inv (f := Devm.logs) (g := Devm.logs) executed).symm

/-- Check the fixed non-logging instruction subset throughout a recovered tree. -/
def tree : SFunc → Bool := SFunc.stepsLastsSatisfy instruction (· != .selfdestruct)

/-- A closed set of admitted entries preserves logs through the actual successful run. -/
theorem run_logs {program : List SFunc} {entries : List Nat} {environment : Sevm}
    {before : Devm} {entry : SFunc} {outcome : Outcome}
    (closed : ClosedEntrySet tree program entries = true)
    (admitted : tree entry = true) (refs : entry.refs.all (· ∈ entries) = true)
    (executed : SFunc.Run program environment before entry outcome) : outcome.devm.logs = before.logs :=
  SFunc.Run.observation_eq Devm.logs instruction (· != .selfdestruct)
    (fun h => h.logs.symm) (fun h => h.logs.symm) instruction_logs terminal_logs rfl closed admitted refs executed

end DovetailEthereum.LogPreserving
