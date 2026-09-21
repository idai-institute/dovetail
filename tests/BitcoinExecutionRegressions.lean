import Dovetail.Consensus.Bitcoin.Concrete
import Lean.Util.CollectAxioms

/-! Concrete Script semantics regressions. Small computations use kernel
reduction; signature fixtures run separately against independent generators. -/
namespace Dovetail.Tests.BitcoinExecution
open Consensus.Bitcoin Script

def transaction : Transaction := ⟨1, [], [], 0⟩
def context : Context := ⟨transaction, 0, [], {}, .base, {}⟩
def tapContext : Context := {context with version := .tapscript}

theorem true_script_accepts : verify context [] [0x51] [] = true := by decide
theorem altstack_does_not_cross_scripts : verify context [0x51, 0x6b] [0x6c] [] = false := by decide
theorem disabled_opcode_fails_in_inactive_branch :
    verify context [] [0, 0x63, 0x7e, 0x68, 0x51] [] = false := by decide

theorem arithmetic_result_can_exceed_next_operand_limit :
    truth [0xfe, 0xff, 0xff, 0xff, 0] = true ∧
    number 4 false [0xfe, 0xff, 0xff, 0xff, 0] = none := by decide

theorem op_success_precedes_all_stack_limits (stack : List Bytes) (budget : ℕ) :
    executeWitness tapContext [0x50] stack budget = true := by
  have tag : (Version.tapscript == Version.tapscript) = true := by decide
  simp [executeWitness, tapContext, context, scanSuccess, getOp, successOpcode, tag]

theorem malformed_before_op_success_rejects :
    executeWitness tapContext [0x4c, 2, 0x50] [] = false := by decide

theorem future_key_still_pays_signature_budget :
    checkSig tapContext [] {budget := 50} [1] [1] = some (true, {budget := 0}) ∧
    checkSig tapContext [] {budget := 49} [1] [1] = none := by decide

theorem empty_signature_spends_no_budget_and_is_false :
    checkSig tapContext [] {} [] (List.replicate 32 1) = some (false, {}) := by decide

theorem concrete_checker_accepts_true :
    let key : OutPoint := (⟨1, by decide⟩, 0)
    let tx : Transaction := ⟨1, [⟨key, [], 0xffffffff, []⟩], [⟨90, [0x51]⟩], 0⟩
    let coin : Coin := ⟨⟨100, [0x51]⟩, 0, false⟩
    Concrete.primitives.scripts 800000 0 ⟨0, by decide⟩ [(key,coin)] tx 0 coin = true := by decide

theorem single_exception_has_constant_digest_without_message (tx : Transaction) (index : ℕ)
    (code : Bytes) (hi : index < tx.inputs.length) (ho : tx.outputs.length ≤ index) :
    SigHash.legacy tx index code 3 = some SigHash.oneHash ∧
    SigHash.legacyPreimage tx index code 3 = none :=
  ⟨SigHash.legacy_single_bug tx index code 3 hi (by decide) ho,
    SigHash.legacy_single_no_message tx index code 3 (by decide) ho⟩

#print axioms Script.tapscript_signature_checked
#print axioms Script.runFuel_iff
#print axioms Script.verify_unspendable
#print axioms Concrete.every_program_supply
end Dovetail.Tests.BitcoinExecution

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked := 0
  let mut state : Lean.CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    if (`Dovetail.Tests.BitcoinExecution).isPrefixOf name && !info.isUnsafe then
      let (_, nextState) := ((Lean.CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected concrete execution regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Bitcoin concrete execution regression audit passed for {checked} declarations."
