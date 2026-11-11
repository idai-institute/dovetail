import Dovetail.Consensus.Bitcoin.Concrete
import Dovetail.Consensus.Bitcoin.WireRoundtrip
import Dovetail.Consensus.Bitcoin.ScriptNumberRoundtrip
import Dovetail.Consensus.Bitcoin.TransactionAuthorization
import Lean.Util.CollectAxioms
import Dovetail.Protocol.AuditBackend

/-! Concrete Script semantics regressions. Small computations use kernel
reduction; signature fixtures run separately against independent generators. -/
namespace Dovetail.Tests.BitcoinExecution
open Consensus.Bitcoin Script

def transaction : Transaction := ⟨1, [], [], 0⟩
def context : Script.Context := ⟨transaction, 0, [], {}, .base, {}⟩
def tapContext : Script.Context := {context with version := .tapscript}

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

/-- Serialized versions with the high bit set are unsigned transaction versions,
unlike block-header versions. These cases were absent from Core's Script fixtures. -/
def lockOutpoint : OutPoint := (⟨1, by decide⟩, 0)
def lockCoin : Coin := ⟨⟨100, [0x51]⟩, 419328, false⟩
def lockUTXO : UTXO := [(lockOutpoint, lockCoin)]
def lockTransaction (version sequence : UInt32) : Transaction :=
  ⟨version, [⟨lockOutpoint, [], sequence, []⟩], [⟨90, [0x51]⟩], 0⟩
def lockContext (version sequence : UInt32) : Script.Context :=
  ⟨lockTransaction version sequence, 0, [lockCoin.output], {}, .base, {}⟩

theorem high_bit_versions_enforce_height_locks :
    sequenceValid 419328 0 (fun _ => 0) (lockTransaction 0x80000000 1) lockUTXO = false ∧
    sequenceValid 419328 0 (fun _ => 0) (lockTransaction 0xffffffff 1) lockUTXO = false ∧
    sequenceValid 419329 0 (fun _ => 0) (lockTransaction 0x80000000 1) lockUTXO = true := by decide

theorem high_bit_versions_enforce_time_locks :
    sequenceValid 419328 611 (fun _ => 100) (lockTransaction 0xffffffff 0x400001) lockUTXO = false ∧
    sequenceValid 419328 612 (fun _ => 100) (lockTransaction 0xffffffff 0x400001) lockUTXO = true := by decide

theorem sequence_activation_and_old_versions :
    sequenceValid 419327 0 (fun _ => 0) (lockTransaction 0x80000000 1) lockUTXO = true ∧
    sequenceValid 419328 0 (fun _ => 0) (lockTransaction 0 1) lockUTXO = true ∧
    sequenceValid 419328 0 (fun _ => 0) (lockTransaction 1 1) lockUTXO = true ∧
    sequenceValid 419328 0 (fun _ => 0) (lockTransaction 2 1) lockUTXO = false ∧
    sequenceValid 419328 0 (fun _ => 0) (lockTransaction 0xffffffff 0x80000001) lockUTXO = true := by decide

theorem csv_unsigned_version_and_sequence_checks :
    checkSequence (lockContext 0x80000000 1) 1 = true ∧
    checkSequence (lockContext 0xffffffff 1) 1 = true ∧
    checkSequence (lockContext 1 1) 1 = false ∧
    checkSequence (lockContext 0x80000000 1) 2 = false ∧
    checkSequence (lockContext 0x80000000 0x400001) 1 = false ∧
    checkSequence (lockContext 0x80000000 0x80000001) 1 = false := by decide

theorem csv_script_accepts_high_bit_version :
    verify (lockContext 0x80000000 1) [] [0x51, 0xb2, 0x75, 0x51] [] = true ∧
    verify (lockContext 1 1) [] [0x51, 0xb2, 0x75, 0x51] [] = false := by decide

theorem high_bit_wire_roundtrip :
    Wire.decodeTransaction (Encoding.serializeTransaction true (lockTransaction 0x80000000 1)) =
      some (lockTransaction 0x80000000 1) ∧
    (Encoding.serializeTransaction true (lockTransaction 0x80000000 1)).take 4 = [0, 0, 0, 128] ∧
    Wire.decodeTransaction (Encoding.serializeTransaction true (lockTransaction 0xffffffff 1)) =
      some (lockTransaction 0xffffffff 1) := by decide

theorem block_header_versions_remain_signed :
    versionValid 419328 (0x80000000 : Int32) = false := by decide

/-- Exercise the actual block transaction path without allocating a list of
419328 headers. Rejection holds for every Script/hash implementation and clock. -/
theorem block_execution_rejects_premature_high_version (p : Primitives) (s : ChainState)
    (height : s.headers.length = 419328) (time : ℕ) (hash : Digest) :
    executeTransactions p s time hash [lockTransaction 0x80000000 1] lockUTXO = none := by
  have rejected : sequenceValid s.headers.length (medianTime s.headers) (coinMedianTime s)
      (lockTransaction 0x80000000 1) lockUTXO = false := by
    rw [height]
    rfl
  simp only [executeTransactions, rejected, Bool.not_false, Bool.true_eq, if_true]

def overflowSignature : Bytes :=
  [0x30, 38, 2, 1, 1, 2, 33, 0] ++ Secp256k1.bytes32 Secp256k1.n ++ [1]

theorem overflowing_scalar_is_parsed_as_zero :
    Secp256k1.strictDER overflowSignature = true ∧
    Secp256k1.parseDER overflowSignature.dropLast = some (0, 0) ∧
    signatureEncoding {context with flags := {lowS := true}} overflowSignature [] = true := by decide

theorem overwide_scalar_is_parsed_as_zero :
    Secp256k1.parseDER ([0x30, 38, 2, 33, 1] ++ List.replicate 32 0 ++ [2, 1, 1]) =
      some (0, 0) := by decide

theorem ordinary_high_s_still_rejected :
    let signature := [0x30, 37, 2, 1, 1, 2, 32] ++
      Secp256k1.bytes32 (Secp256k1.n / 2 + 1) ++ [1]
    Secp256k1.strictDER signature = true ∧
    signatureEncoding {context with flags := {lowS := true}} signature [] = false := by decide

theorem malformed_der_still_rejected :
    Secp256k1.parseDER [0x30, 6, 2, 1, 1, 2, 2, 1] = none := by decide

/-- The theorem covers signed values outside all consensus operand limits. -/
theorem large_signed_roundtrip :
    decodeNumber (encodeNumber (-(2 ^ 255 : ℤ))) = -(2 ^ 255 : ℤ) :=
  decodeNumber_encodeNumber _

theorem negative_sign_extension_roundtrip :
    encodeNumber (decodeNumber [0x80, 0x80]) = [0x80, 0x80] :=
  encodeNumber_decodeNumber _ (by decide)

theorem nonminimal_negative_zero_normalizes :
    minimallyEncoded [0, 0x80] = false ∧
    encodeNumber (decodeNumber [0, 0x80]) = [] := by
  constructor
  · decide
  · rw [show decodeNumber [0, 0x80] = 0 by decide]
    simp [encodeNumber, magnitude]

theorem negative_overflow_still_roundtrips_but_is_not_an_operand :
    decodeNumber (encodeNumber (-2147483648)) = -2147483648 ∧
    number 4 true [0, 0, 0, 0x80, 0x80] = none :=
  ⟨decodeNumber_encodeNumber _, by decide⟩

/-- Activation is essential: pre-Taproot witness-v1 spends are unencumbered. -/
theorem key_path_activation_boundary :
    verifyWitness {context with flags.taproot := false} 1 (List.replicate 32 1) false [] = true ∧
    verifyWitness context 1 (List.replicate 32 1) false [] = false := by decide

theorem wrapped_v1_is_outside_key_path_authorization :
    verifyWitness context 1 (List.replicate 32 1) true [] = true := by decide

theorem key_path_rejects_short_signature_with_annex :
    verifyWitness context 1 (List.replicate 32 1) false [[1], [0x50]] = false := by decide

theorem unmarked_second_item_is_not_an_annex (signature : Bytes) :
    ¬ KeyPathWitness [signature, [0x51]] signature (some [0x51]) := by
  intro h
  cases h with
  | withAnnex _ _ marked => contradiction

theorem native_witness_rejects_nonempty_scriptSig (c : Script.Context) (scriptSig key : Bytes)
    (witness : List Bytes) (hw : c.flags.witness = true) (hk : key.length = 32)
    (hs : scriptSig ≠ []) : verify c scriptSig ([0x51, 0x20] ++ key) witness = false := by
  cases h : verify c scriptSig ([0x51, 0x20] ++ key) witness with
  | false => rfl
  | true =>
      exact False.elim (hs (native_witness_checked c scriptSig _ witness 1 key hw
        (by simp [witnessProgram, hk]) h).1)

theorem low_s_overflow_signature_does_not_verify (publicKey message : Bytes) :
    Secp256k1.verifyECDSA publicKey message overflowSignature.dropLast = false := by
  simp only [Secp256k1.verifyECDSA, overflowing_scalar_is_parsed_as_zero.2.1]
  cases Secp256k1.parsePublicKey publicKey <;> simp

#print axioms Script.tapscript_signature_checked
#print axioms Script.runFuel_iff
#print axioms Script.verify_unspendable
#print axioms Concrete.every_program_supply
#print axioms Script.encodeNumber_decodeNumber
#print axioms Script.transaction_keyPath_authorized
end Dovetail.Tests.BitcoinExecution

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if (`Dovetail.Tests.BitcoinExecution).isPrefixOf name && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected concrete execution regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Bitcoin concrete execution regression audit passed for {checked} declarations."
