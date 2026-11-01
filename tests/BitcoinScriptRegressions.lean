import Dovetail.Consensus.Bitcoin.Scenarios
import Dovetail.Consensus.Bitcoin.ScriptNumbers
import Dovetail.Consensus.Bitcoin.ScriptHash
import Lean.Util.CollectAxioms
import Dovetail.Protocol.AuditBackend

/-! Script decoding and resource accounting regressions. The Core counting
examples are translated from the pinned v30.0 sigopcount_tests.cpp. These tests
do not claim that placeholder keys, hashes or signatures authorize spending. -/
namespace Dovetail.Tests.BitcoinScript
open Consensus.Bitcoin Script Sigops

def flags : Flags := {}
def disabled : Flags := {p2sh := false, witness := false, taproot := false}
def hashScript : Bytes := [0xa9, 20] ++ List.replicate 20 0 ++ [0x87]
def keyProgram : Bytes := [0, 20] ++ List.replicate 20 0
def scriptProgram : Bytes := [0, 32] ++ List.replicate 32 0
def push (bs : Bytes) : Bytes := UInt8.ofNat bs.length :: bs
def input (sig : Bytes := []) (wit : List Bytes := []) : Input :=
  ⟨(Scenarios.digest 1, 0), sig, 0xffffffff, wit⟩
def coin (script : Bytes) : Coin := ⟨⟨100, script⟩, 0, false⟩
def spending (sig : Bytes := []) (wit : List Bytes := []) : Transaction :=
  ⟨1, [input sig wit], [⟨90, []⟩], 0⟩

theorem pushed_opcodes_are_data : count true [3, 0xac, 0xae, 0xaf] = 0 := by decide
theorem malformed_push_stops_after_prefix : count true [0xac, 76, 2, 0xae] = 1 := by decide
theorem huge_push_length_is_rejected : getOp [78, 255, 255, 255, 255, 0xac] = none := by decide
theorem pushdata_widths :
    getOp [76, 1, 0xac, 0xad] = some (⟨76, [0xac]⟩, [0xad]) ∧
    getOp [77, 1, 0, 0xac, 0xad] = some (⟨77, [0xac]⟩, [0xad]) ∧
    getOp [78, 1, 0, 0, 0, 0xac, 0xad] = some (⟨78, [0xac]⟩, [0xad]) := by decide
theorem multisig_accurate_and_legacy : count true [0x52, 0xae] = 2 ∧
    count false [0x52, 0xae] = 20 ∧ count true [0xae] = 20 := by decide
theorem small_integer_last_data : lastPushData [2, 0x52, 0xae, 0x51] = some [] := by decide
theorem non_push_script_has_no_redeem_data : lastPushData [0xac, 2, 0x52, 0xae] = none := by decide

def coreScript : Bytes := [0x51, 20] ++ List.replicate 20 0 ++ [20] ++
  List.replicate 20 0 ++ [0x52, 0xae, 0x63, 0xac, 0x68]
theorem core_count_fixture : count true coreScript = 3 ∧ count false coreScript = 21 := by decide
theorem core_p2sh_fixture : inputCost flags (input (0 :: push coreScript)) (coin hashScript) = 12 := by decide
theorem p2sh_disabled : inputCost disabled (input (push coreScript)) (coin hashScript) = 0 := by decide
theorem core_native_keyhash_fixture : transactionCost flags (spending [] [[], []])
    [((Scenarios.digest 1, 0), coin keyProgram)] = 1 := by decide
theorem core_witness_disabled_fixture : transactionCost disabled (spending [] [[], []])
    [((Scenarios.digest 1, 0), coin keyProgram)] = 0 := by decide
theorem core_wrapped_keyhash_fixture : transactionCost flags (spending (push keyProgram) [[], []])
    [((Scenarios.digest 1, 0), coin hashScript)] = 1 := by decide
theorem core_witness_script_fixture : transactionCost flags (spending [] [[], [], [0x52, 0xaf]])
    [((Scenarios.digest 1, 0), coin scriptProgram)] = 2 := by decide
theorem empty_script_witness : inputCost flags (input [] []) (coin scriptProgram) = 0 := by decide
theorem future_witness_version_cost : inputCost flags (input [] [[0xac]])
    (coin ([0x51, 32] ++ List.replicate 32 0)) = 0 := by decide
theorem coinbase_witness_excluded : transactionCost flags
    {spending [] [[], []] with inputs := [⟨(Scenarios.digest 0, 0xffffffff), [], 0xffffffff, [[], []]⟩]}
    [((Scenarios.digest 0, 0xffffffff), coin keyProgram)] = 0 := by decide

def producer : Transaction := {spending with outputs := [⟨90, scriptProgram⟩], lockTime := 2}
def consumer : Transaction := {spending [] [[0x52, 0xae]] with
  inputs := [⟨(Scenarios.digest 2, 0), [], 0xffffffff, [[0x52, 0xae]]⟩],
  outputs := [⟨80, []⟩], lockTime := 3}
def identify (tx : Transaction) : Digest := Scenarios.digest tx.lockTime.toNat
def parentView : UTXO := [((Scenarios.digest 1, 0), coin [])]

theorem signed_magnitude_boundaries :
    decodeNumber [0x81] = -1 ∧ decodeNumber [0xff] = -127 ∧
    decodeNumber [0x80, 0x80] = -128 ∧ decodeNumber [0x80, 0] = 128 := by decide
theorem sign_extension_minimality :
    minimallyEncoded [0x80, 0] = true ∧ minimallyEncoded [0, 0] = false ∧
    minimallyEncoded [0x80, 0x80] = true ∧ minimallyEncoded [0, 0x80] = false := by decide
theorem five_byte_timelock_number :
    number 5 true [0xff, 0xff, 0xff, 0xff, 0] = some 4294967295 ∧
    number 4 true [0xff, 0xff, 0xff, 0xff, 0] = none := by decide
theorem truth_ignores_numeric_limit :
    truth [1, 0, 0, 0, 0, 0] = true ∧ number 4 false [1, 0, 0, 0, 0, 0] = none := by decide
theorem long_negative_zero : truth (List.replicate 520 0 ++ [0x80]) = false :=
  negative_zero_false 520
theorem hash_widths (bytes : Bytes) :
    (ScriptHash.sha1 bytes).length = 20 ∧ (ScriptHash.ripemd160 bytes).length = 20 ∧
    (ScriptHash.hash160 bytes).length = 20 :=
  ⟨ScriptHash.sha1_length bytes, ScriptHash.ripemd160_length bytes, ScriptHash.hash160_length bytes⟩
theorem same_block_context_changes_cost : transactionCost flags consumer parentView = 0 ∧
    transactionsCost identify flags 101 [producer, consumer] parentView = 2 := by decide
theorem dependent_spends_actually_execute :
    (executeTransactions {Scenarios.primitives with transactionId := identify} initialState 0 (Scenarios.digest 0)
      [producer, consumer] parentView).isSome = true := by decide

theorem bip16_exception_flags :
    (mainnetFlags 170060 ⟨0x00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22, by decide⟩).p2sh = false ∧
    (mainnetFlags 170060 ⟨0x00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22, by decide⟩).witness = false := by decide
theorem taproot_exception_flags :
    (mainnetFlags 709632 ⟨0x0000000000000000000f14c35b2d841e986ab5441de8c585d5ffe55ea1e395ad, by decide⟩).taproot = false ∧
    (mainnetFlags 709632 ⟨0x0000000000000000000f14c35b2d841e986ab5441de8c585d5ffe55ea1e395ad, by decide⟩).witness = true := by decide
theorem historical_flag_boundaries :
    (mainnetFlags 363724 (Scenarios.digest 0)).strictDER = false ∧
    (mainnetFlags 363725 (Scenarios.digest 0)).strictDER = true ∧
    (mainnetFlags 419327 (Scenarios.digest 0)).checkSequence = false ∧
    (mainnetFlags 419328 (Scenarios.digest 0)).checkSequence = true := by decide

#print axioms count_specification
#print axioms execution_sigops
#print axioms connect_sigop_limit
end Dovetail.Tests.BitcoinScript

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if (`Dovetail.Tests.BitcoinScript).isPrefixOf name && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected Script regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Bitcoin Script regression audit passed for {checked} declarations."
