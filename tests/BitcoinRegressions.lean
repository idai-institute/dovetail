import Dovetail.Consensus.Bitcoin.ForkChoice
import Dovetail.Consensus.Bitcoin.InfiniteRace
import Dovetail.Consensus.Bitcoin.HashVectors
import Dovetail.Consensus.Bitcoin.Scenarios
import Dovetail.Consensus.Bitcoin.Wire
import Dovetail.Consensus.Bitcoin.WireRoundtrip
import Dovetail.Protocol.AuditBackend

/-! Expected target values are independent fixtures from Bitcoin Core v30.0
src/test/pow_tests.cpp. Monetary and attack cases exercise actual validators. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Tests.Bitcoin
open Consensus.Bitcoin

theorem regression_01 : retarget 0x1d00ffff (1262152739 - 1261130161) = 0x1d00d86a := by decide
theorem regression_02 : retarget 0x1d00ffff (1233061996 - 1231006505) = 0x1d00ffff := by decide
theorem regression_03 : retarget 0x1c05a3f4 (1279297671 - 1279008237) = 0x1c0168fd := by decide
theorem regression_04 : retarget 0x1c387f6f (1269211443 - 1263163443) = 0x1d00e1fd := by decide
theorem regression_05 : blockWork (decodeCompact 0x1d00ffff).value = 4295032833 := by decide
theorem regression_06 : validTarget powLimit 0x1d80ffff = false := by decide
theorem regression_07 : validTarget powLimit 0x23000001 = false := by decide
theorem regression_08 : validTarget powLimit 0 = false := by decide
theorem regression_09 : (decodeCompact 0x01800001).negative = false := by decide
theorem regression_10 : checkPoW powLimit 0x1d00ffff
    ⟨0x000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f, by decide⟩ = true := by decide
theorem regression_11 : subsidy 209999 = 5000000000 ∧ subsidy 210000 = 2500000000 ∧
    subsidy 6930000 = 0 ∧ subsidy 13440000 = 0 := by decide

def id1 : Digest := ⟨1, by decide⟩
def id2 : Digest := ⟨2, by decide⟩
def coin : Coin := ⟨⟨10, []⟩, 1, true⟩
def wallet : UTXO := [((id1, 0), coin)]
def payment : Transaction := ⟨2, [⟨(id1, 0), [], 0xffffffff, []⟩], [⟨7, []⟩], 0⟩
def identify (_ : Transaction) : Digest := id2
def accept : ScriptChecker := fun _ _ _ => true

theorem regression_12 : applyTransaction identify accept 100 0 payment wallet = none := by decide
theorem regression_13 : (applyTransaction identify accept 101 0 payment wallet).map Prod.snd = some 3 := by decide
theorem regression_14 : applyTransaction identify (fun _ _ _ => false) 101 0 payment wallet = none := by decide
theorem regression_15 : applyTransaction identify accept 101 0 { payment with inputs := payment.inputs ++ payment.inputs }
    wallet = none := by decide
theorem regression_16 : applyTransaction identify accept 101 0 { payment with outputs := [⟨11, []⟩] } wallet = none := by decide
theorem regression_17 : applyTransactions identify accept 101 0 [payment, payment] wallet = none := by decide

theorem regression_18 : isFinal {payment with lockTime := 101, inputs := [⟨(id1, 0), [], 0, []⟩]} 101 0 = false := by decide
theorem regression_19 : isFinal {payment with lockTime := 101, inputs := [⟨(id1, 0), [], 0, []⟩]} 102 0 = true := by decide
theorem regression_20 : isFinal {payment with lockTime := 101} 101 0 = true := by decide

theorem regression_21 : relativeLock 105 0 0 5 coin = true := by decide
theorem regression_22 : relativeLock 5 0 0 5 coin = false := by decide
theorem regression_23 : relativeLock 6 0 0 5 coin = true := by decide
theorem regression_24 : relativeLock 0 1511 1000 0x00400001 coin = false := by decide
theorem regression_25 : relativeLock 0 1512 1000 0x00400001 coin = true := by decide
theorem regression_26 : relativeLock 0 0 99999 0x80000001 coin = true := by decide
theorem regression_27 : checkCoinbaseHeight 227931 [3,0x5b,0x7a,3,0] = true := by decide
theorem regression_28 : checkCoinbaseHeight 227931 [3,0x5c,0x7a,3,0] = false := by decide
theorem regression_29 : heightScript 128 = [2,128,0] := by decide
theorem regression_30 : medianTime [genesis] = genesis.time.toNat := by decide
theorem regression_31 : medianTime [{genesis with time := 30}, {genesis with time := 10}] = 30 := by decide
theorem regression_32 : medianTime [{genesis with time := 30}, {genesis with time := 10},
    {genesis with time := 20}] = 20 := by decide
theorem regression_33 : Encoding.compactSize 252 = [252] ∧ Encoding.compactSize 253 = [253,253,0] ∧
    Encoding.compactSize 65536 = [254,0,0,1,0] := by decide
theorem regression_34 : Encoding.duplicatePair [id1, id1] = true := by decide
theorem regression_35 : Encoding.duplicatePair [id1] = false := by decide
theorem regression_36 : (Encoding.merkleChecked 1 [id1]).1 = id1 := by rfl
theorem regression_37 : Encoding.witnessCommitment 481824
    {Scenarios.blockA with coinbase.inputs :=
      [⟨(Scenarios.digest 0, 0xffffffff), [1,0], 0xffffffff, [[0]]⟩]} = false := by decide

/-- Burning seven satoshis still leaves a fee of three, not ten. -/
theorem regression_38 : applyTransaction identify accept 101 0
    {payment with outputs := [⟨7, [0x6a]⟩]} wallet = some ([], 3) := by decide

/-- Pruning must preserve the original index of the second output. -/
theorem regression_39 : (createOutputs id2 101 false [⟨3, [0x6a]⟩, ⟨4, []⟩]).map Prod.fst =
    [(id2, 1)] := by decide

theorem regression_40 : unspendable ⟨1, 0 :: List.replicate 9999 0⟩ = false ∧
    unspendable ⟨1, 0 :: List.replicate 10000 0⟩ = true := by
  simp only [unspendable, List.head?_cons, List.length_cons, List.length_replicate]
  decide

/-- An OP_RETURN byte inside a data push is not a leading OP_RETURN. -/
theorem regression_41 : unspendable ⟨1, [1, 0x6a]⟩ = false := by decide

theorem regression_42 : takeCoin (id2, 0) (createOutputs id2 101 false [⟨7, [0x6a]⟩]) = none := by decide

theorem regression_43 : Wire.size [253, 252, 0] = none ∧
    Wire.size [254, 255, 255, 0, 0] = none ∧ Wire.size [255, 1, 0, 0, 0, 0, 0, 0, 0] = none := by decide

theorem regression_44 : Wire.decodeTransaction (Encoding.serializeTransaction true payment) = some payment := by decide

def witnessPayment : Transaction := {payment with inputs := payment.inputs.map fun i => {i with witness := [[]]}}
theorem regression_45 : Wire.decodeTransaction (Encoding.serializeTransaction true witnessPayment) =
    some witnessPayment := by decide

theorem regression_46 : Wire.decodeTransaction (Encoding.serializeTransaction true payment ++ [0]) = none := by decide

theorem regression_47 : Wire.decodeTransaction ((Encoding.serializeTransaction true payment).dropLast) = none := by decide

theorem regression_48 : (Wire.submit Scenarios.primitives Scenarios.now
    [Encoding.blockBytes true Scenarios.blockA] initialNode).2 = .adopted := by decide

#print axioms Wire.header_append
#print axioms Wire.every_program_supply_cap

/-- With no attacker and a positive deficit, even the unbounded event has zero measure. -/
theorem regression_49 (z : ℕ) :
    MiningRace.infiniteRace 0 (by simp) (z + 1) MiningRace.everCatchup = 0 := by
  have bound := MiningRace.ever_catchup_bound 0 (by simp) (by norm_num) (z + 1)
  simpa using bound

#print axioms Dovetail.Probability.infinite_ever_bound
#print axioms MiningRace.ever_catchup_bound
#print axioms MiningRace.ever_catchup_lower_bound

theorem regression_50 : Wire.TransactionRepresentable payment := by
  constructor <;> norm_num [payment, Wire.InputRepresentable, Wire.OutputRepresentable, maxMoney]

theorem regression_51 : Wire.TransactionRepresentable witnessPayment := by
  constructor <;> norm_num [witnessPayment, payment, Wire.InputRepresentable, Wire.OutputRepresentable, maxMoney]

/-- Mixed legacy/witness serialization is covered by the generic parser theorem. -/
theorem regression_52 (header : Header) (rest : Bytes) :
    Wire.block (Encoding.blockBytes true ⟨header, payment, [witnessPayment]⟩ ++ rest) =
      some (⟨header, payment, [witnessPayment]⟩, rest) := by
  apply Wire.block_append
  constructor
  · norm_num
  · intro tx ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact regression_50
    · exact regression_51

theorem regression_53 : ¬Wire.TransactionRepresentable {payment with inputs := []} := by
  intro h; exact h.nonempty rfl

theorem regression_54 : ¬Wire.OutputRepresentable ⟨2 ^ 64, []⟩ := by
  norm_num [Wire.OutputRepresentable, maxMoney]

#print axioms Wire.transaction_append
#print axioms Wire.block_append
#print axioms Wire.decodeTransaction_roundtrip
#print axioms Wire.decodeBlock_roundtrip
#print axioms Wire.transaction_encoding_injective
#print axioms Wire.block_encoding_injective

#print axioms transaction_conservation
#print axioms replay_monetary
#print axioms every_program_monetary
#print axioms MiningRace.catchup_bound
#print axioms MiningRace.finite_margin_risk
#print axioms replay_supply_cap
#print axioms Network.all_nodes_supply_cap
#print axioms Encoding.genesis_hash
#print axioms Scenarios.valid_reorganization
end Dovetail.Tests.Bitcoin

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if (`Dovetail.Tests.Bitcoin).isPrefixOf name && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected Bitcoin regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Bitcoin regression audit passed for {checked} declarations."
