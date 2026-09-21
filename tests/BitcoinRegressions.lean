import Dovetail.Consensus.Bitcoin.ForkChoice
import Dovetail.Consensus.Bitcoin.MiningRace

/-! Expected target values are independent fixtures from Bitcoin Core v30.0
src/test/pow_tests.cpp. Monetary and attack cases exercise actual validators. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Tests.Bitcoin
open Consensus.Bitcoin

example : retarget 0x1d00ffff (1262152739 - 1261130161) = 0x1d00d86a := by decide
example : retarget 0x1d00ffff (1233061996 - 1231006505) = 0x1d00ffff := by decide
example : retarget 0x1c05a3f4 (1279297671 - 1279008237) = 0x1c0168fd := by decide
example : retarget 0x1c387f6f (1269211443 - 1263163443) = 0x1d00e1fd := by decide
example : blockWork (decodeCompact 0x1d00ffff).value = 4295032833 := by decide
example : validTarget powLimit 0x1d80ffff = false := by decide
example : validTarget powLimit 0x23000001 = false := by decide
example : validTarget powLimit 0 = false := by decide
example : (decodeCompact 0x01800001).negative = false := by decide
example : checkPoW powLimit 0x1d00ffff
    ⟨0x000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f, by decide⟩ = true := by decide
example : subsidy 209999 = 5000000000 ∧ subsidy 210000 = 2500000000 ∧
    subsidy 6930000 = 0 ∧ subsidy 13440000 = 0 := by decide

def id1 : Digest := ⟨1, by decide⟩
def id2 : Digest := ⟨2, by decide⟩
def coin : Coin := ⟨⟨10, []⟩, 1, true⟩
def wallet : UTXO := [((id1, 0), coin)]
def payment : Transaction := ⟨2, [⟨(id1, 0), [], 0xffffffff, []⟩], [⟨7, []⟩], 0⟩
def identify (_ : Transaction) : Digest := id2
def accept : ScriptChecker := fun _ _ _ => true

example : applyTransaction identify accept 100 0 payment wallet = none := by decide
example : (applyTransaction identify accept 101 0 payment wallet).map Prod.snd = some 3 := by decide
example : applyTransaction identify (fun _ _ _ => false) 101 0 payment wallet = none := by decide
example : applyTransaction identify accept 101 0 { payment with inputs := payment.inputs ++ payment.inputs }
    wallet = none := by decide
example : applyTransaction identify accept 101 0 { payment with outputs := [⟨11, []⟩] } wallet = none := by decide
example : applyTransactions identify accept 101 0 [payment, payment] wallet = none := by decide

example : isFinal {payment with lockTime := 101, inputs := [⟨(id1, 0), [], 0, []⟩]} 101 0 = false := by decide
example : isFinal {payment with lockTime := 101, inputs := [⟨(id1, 0), [], 0, []⟩]} 102 0 = true := by decide
example : isFinal {payment with lockTime := 101} 101 0 = true := by decide

#print axioms transaction_conservation
#print axioms replay_monetary
#print axioms every_program_monetary
#print axioms MiningRace.catchup_bound
#print axioms MiningRace.finite_margin_risk
end Dovetail.Tests.Bitcoin
