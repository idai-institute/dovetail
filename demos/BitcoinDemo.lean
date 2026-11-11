import Dovetail.Consensus.Bitcoin.Encoding
import Dovetail.Consensus.Bitcoin.Scenarios
import Lean.Data.Json.Basic

open Dovetail.Consensus.Bitcoin
open Dovetail.Consensus.Bitcoin.Scenarios

def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  String.mk [digits[b.toNat / 16]!, digits[b.toNat % 16]!]
def hex (bytes : Bytes) : String := String.join (bytes.map hexByte)
def containsOutput (id : ℕ) (n : Node) : Bool := n.state.utxo.any (fun x => x.1 == (digest id, 0))

def main : IO Unit := IO.println (Lean.Json.mkObj [
  ("sha256_empty", Lean.toJson (hex (Encoding.sha256 []))),
  ("sha256_abc", Lean.toJson (hex (Encoding.sha256 "abc".toUTF8.data.toList))),
  ("sha256_padding_vectors", Lean.toJson (([55,56,63,64,65,127,128] : List Nat).map
    (fun n => hex (Encoding.sha256 (List.replicate n 0x61))))),
  ("genesis_serialized", Lean.toJson (hex (Encoding.serializeHeader genesis))),
  ("genesis_hash", Lean.toJson (hex (Encoding.digestBytes (Encoding.headerHash genesis)).reverse)),
  ("genesis_pow", Lean.toJson (checkPoW powLimit genesis.bits (Encoding.headerHash genesis))),
  ("genesis_work", Lean.toJson (blockWork (decodeCompact genesis.bits).value)),
  ("scheduled_supply_satoshis", Lean.toJson scheduledSupply),
  ("common_prefix_blocks", Lean.toJson common.1.length),
  ("common_prefix_valid", Lean.toJson (replay primitives now common.1).isSome),
  ("alice_branch_valid", Lean.toJson (replay primitives now (common.1 ++ [alice])).isSome),
  ("bob_branch_valid", Lean.toJson (replay primitives now (common.1 ++ [bob, bobExtension])).isSome),
  ("alice_before", Lean.toJson (containsOutput 200 paidAlice)),
  ("alice_after_reorg", Lean.toJson (containsOutput 200 paidBob)),
  ("bob_after_reorg", Lean.toJson (containsOutput 201 paidBob)),
  ("both_spends_rejected", Lean.toJson (!(replay primitives now
    (common.1 ++ [makeBlock common.2 101 [spendFirst 200, spendFirst 201]])).isSome)),
  ("work_increased", Lean.toJson (decide (paidAlice.state.work < paidBob.state.work))),
  ("model_scope", Lean.toJson "Reorganization uses synthetic hashes and permissive scripts; genesis uses concrete SHA256d. No live network.")]).compress
