import Dovetail.Consensus.Bitcoin.Wire
import Lean.Data.Json.Basic

open Dovetail.Consensus.Bitcoin

def nibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def unhex : List Char → Option Bytes
  | [] => some []
  | a :: b :: rest => do
      let a ← nibble a
      let b ← nibble b
      let rest ← unhex rest
      return UInt8.ofNat (16 * a + b) :: rest
  | _ => none

def hexBytes (bytes : Bytes) : String := String.join (bytes.map fun b =>
  let digits := "0123456789abcdef".toList
  String.mk [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

def inspect (request : Lean.Json) : Lean.Json := Id.run do
  let kind := (request.getObjValAs? String "kind").toOption.getD ""
  let raw := (request.getObjValAs? String "hex").toOption.bind fun s => unhex s.toList
  let result := raw.bind fun raw =>
    if kind == "transaction" then (Wire.decodeTransaction raw).map fun tx => Lean.Json.mkObj [
      ("txid", Lean.toJson (hexBytes (Encoding.digestBytes (Encoding.transactionId tx)).reverse)),
      ("witness", Lean.toJson (Encoding.hasWitness tx)),
      ("inputs", Lean.toJson tx.inputs.length), ("outputs", Lean.toJson tx.outputs.length),
      ("encoded", Lean.toJson (hexBytes (Encoding.serializeTransaction true tx)))]
    else if kind == "block" then (Wire.decodeBlock raw).map fun b => Lean.Json.mkObj [
      ("hash", Lean.toJson (hexBytes (Encoding.digestBytes (Encoding.headerHash b.header)).reverse)),
      ("transactions", Lean.toJson (b.transactions.length + 1)),
      ("merkle_matches", Lean.toJson ((Encoding.merkleRoot (b.coinbase :: b.transactions)).1 == b.header.merkleRoot)),
      ("encoded", Lean.toJson (hexBytes (Encoding.blockBytes true b)))]
    else (Wire.decodeHeader raw).map fun h => Lean.Json.mkObj [
      ("encoded", Lean.toJson (hexBytes (Encoding.serializeHeader h)))]
  return result.getD Lean.Json.null

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [path] => pure path
    | _ => throw (IO.userError "Usage: bitcoin-wire-demo requests.json")
  let data ← IO.FS.readFile path
  let requests ← match Lean.Json.parse data >>= Lean.Json.getArr? with
    | .ok requests => pure requests
    | .error error => throw (IO.userError error)
  IO.println (Lean.Json.arr (requests.map inspect)).compress
