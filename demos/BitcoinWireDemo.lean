import Dovetail.Consensus.Bitcoin.Wire
import Dovetail.Consensus.Bitcoin.ScriptHash
import Dovetail.Consensus.Bitcoin.ScriptNumbers
import Dovetail.Consensus.Bitcoin.Secp256k1
import Dovetail.Consensus.Bitcoin.Concrete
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

def requestBytes (request : Lean.Json) (field : String) : Option Bytes :=
  (request.getObjValAs? String field).toOption.bind fun s => unhex s.toList

def requestNat (request : Lean.Json) (field : String) : Nat :=
  (request.getObjValAs? Nat field).toOption.getD 0

def requestFlags (request : Lean.Json) : Script.VerifyFlags :=
  let names := (request.getObjValAs? (List String) "flags").toOption.getD []
  { p2sh := names.contains "P2SH", witness := names.contains "WITNESS", taproot := names.contains "TAPROOT",
    strictDER := names.contains "DERSIG", checkLockTime := names.contains "CHECKLOCKTIMEVERIFY",
    checkSequence := names.contains "CHECKSEQUENCEVERIFY", nullDummy := names.contains "NULLDUMMY",
    minimalData := names.contains "MINIMALDATA", strictEncoding := names.contains "STRICTENC",
    lowS := names.contains "LOW_S", nullFail := names.contains "NULLFAIL", sigPushOnly := names.contains "SIGPUSHONLY",
    cleanStack := names.contains "CLEANSTACK", minimalIf := names.contains "MINIMALIF",
    discourageNops := names.contains "DISCOURAGE_UPGRADABLE_NOPS",
    discourageWitness := names.contains "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM",
    discourageTaproot := names.contains "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION",
    discourageOpSuccess := names.contains "DISCOURAGE_OP_SUCCESS",
    discouragePubKey := names.contains "DISCOURAGE_UPGRADABLE_PUBKEYTYPE",
    constScriptCode := names.contains "CONST_SCRIPTCODE", witnessPubkeyType := names.contains "WITNESS_PUBKEYTYPE" }

def inspect (request : Lean.Json) : Lean.Json := Id.run do
  let kind := (request.getObjValAs? String "kind").toOption.getD ""
  let raw := (request.getObjValAs? String "hex").toOption.bind fun s => unhex s.toList
  let result := raw.bind fun raw =>
    if kind == "apply-transaction" then do
      let tx ← Wire.decodeTransaction raw
      let outputs ← (request.getObjValAs? (List Lean.Json) "spent").toOption
      let spent ← outputs.mapM fun o => do
        let script ← requestBytes o "script"
        return (⟨⟨requestNat o "value", script⟩, requestNat o "height",
          (o.getObjValAs? Bool "coinbase").toOption.getD false⟩ : Coin)
      if spent.length != tx.inputs.length then none else do
      let utxo := tx.inputs.zipWith (fun input coin => (input.previous, coin)) spent
      let height := requestNat request "height"
      let time := requestNat request "time"
      let run := fun view => applyTransaction Concrete.primitives.transactionId
        (Concrete.primitives.scripts height time ⟨0, by decide⟩ view) height time tx view
      match run utxo with
      | none => return Lean.Json.mkObj [("accepted", Lean.toJson false)]
      | some (final, fee) => return Lean.Json.mkObj [
          ("accepted", Lean.toJson true), ("fee", Lean.toJson fee),
          ("balance", Lean.toJson (balance final)),
          ("burned", Lean.toJson (burnedValue tx.outputs)),
          ("replay_rejected", Lean.toJson (run final).isNone)]
    else if kind == "verify-script" then do
      let tx ← Wire.decodeTransaction raw
      let outputs ← (request.getObjValAs? (List Lean.Json) "spent").toOption
      let spent ← outputs.mapM fun o => do
        let script ← requestBytes o "script"
        return (⟨requestNat o "value", script⟩ : Output)
      let index := requestNat request "index"
      let input ← tx.inputs[index]?
      let coin ← spent[index]?
      return Lean.toJson (Script.verify ⟨tx,index,spent,requestFlags request,.base,{}⟩
        input.scriptSig coin.script input.witness)
    else if kind == "ecdsa-der" then some (Lean.Json.mkObj [
      ("parsed", Lean.toJson (Secp256k1.parseDER raw)),
      ("strict", Lean.toJson (Secp256k1.strictDER (raw ++ [1])))])
    else if kind == "schnorr" || kind == "ecdsa" then do
      let key ← requestBytes request "public_key"
      let signature ← requestBytes request "signature"
      return Lean.toJson (if kind == "schnorr" then Secp256k1.verifySchnorr key raw signature
        else Secp256k1.verifyECDSA key raw signature)
    else if kind == "legacy-sighash" || kind == "witness-sighash" then do
      let tx ← Wire.decodeTransaction raw
      let code ← requestBytes request "script"
      let hashType := UInt32.ofNat (requestNat request "hash_type")
      let digest ← if kind == "legacy-sighash" then SigHash.legacy tx (requestNat request "index") code hashType
        else SigHash.witnessV0 tx (requestNat request "index") code (requestNat request "amount") hashType
      return Lean.toJson (hexBytes digest)
    else if kind == "tap-sighash" then do
      let tx ← Wire.decodeTransaction raw
      let outputs ← (request.getObjValAs? (List Lean.Json) "spent").toOption
      let spent ← outputs.mapM fun o => do
        let script ← requestBytes o "script"
        return (⟨requestNat o "value", script⟩ : Output)
      let context : SigHash.TapContext := ⟨requestBytes request "annex", requestBytes request "leaf",
        UInt32.ofNat ((request.getObjValAs? Nat "code_separator").toOption.getD 4294967295)⟩
      let digest ← SigHash.taproot tx (requestNat request "index") spent
        (UInt8.ofNat (requestNat request "hash_type")) context
      return Lean.toJson (hexBytes digest)
    else if kind == "script-hash" then some (Lean.Json.mkObj [
      ("sha1", Lean.toJson (hexBytes (ScriptHash.sha1 raw))),
      ("ripemd160", Lean.toJson (hexBytes (ScriptHash.ripemd160 raw))),
      ("hash160", Lean.toJson (hexBytes (ScriptHash.hash160 raw))),
      ("sha256", Lean.toJson (hexBytes (Encoding.sha256 raw)))])
    else if kind == "script-number" then some (Lean.Json.mkObj [
      ("value", Lean.toJson (Script.decodeNumber raw)),
      ("truth", Lean.toJson (Script.truth raw)),
      ("minimal", Lean.toJson (Script.minimallyEncoded raw)),
      ("encoded", Lean.toJson (hexBytes (Script.encodeNumber
        ((request.getObjValAs? Int "value").toOption.getD 0)))),
      ("number4", Lean.toJson (Script.number 4 false raw)),
      ("minimal4", Lean.toJson (Script.number 4 true raw)),
      ("number5", Lean.toJson (Script.number 5 false raw))])
    else if kind == "transaction" then (Wire.decodeTransaction raw).map fun tx => Lean.Json.mkObj [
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
