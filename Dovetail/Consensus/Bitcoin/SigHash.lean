import Dovetail.Consensus.Bitcoin.ScriptNumbers
import Dovetail.Consensus.Bitcoin.Encoding

/-! Concrete Bitcoin signature-message construction: legacy, BIP143 and
BIP341/342. The preimages are exposed separately from hashing. Core v30 is the
reference. Hash collision resistance and signature unforgeability are not assumed.
Legacy malformed-script serialization preserves Core's iterator behavior. -/
namespace Dovetail.Consensus.Bitcoin.SigHash
open Encoding

def zeroHash : Bytes := List.replicate 32 0
def oneHash : Bytes := 1 :: List.replicate 31 0
def outpoint (i : Input) : Bytes := digestBytes i.previous.1 ++ littleEndian 4 i.previous.2.toNat
def sequence (i : Input) : Bytes := littleEndian 4 i.sequence.toNat
def anyoneCanPay (hashType : UInt32) : Bool := hashType.toNat / 128 % 2 == 1
def baseType (hashType : UInt32) : ℕ := hashType.toNat % 32

/-- Bytes consumed before GetOp reports a malformed push. -/
def failurePrefix : Bytes → Bytes
  | [] => []
  | op :: rest =>
      let width := if op == 76 then 1 else if op == 77 then 2 else if op == 78 then 4 else 0
      if width ≤ rest.length then op :: rest.take width else [op]

def stripLoop : ℕ → Bytes → ℕ × Bytes
  | 0, bs => (bs.length, bs)
  | fuel + 1, bs => match Script.getOp bs with
      | none => (bs.length, failurePrefix bs)
      | some (op, rest) =>
          let next := stripLoop fuel rest
          let consumed := bs.length - rest.length
          if op.opcode == 0xab then next
          else (consumed + next.1, bs.take consumed ++ next.2)

def legacyScript (code : Bytes) : Bytes :=
  let result := stripLoop code.length code
  compactSize result.1 ++ result.2

/-- Legacy signature removal only visits instruction boundaries, including
repeated adjacent matches. A failed GetOp preserves the remaining tail. -/
def deleteLoop (needle : Bytes) : ℕ → Bytes → Bytes
  | 0, bs => bs
  | fuel + 1, bs =>
      if needle.isPrefixOf bs then deleteLoop needle fuel (bs.drop needle.length)
      else match Script.getOp bs with
        | none => bs
        | some (_, rest) => bs.take (bs.length - rest.length) ++ deleteLoop needle fuel rest

def findAndDelete (needle code : Bytes) : Bytes :=
  if needle.isEmpty then code else deleteLoop needle code.length code

def pushData (bs : Bytes) : Bytes :=
  (if bs.length < 76 then [UInt8.ofNat bs.length]
   else if bs.length ≤ 255 then 76 :: littleEndian 1 bs.length
   else if bs.length ≤ 65535 then 77 :: littleEndian 2 bs.length
   else 78 :: littleEndian 4 bs.length) ++ bs

def legacyInput (index : ℕ) (code : Bytes) (hashType : UInt32)
    (j : ℕ) (i : Input) : Bytes :=
  outpoint i ++ (if j = index then legacyScript code else [0]) ++
    (if j ≠ index ∧ (baseType hashType = 2 ∨ baseType hashType = 3) then littleEndian 4 0
     else sequence i)

/-- The serialized message for ordinary legacy hashing. SINGLE's exceptional
constant digest has no message in the algorithm, so this helper returns `none`
there; `legacy` below implements the required constant-one result. -/
def legacyPreimage (tx : Transaction) (index : ℕ) (code : Bytes) (hashType : UInt32) : Option Bytes := do
  if baseType hashType = 3 ∧ tx.outputs.length ≤ index then none else do
    let input ← tx.inputs[index]?
    let inputs := if anyoneCanPay hashType then [legacyInput index code hashType index input]
      else tx.inputs.zipIdx |>.map fun (i,j) => legacyInput index code hashType j i
    let outputs := if baseType hashType = 2 then []
      else if baseType hashType = 3 then
        (List.range (index + 1)).map fun j =>
          if j = index then serializeOutput (tx.outputs[j]?.getD ⟨0, []⟩)
          else littleEndian 8 18446744073709551615 ++ [0]
      else tx.outputs.map serializeOutput
    return littleEndian 4 tx.version.toUInt32.toNat ++ compactSize inputs.length ++ inputs.flatten ++
      compactSize outputs.length ++ outputs.flatten ++ littleEndian 4 tx.lockTime.toNat ++
      littleEndian 4 hashType.toNat

/-- Out-of-range SINGLE preserves Bitcoin's historical constant-one bug.
An invalid input index is rejected; the consensus caller already checks it. -/
def legacy (tx : Transaction) (index : ℕ) (code : Bytes) (hashType : UInt32) : Option Bytes :=
  if index < tx.inputs.length then
    if baseType hashType = 3 ∧ tx.outputs.length ≤ index then some oneHash
    else (legacyPreimage tx index code hashType).map sha256d
  else none

def witnessV0Preimage (tx : Transaction) (index : ℕ) (code : Bytes) (amount : ℕ)
    (hashType : UInt32) : Option Bytes := do
  let input ← tx.inputs[index]?
  let prevouts := if anyoneCanPay hashType then zeroHash else sha256d (tx.inputs.flatMap outpoint)
  let sequences := if anyoneCanPay hashType || baseType hashType == 2 || baseType hashType == 3
    then zeroHash else sha256d (tx.inputs.flatMap sequence)
  let outputs := if baseType hashType ≠ 2 ∧ baseType hashType ≠ 3 then sha256d (tx.outputs.flatMap serializeOutput)
    else if baseType hashType = 3 then (tx.outputs[index]?.map (sha256d ∘ serializeOutput)).getD zeroHash
    else zeroHash
  return littleEndian 4 tx.version.toUInt32.toNat ++ prevouts ++ sequences ++ outpoint input ++
    serializeBytes code ++ littleEndian 8 amount ++ sequence input ++ outputs ++
    littleEndian 4 tx.lockTime.toNat ++ littleEndian 4 hashType.toNat

def witnessV0 (tx : Transaction) (index : ℕ) (code : Bytes) (amount : ℕ)
    (hashType : UInt32) : Option Bytes := (witnessV0Preimage tx index code amount hashType).map sha256d

def taggedHash (tag : String) (message : Bytes) : Bytes :=
  let tagDigest := sha256 tag.toUTF8.data.toList
  sha256 (tagDigest ++ tagDigest ++ message)

structure TapContext where
  annex : Option Bytes := none
  leaf : Option Bytes := none
  codeSeparator : UInt32 := 0xffffffff
  deriving Repr, DecidableEq

def validTapType (hashType : UInt8) : Bool :=
  decide (hashType.toNat ≤ 3 ∨ (129 ≤ hashType.toNat ∧ hashType.toNat ≤ 131))

/-- `spent` contains one actual previous output per transaction input, in input
order. Requiring the complete vector matches Core's precomputation contract. -/
def tapPreimage (tx : Transaction) (index : ℕ) (spent : List Output)
    (hashType : UInt8) (context : TapContext) : Option Bytes := do
  if !validTapType hashType || spent.length != tx.inputs.length then none else do
  let input ← tx.inputs[index]?
  let coin ← spent[index]?
  let outputType := if hashType == 0 then 1 else hashType.toNat % 4
  let anyone := decide (128 ≤ hashType.toNat)
  let global := if anyone then [] else
    sha256 (tx.inputs.flatMap outpoint) ++
    sha256 (spent.flatMap fun o => littleEndian 8 o.value) ++
    sha256 (spent.flatMap fun o => serializeBytes o.script) ++ sha256 (tx.inputs.flatMap sequence)
  let outputs := if outputType = 1 then sha256 (tx.outputs.flatMap serializeOutput) else []
  let specific := if anyone then outpoint input ++ serializeOutput coin ++ sequence input
    else littleEndian 4 index
  let annex := context.annex.map (sha256 ∘ serializeBytes) |>.getD []
  let single ← if outputType = 3 then (tx.outputs[index]?).map (sha256 ∘ serializeOutput) else some []
  let extension := context.leaf.map (fun leaf => leaf ++ [0] ++ littleEndian 4 context.codeSeparator.toNat) |>.getD []
  let spendType : UInt8 := (if context.leaf.isSome then 2 else 0) + (if context.annex.isSome then 1 else 0)
  return [0, hashType] ++ littleEndian 4 tx.version.toUInt32.toNat ++ littleEndian 4 tx.lockTime.toNat ++
    global ++ outputs ++ [spendType] ++ specific ++ annex ++ single ++ extension

def taproot (tx : Transaction) (index : ℕ) (spent : List Output)
    (hashType : UInt8) (context : TapContext) : Option Bytes :=
  (tapPreimage tx index spent hashType context).map (taggedHash "TapSighash")

theorem legacy_single_bug (tx : Transaction) (index : ℕ) (code : Bytes) (hashType : UInt32)
    (hi : index < tx.inputs.length) (ht : baseType hashType = 3) (ho : tx.outputs.length ≤ index) :
    legacy tx index code hashType = some oneHash := by simp [legacy, hi, ht, ho]

/-- This statement is about the algorithm's absent message, not a claim that
constant one lies outside SHA256d's mathematical image. -/
theorem legacy_single_no_message (tx : Transaction) (index : ℕ) (code : Bytes) (hashType : UInt32)
    (ht : baseType hashType = 3) (ho : tx.outputs.length ≤ index) :
    legacyPreimage tx index code hashType = none := by simp [legacyPreimage, ht, ho]

theorem legacy_invalid_input (tx : Transaction) (index : ℕ) (code : Bytes) (hashType : UInt32)
    (hi : tx.inputs.length ≤ index) : legacy tx index code hashType = none := by
  simp [legacy, show ¬ index < tx.inputs.length by omega]

theorem tap_invalid_type (tx : Transaction) (index : ℕ) (spent : List Output)
    (hashType : UInt8) (context : TapContext) (ht : validTapType hashType = false) :
    tapPreimage tx index spent hashType context = none := by simp [tapPreimage, ht]

theorem tap_missing_spent (tx : Transaction) (index : ℕ) (spent : List Output)
    (hashType : UInt8) (context : TapContext) (hl : spent.length ≠ tx.inputs.length) :
    tapPreimage tx index spent hashType context = none := by simp [tapPreimage, hl]

end Dovetail.Consensus.Bitcoin.SigHash
