import Dovetail.Consensus.Bitcoin.Locks

/-! Bitcoin Script instruction decoding and pinned Core mainnet verification
flags. Push payloads are distinct from opcodes; malformed pushes stop decoding.
This module does not assume signature validity or execute the Script machine. -/
namespace Dovetail.Consensus.Bitcoin.Script

structure Instruction where
  opcode : UInt8
  data : Bytes
  deriving Repr, DecidableEq

def readLE (bs : Bytes) : ℕ := bs.foldr (fun b n => b.toNat + 256 * n) 0

def readPush (opcode : UInt8) (sizeWidth : ℕ) (rest : Bytes) : Option (Instruction × Bytes) :=
  if sizeWidth ≤ rest.length then
    let size := if sizeWidth = 0 then opcode.toNat else readLE (rest.take sizeWidth)
    let payload := rest.drop sizeWidth
    if size ≤ payload.length then some (⟨opcode, payload.take size⟩, payload.drop size) else none
  else none

def getOp : Bytes → Option (Instruction × Bytes)
  | [] => none
  | op :: rest =>
      if op.toNat < 76 then readPush op 0 rest
      else if op == 76 then readPush op 1 rest
      else if op == 77 then readPush op 2 rest
      else if op == 78 then readPush op 4 rest
      else some (⟨op, []⟩, rest)

def decodeFuel : ℕ → Bytes → Option (List Instruction)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, script@(_ :: _) => do
      let (op, rest) ← getOp script
      return op :: (← decodeFuel fuel rest)

def decode (script : Bytes) := decodeFuel script.length script

def p2sh (script : Bytes) : Bool :=
  decide (script.length = 23) && script[0]? == some 0xa9 &&
    script[1]? == some 20 && script[22]? == some 0x87

def witnessProgram (script : Bytes) : Option (ℕ × Bytes) :=
  match script with
  | version :: size :: program =>
      if (version == 0 || decide (81 ≤ version.toNat ∧ version.toNat ≤ 96)) &&
          decide (2 ≤ program.length ∧ program.length ≤ 40 ∧ size.toNat = program.length) then
        some (if version == 0 then 0 else version.toNat - 80, program)
      else none
  | _ => none

/-- As in GetOp, small-integer opcodes have empty decoded data. This is the
last push payload used by Core's sigop counter, not evaluation of the stack. -/
def lastPushData (script : Bytes) : Option Bytes := do
  let ops ← decode script
  if ops.all (fun op => decide (op.opcode.toNat ≤ 96)) then
    some ((ops.getLast?).map Instruction.data |>.getD [])
  else none

def isCoinbase (tx : Transaction) : Bool :=
  match tx.inputs with
  | [i] => decide (i.previous.1.val = 0 ∧ i.previous.2 = 0xffffffff)
  | _ => false

structure Flags where
  p2sh : Bool := true
  witness : Bool := true
  taproot : Bool := true
  strictDER : Bool := true
  checkLockTime : Bool := true
  checkSequence : Bool := true
  nullDummy : Bool := true
  deriving Repr, DecidableEq

/-- Core v30 applies P2SH, witness and Taproot retrospectively except at its
explicit mainnet exception hashes. Height-dependent flags remain separate. -/
def mainnetFlags (height : ℕ) (blockHash : Digest) : Flags where
  p2sh := blockHash.val != 0x00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22
  witness := blockHash.val != 0x00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22
  taproot := blockHash.val != 0x00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22 &&
    blockHash.val != 0x0000000000000000000f14c35b2d841e986ab5441de8c585d5ffe55ea1e395ad
  strictDER := decide (363725 ≤ height)
  checkLockTime := decide (388381 ≤ height)
  checkSequence := decide (419328 ≤ height)
  nullDummy := decide (481824 ≤ height)

theorem readPush_rest_le (op : UInt8) (width : ℕ) (bs : Bytes) (i : Instruction) (rest : Bytes)
    (h : readPush op width bs = some (i, rest)) : rest.length ≤ bs.length := by
  by_cases hw : width ≤ bs.length
  · simp only [readPush, if_pos hw] at h
    by_cases hn : (if width = 0 then op.toNat else readLE (bs.take width)) ≤ (bs.drop width).length
    · rw [if_pos hn] at h
      cases h; simp only [List.length_drop]; omega
    · rw [if_neg hn] at h; contradiction
  · simp [readPush, hw] at h

theorem getOp_progress (bs : Bytes) (i : Instruction) (rest : Bytes)
    (h : getOp bs = some (i, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => simp [getOp] at h
  | cons op bs =>
      simp only [getOp] at h
      split at h
      · have := readPush_rest_le _ _ _ _ _ h; simp; omega
      · split at h
        · have := readPush_rest_le _ _ _ _ _ h; simp; omega
        · split at h
          · have := readPush_rest_le _ _ _ _ _ h; simp; omega
          · split at h
            · have := readPush_rest_le _ _ _ _ _ h; simp; omega
            · cases h; simp

end Dovetail.Consensus.Bitcoin.Script
