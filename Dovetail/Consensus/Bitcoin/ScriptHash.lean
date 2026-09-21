import Dovetail.Consensus.Bitcoin.Encoding

/-! Script's SHA-1, RIPEMD-160 and HASH160 operations. The RIPEMD schedule
constants are transcribed from pinned Bitcoin Core v30.0 crypto/ripemd160.cpp.
These are executable algorithms, not assumptions of cryptographic security.
Copyright (c) Bitcoin Core developers, MIT license; see tests/fixtures/bitcoin/COPYING. -/
namespace Dovetail.Consensus.Bitcoin.ScriptHash

abbrev State := Array UInt32

def initial : State := #[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]
def rol (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
def word (s : State) (i : ℕ) : UInt32 := s[i]?.getD 0

def indices1 : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12,1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]
def indices2 : Array ℕ := #[5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12,6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13,8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]
def rotations1 : Array UInt32 := #[11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8,7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5,11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]
def rotations2 : Array UInt32 := #[8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6,9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5,15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]
def constants1 : Array UInt32 := #[0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]
def constants2 : Array UInt32 := #[0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0]

def nonlinear (round : ℕ) (x y z : UInt32) : UInt32 :=
  if round = 0 then x ^^^ y ^^^ z
  else if round = 1 then (x &&& y) ||| ((~~~x) &&& z)
  else if round = 2 then (x ||| (~~~y)) ^^^ z
  else if round = 3 then (x &&& z) ||| (y &&& (~~~z))
  else x ^^^ (y ||| (~~~z))

def ripemdRound (s : State) (f : ℕ) (k w r : UInt32) : State :=
  let t := rol (word s 0 + nonlinear f (word s 1) (word s 2) (word s 3) + w + k) r + word s 4
  #[word s 4, t, word s 1, rol (word s 2) 10, word s 3]

def readLE (bs : Bytes) : UInt32 := bs.foldr (fun b n => b.toUInt32 + 256 * n) 0

def ripemdCompress (s : State) (block : Bytes) : State :=
  let words := ((List.range 16).map fun i => readLE ((block.drop (4 * i)).take 4)).toArray
  let pair := (List.range 80).foldl (fun pair j =>
    (ripemdRound pair.1 (j / 16) (constants1[j / 16]?.getD 0)
      (word words (indices1[j]?.getD 0)) (rotations1[j]?.getD 0),
     ripemdRound pair.2 (4 - j / 16) (constants2[j / 16]?.getD 0)
      (word words (indices2[j]?.getD 0)) (rotations2[j]?.getD 0))) (s, s)
  let l := pair.1; let r := pair.2
  #[word s 1 + word l 2 + word r 3,
    word s 2 + word l 3 + word r 4,
    word s 3 + word l 4 + word r 0,
    word s 4 + word l 0 + word r 1,
    word s 0 + word l 1 + word r 2]

def encodeState (bigEndian : Bool) (s : State) : Bytes :=
  (List.range 5).flatMap fun i =>
    let bs := littleEndian 4 (word s i).toNat
    if bigEndian then bs.reverse else bs

def ripemd160 (bs : Bytes) : Bytes :=
  let padded := bs ++ [0x80] ++ List.replicate ((119 - bs.length % 64) % 64) 0 ++ littleEndian 8 (bs.length * 8)
  encodeState false ((List.range (padded.length / 64)).foldl
    (fun s i => ripemdCompress s ((padded.drop (64 * i)).take 64)) initial)

def sha1Schedule (block : Bytes) : State :=
  let first := ((List.range 16).map fun i => Encoding.readWord ((block.drop (4 * i)).take 4)).toArray
  (List.range 64).foldl (fun words k =>
    let i := k + 16
    words.push (rol (word words (i - 3) ^^^ word words (i - 8) ^^^
      word words (i - 14) ^^^ word words (i - 16)) 1)) first

def sha1Round (s : State) (j : ℕ) (w : UInt32) : State :=
  let b := word s 1; let c := word s 2; let d := word s 3
  let f := if j < 20 then (b &&& c) ||| ((~~~b) &&& d)
    else if j < 40 then b ^^^ c ^^^ d
    else if j < 60 then (b &&& c) ||| (b &&& d) ||| (c &&& d) else b ^^^ c ^^^ d
  let k := if j < 20 then 0x5a827999 else if j < 40 then 0x6ed9eba1
    else if j < 60 then 0x8f1bbcdc else 0xca62c1d6
  #[rol (word s 0) 5 + f + word s 4 + k + w, word s 0, rol b 30, c, d]

def sha1Compress (s : State) (block : Bytes) : State :=
  let words := sha1Schedule block
  let final := (List.range 80).foldl (fun state j => sha1Round state j (word words j)) s
  Array.ofFn fun i : Fin 5 => word s i.val + word final i.val

def sha1 (bs : Bytes) : Bytes :=
  let padded := Encoding.pad bs
  encodeState true ((List.range (padded.length / 64)).foldl
    (fun s i => sha1Compress s ((padded.drop (64 * i)).take 64)) initial)

def hash160 (bs : Bytes) : Bytes := ripemd160 (Encoding.sha256 bs)

theorem encodeState_length (bigEndian : Bool) (s : State) : (encodeState bigEndian s).length = 20 := by
  cases bigEndian <;> simp [encodeState, littleEndian_length, List.length_flatMap]

theorem ripemd160_length (bs : Bytes) : (ripemd160 bs).length = 20 := encodeState_length false _
theorem sha1_length (bs : Bytes) : (sha1 bs).length = 20 := encodeState_length true _
theorem hash160_length (bs : Bytes) : (hash160 bs).length = 20 := ripemd160_length _

end Dovetail.Consensus.Bitcoin.ScriptHash
