import Dovetail.Consensus.Bitcoin.SigHash

/-! Executable secp256k1 arithmetic and signature verification. Arithmetic is
over explicit natural-number residues; no primality axiom or imported native
certificate is used. This reference implementation is not constant-time and
does not provide signing. Algebraic group-law and unforgeability proofs remain
separate obligations. BIP340 defines the Schnorr verification algorithm. -/
namespace Dovetail.Consensus.Bitcoin.Secp256k1

def p : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
def n : ℕ := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

def powMod (a modulus : ℕ) : ℕ → ℕ
  | 0 => 1 % modulus
  | k + 1 =>
      let half := powMod a modulus ((k + 1) / 2)
      let square := half * half % modulus
      if (k + 1) % 2 = 0 then square else square * a % modulus
termination_by k => k

def sub (a b : ℕ) : ℕ := (a + p - b % p) % p
def inv (a : ℕ) : ℕ := powMod a p (p - 2)
def readBE (bs : Bytes) : ℕ := bs.foldl (fun n b => 256 * n + b.toNat) 0
def bytes32 (x : ℕ) : Bytes := (littleEndian 32 x).reverse

structure Affine where
  x : ℕ
  y : ℕ
  deriving Repr, DecidableEq

abbrev Point := Option Affine
def generator : Affine :=
  ⟨0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
   0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8⟩

def onCurve (q : Affine) : Bool :=
  decide (q.x < p ∧ q.y < p ∧ q.y * q.y % p = (q.x * q.x % p * q.x + 7) % p)

def negate (q : Point) : Point := q.map fun q => ⟨q.x, (p - q.y) % p⟩

def add (a b : Point) : Point :=
  match a, b with
  | none, b => b
  | a, none => a
  | some a, some b =>
      if a.x = b.x ∧ (a.y ≠ b.y ∨ a.y = 0) then none
      else
        let slope := if a.x = b.x then (3 * a.x * a.x * inv (2 * a.y % p)) % p
          else (sub b.y a.y * inv (sub b.x a.x)) % p
        let x := sub (sub (slope * slope % p) a.x) b.x
        let y := sub (slope * sub a.x x % p) a.y
        some ⟨x, y⟩

def mul (q : Point) : ℕ → Point
  | 0 => none
  | k + 1 =>
      let half := mul q ((k + 1) / 2)
      let doubled := add half half
      if (k + 1) % 2 = 0 then doubled else add doubled q
termination_by k => k

def liftX (x : ℕ) : Point :=
  if x < p then
    let c := (x * x % p * x + 7) % p
    let y := powMod c p ((p + 1) / 4)
    let q : Affine := ⟨x, if y % 2 = 0 then y else p - y⟩
    if onCurve q && q.y % 2 == 0 then some q else none
  else none

def parsePublicKey (bytes : Bytes) : Point :=
  match bytes with
  | tag :: body =>
      if body.length = 32 ∧ (tag = 2 ∨ tag = 3) then do
        let q ← liftX (readBE body)
        return ⟨q.x, if tag = 2 then q.y else (p - q.y) % p⟩
      else if body.length = 64 ∧ (tag = 4 ∨ tag = 6 ∨ tag = 7) then
        let q : Affine := ⟨readBE (body.take 32), readBE (body.drop 32)⟩
        if onCurve q && (tag == 4 || q.y % 2 == tag.toNat % 2) then some q else none
      else none
  | _ => none

/-- DER integer lengths use the historical lax parser in pinned Core's
pubkey.cpp: fewer than four significant length bytes, regardless of host size. -/
def derLength : Bytes → Option (ℕ × Bytes)
  | [] => none
  | size :: rest =>
      if size.toNat < 128 then some (size.toNat, rest)
      else
        let width := size.toNat - 128
        if width ≤ rest.length then
          let digits := (rest.take width).dropWhile (· == 0)
          if digits.length < 4 then some (readBE digits, rest.drop width) else none
        else none

/-- Overwide integers are syntactically accepted. The curve order is an
overflow sentinel; parseDER resets both scalars, as Core's parser does. -/
def derInteger : Bytes → Option (ℕ × Bytes)
  | 2 :: rest => do
      let (size, rest) ← derLength rest
      if size ≤ rest.length then
        let digits := (rest.take size).dropWhile (· == 0)
        some (if digits.length ≤ 32 then readBE digits else n, rest.drop size)
      else none
  | _ => none

/-- A scalar overflow is a parsed invalid signature, not a DER parse failure.
This distinction matters for LOW_S followed by a negated signature check. -/
def parseDER : Bytes → Option (ℕ × ℕ)
  | 0x30 :: size :: rest => do
      let width := if size.toNat < 128 then 0 else size.toNat - 128
      if width ≤ rest.length then
        let (r, rest) ← derInteger (rest.drop width)
        let (s, _) ← derInteger rest
        return if r < n ∧ s < n then (r,s) else (0,0)
      else none
  | _ => none

/-- Strict DER includes the trailing sighash byte, as in BIP66. Empty signatures
are handled by Script separately, rather than counted as correctly encoded DER. -/
def strictDER (sig : Bytes) : Bool :=
  if 9 ≤ sig.length ∧ sig.length ≤ 73 then
    let rlen := (sig[3]?.getD 0).toNat
    let slen := (sig[5 + rlen]?.getD 0).toNat
    sig[0]? == some 0x30 && (sig[1]?.getD 0).toNat == sig.length - 3 &&
    decide (5 + rlen < sig.length ∧ rlen + slen + 7 = sig.length) &&
    sig[2]? == some 2 && decide (0 < rlen) && decide ((sig[4]?.getD 0).toNat < 128) &&
    !(decide (1 < rlen) && sig[4]? == some 0 && decide ((sig[5]?.getD 0).toNat < 128)) &&
    sig[rlen + 4]? == some 2 && decide (0 < slen) && decide ((sig[rlen + 6]?.getD 0).toNat < 128) &&
    !(decide (1 < slen) && sig[rlen + 6]? == some 0 && decide ((sig[rlen + 7]?.getD 0).toNat < 128))
  else false

def ecdsaResult (key : Affine) (message : Bytes) (r s : ℕ) : Point :=
  let w := powMod s n (n - 2)
  add (mul (some generator) (readBE message * w % n)) (mul (some key) (r * w % n))

/-- ECDSA accepts either high or low S, as consensus does absent a LOW_S policy.
The message is a 32-byte digest; DER parsing is historically lax. -/
def verifyECDSA (publicKey message signature : Bytes) : Bool :=
  match parsePublicKey publicKey, parseDER signature with
  | some key, some (r,s) =>
      if message.length = 32 ∧ 0 < r ∧ r < n ∧ 0 < s ∧ s < n then
        match ecdsaResult key message r s with
        | some q => q.x % n == r
        | none => false
      else false
  | _, _ => false

def schnorrChallenge (publicKey message signature : Bytes) : ℕ :=
  readBE (SigHash.taggedHash "BIP0340/challenge" (signature.take 32 ++ publicKey ++ message)) % n

def schnorrResult (key : Affine) (publicKey message signature : Bytes) : Point :=
  add (mul (some generator) (readBE (signature.drop 32)))
    (mul (some key) (n - schnorrChallenge publicKey message signature))

/-- BIP340 supports arbitrary message lengths; Bitcoin's transaction caller
supplies the 32-byte BIP341/342 digest. -/
def verifySchnorr (publicKey message signature : Bytes) : Bool :=
  if publicKey.length = 32 ∧ signature.length = 64 then
    match liftX (readBE publicKey) with
    | none => false
    | some key =>
        let r := readBE (signature.take 32)
        let s := readBE (signature.drop 32)
        if r < p ∧ s < n then
          match schnorrResult key publicKey message signature with
          | none => false
          | some q => q.y % 2 == 0 && q.x == r
        else false
  else false

theorem generator_on_curve : onCurve generator = true := by decide
theorem mul_zero (q : Point) : mul q 0 = none := by rw [mul]
theorem add_infinity_left (q : Point) : add none q = q := by cases q <;> rfl
theorem add_infinity_right (q : Point) : add q none = q := by cases q <;> rfl
theorem bytes32_length (x : ℕ) : (bytes32 x).length = 32 := by simp [bytes32, littleEndian_length]

theorem schnorr_encoding_bounds (key msg sig : Bytes) (h : verifySchnorr key msg sig = true) :
    key.length = 32 ∧ sig.length = 64 := by
  unfold verifySchnorr at h
  split at h
  · assumption
  · contradiction

end Dovetail.Consensus.Bitcoin.Secp256k1
