import Dovetail.Consensus.Bitcoin.Chain

/-! Concrete SHA256d and Bitcoin serialization for normalized data. Executable
and vector-tested, not a proved refinement of FIPS 180-4 or Bitcoin Core's
parser. In particular, these algorithms do not prove collision resistance.
The implementation uses the SHA-256 constants and algorithm of FIPS 180-4. -/
namespace Dovetail.Consensus.Bitcoin.Encoding

def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
def small0 (x : UInt32) := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
def small1 (x : UInt32) := rotate x 17 ^^^ rotate x 19 ^^^ (x >>> 10)
def big0 (x : UInt32) := rotate x 2 ^^^ rotate x 13 ^^^ rotate x 22
def big1 (x : UInt32) := rotate x 6 ^^^ rotate x 11 ^^^ rotate x 25
def choose (x y z : UInt32) := (x &&& y) ^^^ ((~~~x) &&& z)
def majority (x y z : UInt32) := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

abbrev SHAState := Array UInt32
def initial : SHAState := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
  0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]

def round (state : SHAState) (k w : UInt32) : SHAState :=
  let a := (state[0]?.getD 0); let b := (state[1]?.getD 0); let c := (state[2]?.getD 0); let d := (state[3]?.getD 0)
  let e := (state[4]?.getD 0); let f := (state[5]?.getD 0); let g := (state[6]?.getD 0); let h := (state[7]?.getD 0)
  let t1 := h + big1 e + choose e f g + k + w
  let t2 := big0 a + majority a b c
  #[t1 + t2, a, b, c, d + t1, e, f, g]

def readWord (bytes : Bytes) : UInt32 := bytes.foldl (fun n b => n * 256 + b.toUInt32) 0
def schedule (block : Bytes) : Array UInt32 :=
  let words := ((List.range 16).map (fun i => readWord ((block.drop (i * 4)).take 4))).toArray
  (List.range 48).foldl (fun words j =>
    let i := j + 16
    words.push (small1 (words[i - 2]?.getD 0) + words[i - 7]?.getD 0 +
      small0 (words[i - 15]?.getD 0) + words[i - 16]?.getD 0)) words

def compress (state : SHAState) (block : Bytes) : SHAState :=
  let words := schedule block
  let result := (List.range 64).foldl (fun s i => round s (constants[i]?.getD 0) (words[i]?.getD 0)) state
  Array.ofFn (fun i : Fin 8 => state[i.val]?.getD 0 + result[i.val]?.getD 0)

def pad (bytes : Bytes) : Bytes :=
  bytes ++ [0x80] ++ List.replicate ((119 - bytes.length % 64) % 64) 0 ++
    (littleEndian 8 (bytes.length * 8)).reverse

def sha256 (bytes : Bytes) : Bytes :=
  let padded := pad bytes
  let state := (List.range (padded.length / 64)).foldl
    (fun s i => compress s ((padded.drop (i * 64)).take 64)) initial
  state.toList.flatMap (fun word => (littleEndian 4 word.toNat).reverse)

def sha256d (bytes : Bytes) : Bytes := sha256 (sha256 bytes)
def digestBytes (digest : Digest) : Bytes := littleEndian 32 digest.val
def fromBytes (bytes : Bytes) : Digest :=
  ⟨(bytes.foldr (fun b n => b.toNat + 256 * n) 0) % hashSpace, Nat.mod_lt _ (by decide)⟩

def serializeHeader (h : Header) : Bytes :=
  littleEndian 4 h.version.toUInt32.toNat ++ digestBytes h.parent ++ digestBytes h.merkleRoot ++
    littleEndian 4 h.time.toNat ++ littleEndian 4 h.bits.toNat ++ littleEndian 4 h.nonce.toNat

theorem header_bytes_80 (h : Header) : (serializeHeader h).length = 80 := by
  simp [serializeHeader, digestBytes, littleEndian_length]

def headerHash (h : Header) : Digest := fromBytes (sha256d (serializeHeader h))

def compactSize (n : ℕ) : Bytes :=
  if n < 253 then [UInt8.ofNat n]
  else if n ≤ 65535 then 253 :: littleEndian 2 n
  else if n ≤ 4294967295 then 254 :: littleEndian 4 n
  else 255 :: littleEndian 8 n

def serializeBytes (bytes : Bytes) : Bytes := compactSize bytes.length ++ bytes
def serializeInput (i : Input) : Bytes := digestBytes i.previous.1 ++ littleEndian 4 i.previous.2.toNat ++
  serializeBytes i.scriptSig ++ littleEndian 4 i.sequence.toNat
def serializeOutput (o : Output) : Bytes := littleEndian 8 o.value ++ serializeBytes o.script
def serializeWitness (i : Input) : Bytes := compactSize i.witness.length ++ i.witness.flatMap serializeBytes

/-- txid excludes witness; wtxid includes marker, flag and witness stacks if
any input has a nonempty witness. The parser's superfluous-witness rejection
must be handled before constructing the normalized transaction. -/
def serializeTransaction (withWitness : Bool) (tx : Transaction) : Bytes :=
  let witness := withWitness && tx.inputs.any (fun i => !i.witness.isEmpty)
  littleEndian 4 tx.version.toUInt32.toNat ++ (if witness then [0, 1] else []) ++
  compactSize tx.inputs.length ++ tx.inputs.flatMap serializeInput ++
  compactSize tx.outputs.length ++ tx.outputs.flatMap serializeOutput ++
  (if witness then tx.inputs.flatMap serializeWitness else []) ++ littleEndian 4 tx.lockTime.toNat

def transactionId (tx : Transaction) : Digest := fromBytes (sha256d (serializeTransaction false tx))
def witnessId (tx : Transaction) : Digest := fromBytes (sha256d (serializeTransaction true tx))
def hashPair (a b : Digest) : Digest := fromBytes (sha256d (digestBytes a ++ digestBytes b))

def merkleLayer : List Digest → List Digest
  | [] => []
  | [a] => [hashPair a a]
  | a :: b :: rest => hashPair a b :: merkleLayer rest

/-- Fuel equal to the leaf count bounds the halving recursion. -/
def merkleLoop : ℕ → List Digest → Digest
  | _, [] => ⟨0, by decide⟩
  | _, [a] => a
  | 0, _ => ⟨0, by decide⟩
  | fuel + 1, hashes => merkleLoop fuel (merkleLayer hashes)

def duplicatePair : List Digest → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest => a == b || duplicatePair rest

def merkleChecked : ℕ → List Digest → Digest × Bool
  | _, [] => (⟨0, by decide⟩, false)
  | _, [a] => (a, false)
  | 0, _ => (⟨0, by decide⟩, true)
  | fuel + 1, hashes =>
      let next := merkleChecked fuel (merkleLayer hashes)
      (next.1, duplicatePair hashes || next.2)

def merkleRoot (txs : List Transaction) : Digest × Bool :=
  merkleChecked txs.length (txs.map transactionId)

def hasWitness (tx : Transaction) : Bool := tx.inputs.any (fun i => !i.witness.isEmpty)

def witnessCommitment (height : ℕ) (b : Block) : Bool :=
  let commitment := b.coinbase.outputs.reverse.find? fun o =>
    decide (38 ≤ o.script.length) && ([0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed] : Bytes).isPrefixOf o.script
  if height ≥ 481824 then
    match commitment with
    | some o =>
        match b.coinbase.inputs with
        | [i] => match i.witness with
          | [reserved] =>
              let root := merkleLoop (b.transactions.length + 1)
                (⟨0, by decide⟩ :: b.transactions.map witnessId)
              decide (reserved.length = 32) &&
                (o.script.drop 6).take 32 == sha256d (digestBytes root ++ reserved)
          | _ => false
        | _ => false
    | none => !(b.coinbase :: b.transactions).any hasWitness
  else !(b.coinbase :: b.transactions).any hasWitness

def blockBytes (withWitness : Bool) (b : Block) : Bytes :=
  serializeHeader b.header ++ compactSize (b.transactions.length + 1) ++
    (b.coinbase :: b.transactions).flatMap (serializeTransaction withWitness)
def blockWeight (b : Block) : ℕ := (blockBytes false b).length * 3 + (blockBytes true b).length

/-- Install the concrete encoders/hash computation. Signature/script semantics and
height-dependent sigop accounting remain explicit parameters. -/
def realize (scripts : ℕ → ℕ → UTXO → ScriptChecker) (sigops : ℕ → UTXO → Block → ℕ) : Primitives :=
  ⟨headerHash, transactionId, merkleRoot, scripts, blockWeight, sigops, witnessCommitment⟩

end Dovetail.Consensus.Bitcoin.Encoding
