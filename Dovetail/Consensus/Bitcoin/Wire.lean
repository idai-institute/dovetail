import Dovetail.Consensus.Bitcoin.Encoding
import Dovetail.Consensus.Bitcoin.ForkChoice

/-! Bounded Bitcoin wire decoding. Empty-input transactions, noncanonical sizes,
negative/out-of-range amounts, unknown flags and superfluous witness records are
rejected. Exact decoders require full consumption and a serialization check.
This is a parser for candidate consensus objects, not P2P message framing. -/
namespace Dovetail.Consensus.Bitcoin.Wire

variable {α : Type}

abbrev Parser (α : Type) := StateT Bytes Option α

def takeBytes (n : ℕ) : Parser Bytes := fun bytes =>
  if n ≤ bytes.length then some (bytes.take n, bytes.drop n) else none

def littleValue (bytes : Bytes) : ℕ := bytes.foldr (fun b n => b.toNat + 256 * n) 0

def number (width : ℕ) : Parser ℕ := do
  return littleValue (← takeBytes width)

def byte : Parser UInt8 := do return UInt8.ofNat (← number 1)
def word : Parser UInt32 := do return UInt32.ofNat (← number 4)
def digest : Parser Digest := do return Encoding.fromBytes (← takeBytes 32)

/-- Canonical CompactSize, with Core's default vector-size limit. -/
def size : Parser ℕ := do
  let tag ← byte
  let (n, minimum) ←
    if tag.toNat < 253 then pure (tag.toNat, 0)
    else if tag == 253 then do pure (← number 2, 253)
    else if tag == 254 then do pure (← number 4, 65536)
    else do pure (← number 8, 4294967296)
  if minimum ≤ n ∧ n ≤ 0x02000000 then pure n else failure

def bytes : Parser Bytes := do takeBytes (← size)

def readMany (p : Parser α) : ℕ → Parser (List α)
  | 0 => pure []
  | n + 1 => do
      let x ← p
      let xs ← readMany p n
      return x :: xs

/-- A count cannot allocate more objects than remaining bytes could encode.
All uses below parse objects that consume at least one byte. -/
def vector (p : Parser α) : Parser (List α) := do
  let n ← size
  let remaining ← get
  if n ≤ remaining.length then readMany p n else failure

def input : Parser Input := do
  let id ← digest
  let index ← word
  let script ← bytes
  let sequence ← word
  return ⟨(id, index), script, sequence, []⟩

def output : Parser Output := do
  let amount ← number 8
  if amount ≤ maxMoney then return ⟨amount, ← bytes⟩ else failure

def witnesses : List Input → Parser (List Input)
  | [] => pure []
  | i :: inputs => do
      let witness ← vector bytes
      let rest ← witnesses inputs
      return {i with witness := witness} :: rest

def transaction : Parser Transaction := do
  let version ← word
  let first ← vector input
  let (inputs, outputs, witness) ←
    if first.isEmpty then do
      let flag ← byte
      if flag != 1 then failure
      else
        let inputs ← vector input
        if inputs.isEmpty then failure
        else pure (inputs, ← vector output, true)
    else pure (first, ← vector output, false)
  let inputs ← if witness then witnesses inputs else pure inputs
  if witness && !(inputs.any fun i => !i.witness.isEmpty) then failure
  else return ⟨version.toInt32, inputs, outputs, ← word⟩

def header : Parser Header := do
  let version ← word
  let parent ← digest
  let root ← digest
  let time ← word
  let bits ← word
  let nonce ← word
  return ⟨version.toInt32, parent, root, time, bits, nonce⟩

def block : Parser Block := do
  let h ← header
  let txs ← vector transaction
  match txs with
  | [] => failure
  | cb :: txs => return ⟨h, cb, txs⟩

/-- Defense-in-depth byte integrity: success also checks the complete canonical
re-encoding. This is executable validation, not a premise about the parser. -/
def exact (p : Parser α) (encode : α → Bytes) (raw : Bytes) : Option α := do
  if 4000000 < raw.length then none
  else
    let (value, rest) ← p raw
    if rest.isEmpty && encode value == raw then some value else none

def decodeHeader := exact header Encoding.serializeHeader
def decodeTransaction := exact transaction (Encoding.serializeTransaction true)
def decodeBlock := exact block (Encoding.blockBytes true)

theorem exact_bytes (p : Parser α) (encode : α → Bytes) (raw : Bytes) (value : α)
    (h : exact p encode raw = some value) : encode value = raw ∧ p raw = some (value, []) := by
  unfold exact at h
  split at h
  · contradiction
  · cases e : p raw with
    | none => simp [e] at h
    | some result =>
        simp only [e, bind, Option.bind] at h
        split at h
        · rename_i valid
          cases h
          simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at valid
          rcases result with ⟨value, rest⟩
          simp only at valid ⊢
          rcases valid with ⟨rfl, he⟩
          exact ⟨he, rfl⟩
        · contradiction

theorem decodeBlock_bytes (raw : Bytes) (b : Block) (h : decodeBlock raw = some b) :
    Encoding.blockBytes true b = raw := (exact_bytes _ _ _ _ h).1

theorem decodeTransaction_bytes (raw : Bytes) (tx : Transaction)
    (h : decodeTransaction raw = some tx) : Encoding.serializeTransaction true tx = raw :=
  (exact_bytes _ _ _ _ h).1

theorem takeBytes_append (front rest : Bytes) :
    takeBytes front.length (front ++ rest) = some (front, rest) := by
  simp [takeBytes]

theorem littleValue_littleEndian (w n : ℕ) (h : n < 256 ^ w) : littleValue (littleEndian w n) = n := by
  induction w generalizing n with
  | zero => simp only [pow_zero] at h; have hz : n = 0 := by omega
            subst n
            rfl
  | succ w ih =>
      have hd : n / 256 < 256 ^ w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ, Nat.mul_comm] using h)
      simp only [littleEndian, littleValue, List.foldr_cons, UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod]
      change n % 256 + 256 * littleValue (littleEndian w (n / 256)) = n
      rw [ih _ hd]
      omega

theorem number_append (w n : ℕ) (rest : Bytes) (h : n < 256 ^ w) :
    number w (littleEndian w n ++ rest) = some (n, rest) := by
  have ht := takeBytes_append (littleEndian w n) rest
  rw [littleEndian_length] at ht
  simp [number, bind, pure, StateT.bind, StateT.pure, Functor.map, StateT.map, ht, littleValue_littleEndian w n h]

theorem digest_append (d : Digest) (rest : Bytes) :
    digest (Encoding.digestBytes d ++ rest) = some (d, rest) := by
  have ht := takeBytes_append (Encoding.digestBytes d) rest
  simp only [Encoding.digestBytes, littleEndian_length] at ht
  have he : Encoding.fromBytes (Encoding.digestBytes d) = d := by
    apply Fin.ext
    change littleValue (littleEndian 32 d.val) % hashSpace = d.val
    rw [littleValue_littleEndian _ _ (by simpa [hashSpace] using d.isLt), Nat.mod_eq_of_lt d.isLt]
  simp [digest, bind, pure, StateT.bind, StateT.pure, Functor.map, StateT.map, Encoding.digestBytes, ht, he,
    show Encoding.fromBytes (littleEndian 32 d.val) = d from he]

@[simp] theorem int32_roundtrip (v : Int32) : v.toUInt32.toInt32 = v := rfl

theorem word_append (w : UInt32) (rest : Bytes) :
    word (littleEndian 4 w.toNat ++ rest) = some (w, rest) := by
  simp [word, bind, pure, StateT.bind, StateT.pure, Functor.map, StateT.map,
    number_append 4 w.toNat rest (by simpa using w.toNat_lt)]

/-- A generic completeness theorem for all headers, including signed versions
and any suffix, independent of the decoder's re-encoding guard. -/
theorem header_append (h : Header) (rest : Bytes) :
    header (Encoding.serializeHeader h ++ rest) = some (h, rest) := by
  simp [header, Encoding.serializeHeader, List.append_assoc, bind, pure, StateT.bind, StateT.pure, Functor.map, StateT.map,
    word_append, digest_append]

/-- Candidate branches are lists of complete serialized blocks. Each is decoded
before the existing replay-and-work verifier sees it. -/
def decodeBranch (raw : List Bytes) : Option (List Block) := raw.mapM decodeBlock

def submit (p : Primitives) (now : ℕ) (raw : List Bytes) (n : Node) : Node × Admission :=
  match decodeBranch raw with
  | none => (n, .invalid)
  | some blocks => Bitcoin.submit p now blocks n

theorem submit_validated (p : Primitives) (now : ℕ) (raw : List Bytes) (n : Node)
    (hn : Validated p now n) : Validated p now (submit p now raw n).1 := by
  unfold submit
  split
  · exact hn
  · exact Bitcoin.submit_validated p now _ n hn

theorem submit_supply_cap (p : Primitives) (now : ℕ) (raw : List Bytes) (n : Node)
    (hn : Validated p now n) :
    balance (submit p now raw n).1.state.utxo + initialSubsidy ≤ scheduledSupply :=
  replay_supply_cap p now _ _ (submit_validated p now raw n hn)

inductive Request where
  | submit (candidate : List Bytes)
  | tip

def api : Protocol.Interface where
  Call := Request
  Reply
    | .submit _ => Admission
    | .tip => Header × ℕ × UTXO

def handle (p : Primitives) (now : ℕ) (c : Request) (n : Node) : Node × api.Reply c :=
  match c with
  | .submit candidate => submit p now candidate n
  | .tip => (n, (tip n.state, n.state.work, n.state.utxo))

noncomputable def service (p : Primitives) (now : ℕ) : Protocol.Service api where
  State := Node
  initial := PMF.pure initialNode
  invoke c n := PMF.pure (handle p now c n)

theorem handle_validated (p : Primitives) (now : ℕ) (c : Request) (n : Node)
    (hn : Validated p now n) : Validated p now (handle p now c n).1 := by
  cases c with
  | submit candidate => exact submit_validated p now candidate n hn
  | tip => exact hn

/-- Covers all adaptive service clients, arbitrary reply-dependent branches and
finite-support randomization, rather than only a recommended honest script. -/
theorem every_program_validated (p : Primitives) (now : ℕ) {X : Type}
    (program : Protocol.Program api X) (n : Node) (hn : Validated p now n) :
    ∀ out ∈ (program.eval (service p now) n).support, Validated p now out.1 := by
  induction program generalizing n with
  | pure x => intro out h; have eq : out = (n, x) := by simpa [Protocol.Program.eval] using h
              simpa [eq] using hn
  | call c next ih =>
    intro out h
    exact ih (handle p now c n).2 (handle p now c n).1 (handle_validated p now c n hn) out
      (by simpa [Protocol.Program.eval, service] using h)
  | sample count law next ih =>
    intro out h
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ih x n hn out hx

theorem every_program_supply_cap (p : Primitives) (now : ℕ) {X : Type}
    (program : Protocol.Program api X) :
    ∀ out ∈ (program.run (service p now)).support,
      balance out.1.state.utxo + initialSubsidy ≤ scheduledSupply := by
  intro out h
  have hv := every_program_validated p now program initialNode (by rfl) out
    (by simpa [Protocol.Program.run, service] using h)
  exact replay_supply_cap p now out.1.chain out.1.state hv

end Dovetail.Consensus.Bitcoin.Wire
