import Dovetail.Consensus.Bitcoin.Secp256k1
import Dovetail.Consensus.Bitcoin.ScriptHash

/-! Executable Script instruction semantics, with concrete ECDSA/Schnorr and
signature-message computations. Stack heads are the tops of the stacks.
Consensus flags and optional relay-policy flags are represented separately.
This module implements EvalScript; spend-path selection lives in ScriptVerify. -/
namespace Dovetail.Consensus.Bitcoin.Script

inductive Version where
  | base | witnessV0 | tapscript
  deriving Repr, DecidableEq, BEq

structure VerifyFlags extends Flags where
  minimalData : Bool := false
  strictEncoding : Bool := false
  lowS : Bool := false
  nullFail : Bool := false
  sigPushOnly : Bool := false
  cleanStack : Bool := false
  minimalIf : Bool := false
  discourageNops : Bool := false
  discourageWitness : Bool := false
  discourageTaproot : Bool := false
  discourageOpSuccess : Bool := false
  discouragePubKey : Bool := false
  constScriptCode : Bool := false
  witnessPubkeyType : Bool := false
  deriving Repr, DecidableEq

structure Context where
  transaction : Transaction
  inputIndex : ℕ
  spent : List Output
  flags : VerifyFlags
  version : Version := .base
  tap : SigHash.TapContext := {}
  deriving Repr, DecidableEq

structure Machine where
  stack : List Bytes := []
  alt : List Bytes := []
  conditions : List Bool := []
  opCount : ℕ := 0
  position : ℕ := 0
  codeStart : ℕ := 0
  codeSeparator : UInt32 := 0xffffffff
  budget : ℕ := 0
  deriving Repr, DecidableEq

def active (s : Machine) : Bool := s.conditions.all id
def boolean (b : Bool) : Bytes := if b then [1] else []
abbrev push (s : Machine) (value : Bytes) : Machine := {s with stack := value :: s.stack}
def stackBound (s : Machine) : Bool := decide (s.stack.length + s.alt.length ≤ 1000)
def numeric (c : Context) (value : Bytes) (limit : ℕ := 4) : Option ℤ :=
  number limit c.flags.minimalData value

def minimalPush (op : Instruction) : Bool :=
  if op.data.isEmpty then op.opcode == 0
  else if op.data.length = 1 ∧ (1 ≤ (op.data.headD 0).toNat ∧ (op.data.headD 0).toNat ≤ 16 ∨ op.data.headD 0 = 0x81) then false
  else if op.data.length ≤ 75 then op.opcode.toNat == op.data.length
  else if op.data.length ≤ 255 then op.opcode == 76
  else if op.data.length ≤ 65535 then op.opcode == 77 else true

def disabledOpcode (op : UInt8) : Bool :=
  [126,127,128,129,131,132,133,134,141,142,149,150,151,152,153].contains op

def successOpcode (op : UInt8) : Bool :=
  op == 80 || op == 98 || decide (126 ≤ op.toNat ∧ op.toNat ≤ 129) ||
  decide (131 ≤ op.toNat ∧ op.toNat ≤ 134) || decide (137 ≤ op.toNat ∧ op.toNat ≤ 138) ||
  decide (141 ≤ op.toNat ∧ op.toNat ≤ 142) || decide (149 ≤ op.toNat ∧ op.toNat ≤ 153) ||
  decide (187 ≤ op.toNat ∧ op.toNat ≤ 254)

def checkLockTime (c : Context) (value : ℤ) : Bool :=
  match c.transaction.inputs[c.inputIndex]? with
  | none => false
  | some i => decide (0 ≤ value ∧ value ≤ c.transaction.lockTime.toNat ∧
      (value < 500000000 ↔ c.transaction.lockTime.toNat < 500000000)) && i.sequence != 0xffffffff

def checkSequence (c : Context) (value : ℤ) : Bool :=
  if value < 0 then false
  else if value.toNat / 2^31 % 2 = 1 then true
  else match c.transaction.inputs[c.inputIndex]? with
    | none => false
    | some i => decide (2 ≤ c.transaction.version.toNat ∧ i.sequence.toNat / 2^31 % 2 = 0 ∧
        value.toNat / 2^22 % 2 = i.sequence.toNat / 2^22 % 2 ∧
        value.toNat % 65536 ≤ i.sequence.toNat % 65536)

def compressedKey (key : Bytes) : Bool :=
  decide (key.length = 33) && (key.head? == some 2 || key.head? == some 3)
def strictKey (key : Bytes) : Bool := compressedKey key || (decide (key.length = 65) && key.head? == some 4)

def signatureEncoding (c : Context) (sig key : Bytes) : Bool :=
  let der := if sig.isEmpty then true else
    (!(c.flags.strictDER || c.flags.lowS || c.flags.strictEncoding) || Secp256k1.strictDER sig) &&
    (!c.flags.lowS || ((Secp256k1.parseDER sig.dropLast).map fun rs => decide (rs.2 ≤ Secp256k1.n / 2)).getD false) &&
    (!c.flags.strictEncoding || decide (1 ≤ (sig.getLastD 0).toNat % 128 ∧ (sig.getLastD 0).toNat % 128 ≤ 3))
  der && (!c.flags.strictEncoding || strictKey key) &&
    (!(c.version == .witnessV0 && c.flags.witnessPubkeyType) || compressedKey key)

def ecdsaCheck (c : Context) (code sig key : Bytes) : Option Bool := do
  if !signatureEncoding c sig key then none else do
  if sig.isEmpty then some false else do
  let hashType := (sig.getLastD 0).toUInt32
  let digest ← if c.version == .witnessV0 then do
      let coin ← c.spent[c.inputIndex]?
      SigHash.witnessV0 c.transaction c.inputIndex code coin.value hashType
    else SigHash.legacy c.transaction c.inputIndex code hashType
  return Secp256k1.verifyECDSA key digest sig.dropLast

def schnorrCheck (c : Context) (s : Machine) (sig key : Bytes) : Bool :=
  if sig.length = 64 ∨ (sig.length = 65 ∧ sig.getLastD 0 ≠ 0) then
    let hashType := if sig.length = 64 then 0 else sig.getLastD 0
    let tap := {c.tap with codeSeparator := s.codeSeparator}
    match SigHash.taproot c.transaction c.inputIndex c.spent hashType tap with
    | none => false
    | some digest => Secp256k1.verifySchnorr key digest (sig.take 64)
  else false

def checkSig (c : Context) (script : Bytes) (s : Machine) (sig key : Bytes) : Option (Bool × Machine) := do
  if c.version == .tapscript then
    let budget ← if sig.isEmpty then some s.budget else
      if 50 ≤ s.budget then some (s.budget - 50) else none
    if key.isEmpty then none else do
    if key.length ≠ 32 ∧ c.flags.discouragePubKey then none else do
    if sig.isEmpty then some (false, {s with budget})
    else if key.length ≠ 32 ∨ schnorrCheck c s sig key = true then some (true, {s with budget}) else none
  else do
    let code := script.drop s.codeStart
    let cleaned := if c.version == .base then SigHash.findAndDelete (SigHash.pushData sig) code else code
    if c.version == .base && c.flags.constScriptCode && cleaned != code then none else do
    let valid ← ecdsaCheck c cleaned sig key
    if !valid && c.flags.nullFail && !sig.isEmpty then none else some (valid,s)

def multiMatch (c : Context) (code : Bytes) : List Bytes → List Bytes → Option Bool
  | [], _ => some true
  | _ :: _, [] => some false
  | sig :: sigs, key :: keys => do
      if sigs.length > keys.length then some false else do
      let valid ← ecdsaCheck c code sig key
      if valid then multiMatch c code sigs keys else multiMatch c code (sig :: sigs) keys
termination_by _ keys => keys.length

def checkMulti (c : Context) (script : Bytes) (s : Machine) (verify : Bool) : Option Machine := do
  if c.version == .tapscript then none else do
  let keyCountBytes ← s.stack.head?
  let keyCount ← numeric c keyCountBytes
  if keyCount < 0 ∨ 20 < keyCount then none else do
  let count := keyCount.toNat
  if s.stack.tail.length < count + 1 ∨ 201 < s.opCount + count then none else do
  let keys := s.stack.tail.take count
  let afterKeys := s.stack.tail.drop count
  let sigCount ← numeric c (afterKeys.headD [])
  if sigCount < 0 ∨ keyCount < sigCount then none else do
  if afterKeys.tail.length < sigCount.toNat + 1 then none else do
  let sigs := afterKeys.tail.take sigCount.toNat
  let afterSigs := afterKeys.tail.drop sigCount.toNat
  let original := script.drop s.codeStart
  let code := if c.version == .base then sigs.foldl (fun code sig => SigHash.findAndDelete (SigHash.pushData sig) code) original else original
  if c.version == .base && c.flags.constScriptCode && code != original then none else do
  let valid ← multiMatch c code sigs keys
  if !valid && c.flags.nullFail && sigs.any (! ·.isEmpty) then none else do
  if c.flags.nullDummy && !(afterSigs.headD []).isEmpty then none else do
  let next := {s with stack := afterSigs.tail, opCount := s.opCount + count}
  if verify then if valid then some next else none else some (push next (boolean valid))

def stackOperation (opcode : UInt8) (s : Machine) : Option Machine :=
  match opcode, s.stack with
  | 107, a :: rest => some {s with stack := rest, alt := a :: s.alt}
  | 108, _ => match s.alt with
      | a :: rest => some {s with stack := a :: s.stack, alt := rest}
      | _ => none
  | 109, _ :: _ :: rest => some {s with stack := rest}
  | 110, a :: b :: rest => some {s with stack := a :: b :: a :: b :: rest}
  | 111, a :: b :: d :: rest => some {s with stack := a :: b :: d :: a :: b :: d :: rest}
  | 112, a :: b :: d :: e :: rest => some {s with stack := d :: e :: a :: b :: d :: e :: rest}
  | 113, a :: b :: d :: e :: f :: g :: rest => some {s with stack := f :: g :: a :: b :: d :: e :: rest}
  | 114, a :: b :: d :: e :: rest => some {s with stack := d :: e :: a :: b :: rest}
  | 115, a :: _ => some (if truth a then push s a else s)
  | 116, _ => some (push s (encodeNumber s.stack.length))
  | 117, _ :: rest => some {s with stack := rest}
  | 118, a :: _ => some (push s a)
  | 119, a :: _ :: rest => some {s with stack := a :: rest}
  | 120, _ :: b :: _ => some (push s b)
  | 123, a :: b :: d :: rest => some {s with stack := d :: a :: b :: rest}
  | 124, a :: b :: rest => some {s with stack := b :: a :: rest}
  | 125, a :: b :: rest => some {s with stack := a :: b :: a :: rest}
  | 130, a :: _ => some (push s (encodeNumber a.length))
  | _, _ => none

def unaryNumber (op : UInt8) (value : ℤ) : Option ℤ :=
  match op with
  | 139 => some (value + 1)
  | 140 => some (value - 1)
  | 143 => some (-value)
  | 144 => some value.natAbs
  | 145 => some (if value = 0 then 1 else 0)
  | 146 => some (if value ≠ 0 then 1 else 0)
  | _ => none

def binaryNumber (op : UInt8) (a b : ℤ) : Option ℤ :=
  match op with
  | 147 => some (a + b)
  | 148 => some (a - b)
  | 154 => some (if a ≠ 0 ∧ b ≠ 0 then 1 else 0)
  | 155 => some (if a ≠ 0 ∨ b ≠ 0 then 1 else 0)
  | 156 | 157 => some (if a = b then 1 else 0)
  | 158 => some (if a ≠ b then 1 else 0)
  | 159 => some (if a < b then 1 else 0)
  | 160 => some (if a > b then 1 else 0)
  | 161 => some (if a ≤ b then 1 else 0)
  | 162 => some (if a ≥ b then 1 else 0)
  | 163 => some (min a b)
  | 164 => some (max a b)
  | _ => none

def hashOperation (op : UInt8) (value : Bytes) : Option Bytes :=
  match op with
  | 166 => some (ScriptHash.ripemd160 value)
  | 167 => some (ScriptHash.sha1 value)
  | 168 => some (Encoding.sha256 value)
  | 169 => some (ScriptHash.hash160 value)
  | 170 => some (Encoding.sha256d value)
  | _ => none

def executeOp (c : Context) (script rest : Bytes) (op : Instruction) (s : Machine) : Option Machine := do
  let opcode := op.opcode
  if opcode == 99 || opcode == 100 then
    if active s then do
      let value ← s.stack.head?
      if (c.version == .tapscript || (c.version == .witnessV0 && c.flags.minimalIf)) &&
          !(value.isEmpty || value == [1]) then none else do
      let condition := if opcode == 99 then truth value else !truth value
      return {s with stack := s.stack.tail, conditions := condition :: s.conditions}
    else some {s with conditions := false :: s.conditions}
  else if opcode == 103 then
    match s.conditions with
    | b :: conditions => some {s with conditions := (!b) :: conditions}
    | _ => none
  else if opcode == 104 then
    match s.conditions with
    | _ :: conditions => some {s with conditions}
    | _ => none
  else if opcode == 101 || opcode == 102 then none
  else if !active s then some s
  else if opcode.toNat ≤ 78 then
    if c.flags.minimalData && !minimalPush op then none else some (push s op.data)
  else if opcode == 79 then some (push s [0x81])
  else if 81 ≤ opcode.toNat ∧ opcode.toNat ≤ 96 then some (push s [UInt8.ofNat (opcode.toNat - 80)])
  else if opcode == 97 then some s
  else if opcode == 105 then
    match s.stack with
    | a :: tail => if truth a then some {s with stack := tail} else none
    | _ => none
  else if opcode == 106 then none
  else if opcode == 121 || opcode == 122 then do
    let bytes ← s.stack.head?
    let index ← numeric c bytes
    if index < 0 then none else do
    let value ← s.stack.tail[index.toNat]?
    return {s with stack := value :: (if opcode == 122 then s.stack.tail.eraseIdx index.toNat else s.stack.tail)}
  else if (107 ≤ opcode.toNat ∧ opcode.toNat ≤ 125) ∨ opcode = 130 then stackOperation opcode s
  else if opcode == 135 || opcode == 136 then
    match s.stack with
    | a :: b :: tail =>
        if opcode == 136 then if a == b then some {s with stack := tail} else none
        else some {s with stack := boolean (a == b) :: tail}
    | _ => none
  else if 139 ≤ opcode.toNat ∧ opcode.toNat ≤ 146 then do
    let value ← s.stack.head?
    let result ← unaryNumber opcode (← numeric c value)
    return {s with stack := encodeNumber result :: s.stack.tail}
  else if 147 ≤ opcode.toNat ∧ opcode.toNat ≤ 164 then
    match s.stack with
    | b :: a :: tail => do
        let result ← binaryNumber opcode (← numeric c a) (← numeric c b)
        if opcode == 157 then if result ≠ 0 then some {s with stack := tail} else none
        else some {s with stack := encodeNumber result :: tail}
    | _ => none
  else if opcode == 165 then
    match s.stack with
    | upper :: lower :: value :: tail => do
        let x ← numeric c value; let low ← numeric c lower; let high ← numeric c upper
        return {s with stack := boolean (decide (low ≤ x ∧ x < high)) :: tail}
    | _ => none
  else if 166 ≤ opcode.toNat ∧ opcode.toNat ≤ 170 then do
    let value ← s.stack.head?
    let result ← hashOperation opcode value
    return {s with stack := result :: s.stack.tail}
  else if opcode == 171 then some {s with codeStart := script.length - rest.length, codeSeparator := UInt32.ofNat s.position}
  else if opcode == 172 || opcode == 173 then
    match s.stack with
    | key :: sig :: tail => do
        let (valid, next) ← checkSig c script {s with stack := tail} sig key
        if opcode == 173 then if valid then some next else none else some (push next (boolean valid))
    | _ => none
  else if opcode == 174 || opcode == 175 then checkMulti c script s (opcode == 175)
  else if opcode == 177 || opcode == 178 then
    if (opcode == 177 && !c.flags.checkLockTime) || (opcode == 178 && !c.flags.checkSequence) then some s
    else do
      let value ← s.stack.head?
      let value ← numeric c value 5
      if (if opcode == 177 then checkLockTime c value else checkSequence c value) then some s else none
  else if opcode == 176 || decide (179 ≤ opcode.toNat ∧ opcode.toNat ≤ 185) then
    if c.flags.discourageNops then none else some s
  else if opcode == 186 && c.version == .tapscript then
    match s.stack with
    | key :: value :: sig :: tail => do
        let value ← numeric c value
        let (valid,next) ← checkSig c script {s with stack := tail} sig key
        return push next (encodeNumber (value + if valid then 1 else 0))
    | _ => none
  else none

def step (c : Context) (script rest : Bytes) (op : Instruction) (s : Machine) : Option Machine := do
  let count := s.opCount + if 96 < op.opcode.toNat then 1 else 0
  if op.data.length > 520 || disabledOpcode op.opcode ||
      (c.version != .tapscript && decide (201 < count)) ||
      (c.version == .base && c.flags.constScriptCode && op.opcode == 171) then none else do
  let next ← executeOp c script rest op {s with opCount := count}
  if stackBound next then some {next with position := s.position + 1} else none

def runFuel (c : Context) (script : Bytes) : ℕ → Bytes → Machine → Option Machine
  | _, [], s => if s.conditions.isEmpty then some s else none
  | 0, _ :: _, _ => none
  | fuel + 1, remaining@(_ :: _), s => do
      let (op, rest) ← getOp remaining
      let next ← step c script rest op s
      runFuel c script fuel rest next

def evaluate (c : Context) (script : Bytes) (stack : List Bytes) (budget : ℕ := 0) : Option Machine :=
  if c.version != .tapscript && decide (10000 < script.length) then none
  else runFuel c script script.length script {stack, budget}

theorem step_stack_bound (c : Context) (script rest : Bytes) (op : Instruction) (s next : Machine)
    (h : step c script rest op s = some next) : next.stack.length + next.alt.length ≤ 1000 := by
  unfold step at h
  generalize hc : s.opCount + (if 96 < op.opcode.toNat then 1 else 0) = count at h
  dsimp only at h
  split at h
  · contradiction
  · simp only [Option.bind_eq_bind] at h
    cases he : executeOp c script rest op {s with opCount := count} with
    | none => simp [he] at h
    | some result =>
        simp only [he, Option.bind_some] at h
        try dsimp only [Option.bind] at h
        split at h
        · cases h
          simpa [stackBound] using (by assumption : stackBound result = true)
        · contradiction

end Dovetail.Consensus.Bitcoin.Script
