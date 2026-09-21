import Dovetail.Consensus.Bitcoin.ScriptMachine

/-! Concrete Bitcoin spend-path selection: legacy, P2SH, witness v0, Taproot
key/script paths, and specified upgrade behavior. No signature checker callback
is used here. Operational safety proofs do not assert cryptographic hardness or
all-input correspondence with Bitcoin Core. -/
namespace Dovetail.Consensus.Bitcoin.Script

def pushOnly (script : Bytes) : Bool :=
  (decode script).map (fun ops => ops.all fun op => decide (op.opcode.toNat ≤ 96)) |>.getD false

def succeeds (stack : List Bytes) : Bool := (stack.head?).map truth |>.getD false
def cleanSuccess (stack : List Bytes) : Bool := match stack with
  | [value] => truth value
  | _ => false

/-- OP_SUCCESS scanning precedes all initial stack/element limits. Malformed
instructions before the first success opcode still fail. -/
def scanSuccess : ℕ → Bytes → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | fuel + 1, bytes@(_ :: _) => do
      let (op, rest) ← getOp bytes
      if successOpcode op.opcode then some true else scanSuccess fuel rest

def executeWitness (c : Context) (script : Bytes) (stack : List Bytes) (budget : ℕ := 0) : Bool :=
  let result : Option Bool := do
    if c.version == .tapscript then do
      let success ← scanSuccess script.length script
      if success then some (!c.flags.discourageOpSuccess)
      else if stack.length > 1000 ∨ stack.any (fun bs => decide (520 < bs.length)) = true then none
      else do
        let final ← evaluate c script stack budget
        return cleanSuccess final.stack
    else if stack.any (fun bs => decide (520 < bs.length)) then none
    else do
      let final ← evaluate c script stack budget
      return cleanSuccess final.stack
  result.getD false

def p2pkh (keyHash : Bytes) : Bytes := [0x76, 0xa9, 20] ++ keyHash ++ [0x88, 0xac]
def tapLeaf (version : UInt8) (script : Bytes) : Bytes :=
  SigHash.taggedHash "TapLeaf" (version :: Encoding.serializeBytes script)

def tapBranch (a b : Bytes) : Bytes :=
  SigHash.taggedHash "TapBranch" (if compare a b == .lt then a ++ b else b ++ a)

def tapMerkle (control leaf : Bytes) : Bytes :=
  (List.range ((control.length - 33) / 32)).foldl
    (fun hash i => tapBranch hash ((control.drop (33 + 32 * i)).take 32)) leaf

def tapCommitment (control program leaf : Bytes) : Bool :=
  let internal := (control.drop 1).take 32
  let tweak := Secp256k1.readBE (SigHash.taggedHash "TapTweak" (internal ++ tapMerkle control leaf))
  if tweak < Secp256k1.n then
    match Secp256k1.liftX (Secp256k1.readBE internal) with
    | none => false
    | some point =>
        match Secp256k1.add (some point) (Secp256k1.mul (some Secp256k1.generator) tweak) with
        | none => false
        | some result => result.x == Secp256k1.readBE program && result.y % 2 == (control.headD 0).toNat % 2
  else false

def witnessSize (witness : List Bytes) : ℕ :=
  (Encoding.compactSize witness.length ++ witness.flatMap Encoding.serializeBytes).length

def verifyWitness (c : Context) (version : ℕ) (program : Bytes) (wrapped : Bool)
    (witness : List Bytes) : Bool :=
  if version = 0 then
    if program.length = 32 then
      match witness.reverse with
      | script :: stack => Encoding.sha256 script == program &&
          executeWitness {c with version := .witnessV0} script stack
      | _ => false
    else if program.length = 20 then decide (witness.length = 2) &&
      executeWitness {c with version := .witnessV0} (p2pkh program) witness.reverse
    else false
  else if version = 1 ∧ program.length = 32 ∧ wrapped = false then
    if !c.flags.taproot then true else
    let result : Option Bool := do
      let (annex, stack) := match witness.reverse with
        | last :: next :: rest =>
            if last.head? == some 0x50 then (some last, next :: rest) else (none, witness.reverse)
        | _ => (none, witness.reverse)
      match stack with
      | [] => none
      | [signature] =>
          some (schnorrCheck {c with tap := {annex}} {} signature program)
      | control :: script :: arguments =>
          if control.length < 33 ∨ 4129 < control.length ∨ (control.length - 33) % 32 ≠ 0 then none
          else do
            let leafVersion := (control.headD 0) &&& 0xfe
            let leaf := tapLeaf leafVersion script
            if !tapCommitment control program leaf then none
            else if leafVersion == 0xc0 then
              some (executeWitness {c with version := .tapscript, tap := {annex, leaf := some leaf}}
                script arguments (witnessSize witness + 50))
            else some (!c.flags.discourageTaproot)
    result.getD false
  else if version = 1 ∧ program = [0x4e, 0x73] ∧ wrapped = false then true
  else !c.flags.discourageWitness

/-- VerifyScript's two evaluations reset the alt/conditional stacks. Witness
success provides its own clean-stack rule; unexpected witness data is rejected. -/
def verify (c : Context) (scriptSig scriptPubKey : Bytes) (witness : List Bytes) : Bool :=
  let result : Option Bool := do
    if (c.flags.witness && !c.flags.p2sh) || (c.flags.cleanStack && !(c.flags.p2sh && c.flags.witness)) then none else do
    if c.flags.sigPushOnly && !pushOnly scriptSig then none else do
    let initial ← evaluate {c with version := .base} scriptSig []
    let locking ← evaluate {c with version := .base} scriptPubKey initial.stack
    if !succeeds locking.stack then none else do
    match if c.flags.witness then witnessProgram scriptPubKey else none with
    | some (version, program) =>
        if scriptSig.isEmpty then some (verifyWitness c version program false witness) else none
    | none =>
        if c.flags.p2sh && p2sh scriptPubKey then do
          if !pushOnly scriptSig then none else do
          let redeem ← initial.stack.head?
          let final ← evaluate {c with version := .base} redeem initial.stack.tail
          if !succeeds final.stack then none else do
          match if c.flags.witness then witnessProgram redeem else none with
          | some (version, program) =>
              if scriptSig == SigHash.pushData redeem then some (verifyWitness c version program true witness) else none
          | none => some ((!c.flags.cleanStack || cleanSuccess final.stack) && (!c.flags.witness || witness.isEmpty))
        else some ((!c.flags.cleanStack || cleanSuccess locking.stack) && (!c.flags.witness || witness.isEmpty))
  result.getD false

def spentOutputs (tx : Transaction) (utxo : UTXO) : Option (List Output) :=
  tx.inputs.mapM fun input => (takeCoin input.previous utxo).map fun pair => pair.1.output

def checker (flags : VerifyFlags) (utxo : UTXO) : ScriptChecker := fun tx index coin =>
  match tx.inputs[index]?, spentOutputs tx utxo with
  | some input, some spent =>
      verify ⟨tx, index, spent, flags, .base, {}⟩ input.scriptSig coin.output.script input.witness
  | _, _ => false

theorem cleanSuccess_iff (stack : List Bytes) :
    cleanSuccess stack = true ↔ ∃ value, stack = [value] ∧ truth value = true := by
  cases stack with
  | nil => simp [cleanSuccess]
  | cons value tail => cases tail <;> simp [cleanSuccess]

end Dovetail.Consensus.Bitcoin.Script
