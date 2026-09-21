import Dovetail.Consensus.Bitcoin.ScriptSyntax

/-! Concrete legacy, P2SH and witness-v0 transaction sigop costs. Taproot uses
its separate execution budget, which belongs to the Script interpreter. -/
namespace Dovetail.Consensus.Bitcoin.Sigops
open Script

def opcodeCost (accurate : Bool) (last op : UInt8) : ℕ :=
  if op == 0xac || op == 0xad then 1
  else if op == 0xae || op == 0xaf then
    if accurate && decide (81 ≤ last.toNat ∧ last.toNat ≤ 96) then last.toNat - 80 else 20
  else 0

def countFuel (accurate : Bool) : ℕ → UInt8 → Bytes → ℕ
  | 0, _, _ => 0
  | fuel + 1, last, script =>
      match getOp script with
      | none => 0
      | some (op, rest) => opcodeCost accurate last op.opcode + countFuel accurate fuel op.opcode rest

def count (accurate : Bool) (script : Bytes) : ℕ := countFuel accurate script.length 0xff script

/-- Unbounded instruction-by-instruction counting semantics. A malformed push
ends counting, as in Core; it does not erase costs already encountered. -/
inductive Scan (accurate : Bool) : UInt8 → Bytes → ℕ → Prop
  | stop (last script) (h : getOp script = none) : Scan accurate last script 0
  | step (last script op rest total) (h : getOp script = some (op, rest))
      (tail : Scan accurate op.opcode rest total) :
      Scan accurate last script (opcodeCost accurate last op.opcode + total)

theorem countFuel_scan (accurate : Bool) (fuel : ℕ) (last : UInt8) (script : Bytes)
    (enough : script.length ≤ fuel) : Scan accurate last script (countFuel accurate fuel last script) := by
  induction fuel generalizing last script with
  | zero =>
      have : script = [] := List.length_eq_zero_iff.mp (by omega)
      subst script
      exact .stop last [] rfl
  | succ fuel ih =>
      simp only [countFuel]
      split
      · rename_i h; exact .stop last script h
      · rename_i op rest h
        have progress := getOp_progress script op rest h
        exact .step last script op rest _ h (ih op.opcode rest (by omega))

theorem scan_unique (accurate : Bool) (last : UInt8) (script : Bytes) (m n : ℕ)
    (hm : Scan accurate last script m) (hn : Scan accurate last script n) : m = n := by
  induction hm generalizing n with
  | stop last script h =>
      cases hn with
      | stop => rfl
      | step _ _ _ _ _ e _ => simp [h] at e
  | step last script op rest total h tail ih =>
      cases hn with
      | stop _ _ e => simp [h] at e
      | step _ _ op' rest' total' e tail' =>
          have eq := Option.some.inj (h.symm.trans e)
          cases eq
          rw [ih total' tail']

theorem count_specification (accurate : Bool) (script : Bytes) (n : ℕ) :
    count accurate script = n ↔ Scan accurate 0xff script n := by
  constructor
  · intro h; rw [← h]; exact countFuel_scan accurate script.length 0xff script (by omega)
  · exact scan_unique accurate 0xff script _ n
      (countFuel_scan accurate script.length 0xff script (by omega))

def legacy (tx : Transaction) : ℕ :=
  (tx.inputs.map fun i => count false i.scriptSig).sum +
    (tx.outputs.map fun o => count false o.script).sum

def witnessCost (version : ℕ) (program : Bytes) (witness : List Bytes) : ℕ :=
  if version = 0 then
    if program.length = 20 then 1
    else if program.length = 32 then count true (witness.getLast?.getD []) else 0
  else 0

def inputWitnessCost (flags : Flags) (i : Input) (script : Bytes) : ℕ :=
  if !flags.witness then 0
  else match witnessProgram script with
    | some (v, program) => witnessCost v program i.witness
    | none => if p2sh script then
        match lastPushData i.scriptSig with
        | none => 0
        | some redeem => match witnessProgram redeem with
          | none => 0
          | some (v, program) => witnessCost v program i.witness
      else 0

def inputCost (flags : Flags) (i : Input) (coin : Coin) : ℕ :=
  (if flags.p2sh && p2sh coin.output.script then count true ((lastPushData i.scriptSig).getD []) * 4 else 0) +
    inputWitnessCost flags i coin.output.script

/-- Every input is looked up in the pre-transaction view, not the block's parent
view. Unknown inputs contribute zero here and are rejected by UTXO execution. -/
def transactionCost (flags : Flags) (tx : Transaction) (u : UTXO) : ℕ :=
  legacy tx * 4 + if isCoinbase tx then 0 else
    (tx.inputs.map fun i => match u.find? (fun x => x.1 == i.previous) with
      | none => 0
      | some (_, c) => inputCost flags i c).sum

/-- Construct the next counting view. It mirrors input removal and output
creation; authorization, maturity and amounts are checked by the actual executor. -/
def removeInputs : List Input → UTXO → UTXO
  | [], u => u
  | i :: is, u => removeInputs is ((takeCoin i.previous u).map Prod.snd |>.getD u)

def transactionView (identify : Transaction → Digest) (height : ℕ) (tx : Transaction) (u : UTXO) : UTXO :=
  createOutputs (identify tx) height false tx.outputs ++ removeInputs tx.inputs u

def transactionsCost (identify : Transaction → Digest) (flags : Flags) (height : ℕ) : List Transaction → UTXO → ℕ
  | [], _ => 0
  | tx :: txs, u => transactionCost flags tx u +
      transactionsCost identify flags height txs (transactionView identify height tx u)

def blockCost (identify : Transaction → Digest) (flags : Flags) (height : ℕ)
    (u : UTXO) (coinbase : Transaction) (txs : List Transaction) : ℕ :=
  legacy coinbase * 4 + transactionsCost identify flags height txs
    (createOutputs (identify coinbase) height true coinbase.outputs ++ u)

/-- Each charge uses the actual pre-spend view of an accepted transaction.
The transition in this specification is the UTXO executor, not transactionView. -/
inductive ExecutionCost (identify : Transaction → Digest) (verify : UTXO → ScriptChecker)
    (height time : ℕ) (flags : Flags) : List Transaction → UTXO → UTXO → ℕ → Prop
  | nil (u) : ExecutionCost identify verify height time flags [] u u 0
  | cons (tx txs u next final fee total)
      (accepted : applyTransaction identify (verify u) height time tx u = some (next, fee))
      (tail : ExecutionCost identify verify height time flags txs next final total) :
      ExecutionCost identify verify height time flags (tx :: txs) u final
        (transactionCost flags tx u + total)

theorem opcodeCost_le (accurate : Bool) (last op : UInt8) : opcodeCost accurate last op ≤ 20 := by
  unfold opcodeCost
  split
  · omega
  · split
    · split
      · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
      · omega
    · omega

theorem countFuel_le (accurate : Bool) (fuel : ℕ) (last : UInt8) (script : Bytes) :
    countFuel accurate fuel last script ≤ 20 * fuel := by
  induction fuel generalizing last script with
  | zero => simp [countFuel]
  | succ fuel ih =>
      simp only [countFuel]
      split
      · omega
      · rename_i op rest h
        have := opcodeCost_le accurate last op.opcode
        have := ih op.opcode rest
        omega

theorem count_le (accurate : Bool) (script : Bytes) : count accurate script ≤ 20 * script.length :=
  countFuel_le accurate script.length 0xff script

theorem spendInputs_view (verify : ScriptChecker) (tx : Transaction) (height : ℕ)
    (inputs : List Input) (index : ℕ) (u rest : UTXO) (amount : ℕ)
    (h : spendInputs verify tx height inputs index u = some (rest, amount)) : removeInputs inputs u = rest := by
  induction inputs generalizing index u rest amount with
  | nil => simp only [spendInputs, Option.some.injEq, Prod.mk.injEq] at h; exact h.1
  | cons i inputs ih =>
      simp only [spendInputs] at h
      cases e : takeCoin i.previous u with
      | none => simp [e] at h
      | some out =>
          simp only [e, bind, Option.bind] at h
          split at h
          · cases f : spendInputs verify tx height inputs (index + 1) out.2 with
            | none => simp [f] at h
            | some tail =>
                simp only [f, bind, Option.bind] at h
                split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  simpa [removeInputs, e] using ih (index + 1) out.2 tail.1 tail.2 f
                · contradiction
          · contradiction

theorem transactionView_agrees (identify : Transaction → Digest) (verify : ScriptChecker)
    (height time : ℕ) (tx : Transaction) (u final : UTXO) (fee : ℕ)
    (h : applyTransaction identify verify height time tx u = some (final, fee)) :
    transactionView identify height tx u = final := by
  unfold applyTransaction at h
  split at h
  · contradiction
  · cases e : spendInputs verify tx height tx.inputs 0 u with
    | none => simp [e] at h
    | some out =>
        simp only [e, bind, Option.bind] at h
        split at h
        · cases h
          simp [transactionView, spendInputs_view verify tx height tx.inputs 0 u out.1 out.2 e]
        · contradiction

end Dovetail.Consensus.Bitcoin.Sigops
