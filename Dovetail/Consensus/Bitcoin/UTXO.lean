import Dovetail.Consensus.Bitcoin.Arithmetic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Ordered UTXO execution. Scripts and transaction identifiers are raw external
functions, NOT correctness axioms. Safety of amounts holds even if scripts accept
everything. BIP30 historical exceptions, wire decoding and script semantics are
outside this normalized post-activation model. -/
namespace Dovetail.Consensus.Bitcoin

abbrev Digest := Fin hashSpace
abbrev Bytes := List UInt8
abbrev OutPoint := Digest × UInt32

structure Output where
  value : ℕ
  script : Bytes
  deriving Repr, DecidableEq

structure Input where
  previous : OutPoint
  scriptSig : Bytes := []
  sequence : UInt32 := 0xffffffff
  witness : List Bytes := []
  deriving Repr, DecidableEq

structure Transaction where
  /-- Core's transaction version is unsigned; high-bit versions still enable
  BIP68/CSV. The distinct block-header version remains signed. -/
  version : UInt32 := 2
  inputs : List Input
  outputs : List Output
  lockTime : UInt32 := 0
  deriving Repr, DecidableEq

structure Coin where
  output : Output
  height : ℕ
  coinbase : Bool
  deriving Repr, DecidableEq

abbrev UTXO := List (OutPoint × Coin)
def balance (u : UTXO) : ℕ := (u.map fun x => x.2.output.value).sum
def unique (u : UTXO) : Prop := (u.map Prod.fst).Nodup
instance (u : UTXO) : Decidable (unique u) := inferInstanceAs (Decidable (u.map Prod.fst).Nodup)

/-- Remove one identified output, returning its data. Outputs are not inserted
until every input has been consumed, so an intra-transaction retry cannot spend
a newly created output. -/
def takeCoin (key : OutPoint) : UTXO → Option (Coin × UTXO)
  | [] => none
  | x :: xs => if x.1 = key then some (x.2, xs) else
      (takeCoin key xs).map fun out => (out.1, x :: out.2)

theorem takeCoin_balance (key : OutPoint) (u : UTXO) (c : Coin) (rest : UTXO)
    (h : takeCoin key u = some (c, rest)) : balance rest + c.output.value = balance u := by
  induction u generalizing rest with
  | nil => simp [takeCoin] at h
  | cons x xs ih =>
    simp only [takeCoin] at h
    split at h
    · cases h; simp [balance, Nat.add_comm]
    · cases e : takeCoin key xs with
      | none => simp [e] at h
      | some out =>
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have := ih out.2 e
        simp only [balance, List.map_cons, List.sum_cons] at *
        omega

theorem takeCoin_subset (key : OutPoint) (u : UTXO) (c : Coin) (rest : UTXO)
    (h : takeCoin key u = some (c, rest)) : rest.Sublist u := by
  induction u generalizing rest with
  | nil => simp [takeCoin] at h
  | cons x xs ih =>
    simp only [takeCoin] at h
    split at h
    · cases h; exact List.Sublist.cons _ (List.Sublist.refl _)
    · cases e : takeCoin key xs with
      | none => simp [e] at h
      | some out =>
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact (ih out.2 e).cons_cons _

theorem takeCoin_absent (key : OutPoint) (u : UTXO) (c : Coin) (rest : UTXO)
    (hu : unique u) (h : takeCoin key u = some (c, rest)) : key ∉ rest.map Prod.fst := by
  induction u generalizing rest with
  | nil => simp [takeCoin] at h
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hu
    simp only [takeCoin] at h
    split at h
    · rename_i eq; cases h; simpa [← eq] using hn.1
    · rename_i ne
      cases e : takeCoin key xs with
      | none => simp [e] at h
      | some out =>
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm ne, ih out.2 hn.2 e⟩

theorem takeCoin_missing (key : OutPoint) (u : UTXO) (h : key ∉ u.map Prod.fst) :
    takeCoin key u = none := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [takeCoin, Ne.symm h.1, ih h.2]

def mature (height : ℕ) (c : Coin) : Bool := !c.coinbase || decide (c.height + 100 ≤ height)

/-- The checker receives the entire transaction, input index, and actual spent
coin. Implementations can inspect signatures, scripts and witnesses; no theorem
of authorization is silently assumed here. -/
abbrev ScriptChecker := Transaction → ℕ → Coin → Bool

def spendInputs (verify : ScriptChecker) (tx : Transaction) (height : ℕ) :
    List Input → ℕ → UTXO → Option (UTXO × ℕ)
  | [], _, u => some (u, 0)
  | i :: inputs, index, u => do
      let (c, rest) ← takeCoin i.previous u
      if mature height c && verify tx index c then
        let (final, amount) ← spendInputs verify tx height inputs (index + 1) rest
        if c.output.value + amount ≤ maxMoney then some (final, c.output.value + amount) else none
      else none

theorem spendInputs_conservation (verify : ScriptChecker) (tx : Transaction) (height : ℕ)
    (inputs : List Input) (index : ℕ) (u rest : UTXO) (amount : ℕ)
    (h : spendInputs verify tx height inputs index u = some (rest, amount)) :
    balance rest + amount = balance u := by
  induction inputs generalizing index u rest amount with
  | nil => simp only [spendInputs, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl⟩; omega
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
            rcases h with ⟨rfl,rfl⟩
            have := ih (index + 1) out.2 tail.1 tail.2 f
            have := takeCoin_balance i.previous u out.1 out.2 e
            omega
          · contradiction
      · contradiction

def outputValue (tx : Transaction) : ℕ := (tx.outputs.map Output.value).sum
/-- Bitcoin Core's syntactic UTXO pruning rule. This is not a decision procedure
for all scripts that can never be satisfied. -/
def unspendable (o : Output) : Bool :=
  o.script.head? == some 0x6a || decide (10000 < o.script.length)

/-- Burned output value is not a transaction fee and cannot be claimed by miners. -/
def burnedValue (outputs : List Output) : ℕ :=
  (outputs.map fun o => if unspendable o then o.value else 0).sum

def transactionBurns (txs : List Transaction) : ℕ :=
  (txs.map fun tx => burnedValue tx.outputs).sum

/-- Advance the wire output index even when an output is pruned. -/
def createOutputsFrom (id : Digest) (height : ℕ) (coinbase : Bool) : ℕ → List Output → UTXO
  | _, [] => []
  | index, o :: rest =>
      let tail := createOutputsFrom id height coinbase (index + 1) rest
      if unspendable o then tail else ((id, UInt32.ofNat index), ⟨o, height, coinbase⟩) :: tail

def createOutputs (id : Digest) (height : ℕ) (coinbase : Bool) (outputs : List Output) : UTXO :=
  createOutputsFrom id height coinbase 0 outputs

theorem createOutputsFrom_balance (id : Digest) (height : ℕ) (coinbase : Bool)
    (outputs : List Output) (index : ℕ) :
    balance (createOutputsFrom id height coinbase index outputs) + burnedValue outputs =
      (outputs.map Output.value).sum := by
  induction outputs generalizing index with
  | nil => simp [createOutputsFrom, balance, burnedValue]
  | cons o os ih =>
      have ht := ih (index + 1)
      cases h : unspendable o <;>
        simp [createOutputsFrom, burnedValue, balance, h] at * <;> omega

theorem createOutputs_balance (id : Digest) (height : ℕ) (coinbase : Bool) (outputs : List Output) :
    balance (createOutputs id height coinbase outputs) + burnedValue outputs =
      (outputs.map Output.value).sum := createOutputsFrom_balance id height coinbase outputs 0

theorem createOutputsFrom_spendable (id : Digest) (height : ℕ) (coinbase : Bool)
    (outputs : List Output) (index : ℕ) (x : OutPoint × Coin)
    (hx : x ∈ createOutputsFrom id height coinbase index outputs) : unspendable x.2.output = false := by
  induction outputs generalizing index with
  | nil => simp [createOutputsFrom] at hx
  | cons o os ih =>
      cases h : unspendable o with
      | true => simp [createOutputsFrom, h] at hx; exact ih _ hx
      | false =>
          simp only [createOutputsFrom, h, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact h
          · exact ih _ hx

theorem createOutputs_spendable (id : Digest) (height : ℕ) (coinbase : Bool)
    (outputs : List Output) (x : OutPoint × Coin) (hx : x ∈ createOutputs id height coinbase outputs) :
    unspendable x.2.output = false := createOutputsFrom_spendable id height coinbase outputs 0 x hx

def freshId (id : Digest) (u : UTXO) : Bool := u.all fun x => decide (x.1.1 ≠ id)

/-- Absolute finality, with BIP113 median time supplied by the parent chain.
Equality with the lock is insufficient; all-final sequences bypass the lock. -/
def isFinal (tx : Transaction) (height medianTime : ℕ) : Bool :=
  tx.lockTime == 0 || decide (tx.lockTime.toNat < if tx.lockTime.toNat < 500000000 then height else medianTime) ||
    tx.inputs.all (fun i => i.sequence == 0xffffffff)

def applyTransaction (identify : Transaction → Digest) (verify : ScriptChecker)
    (height medianTime : ℕ) (tx : Transaction) (u : UTXO) : Option (UTXO × ℕ) := do
  if tx.inputs.isEmpty || tx.outputs.isEmpty ||
      tx.inputs.any (fun i => decide (i.previous.1.val = 0 ∧ i.previous.2 = 0xffffffff)) ||
      !isFinal tx height medianTime ||
      !freshId (identify tx) u then none
  else
    let (rest, amount) ← spendInputs verify tx height tx.inputs 0 u
    let outputs := createOutputs (identify tx) height false tx.outputs
    if outputValue tx ≤ amount ∧ outputValue tx ≤ maxMoney ∧ unique (outputs ++ rest) then
      some (outputs ++ rest, amount - outputValue tx)
    else none

theorem transaction_conservation (identify : Transaction → Digest) (verify : ScriptChecker)
    (height medianTime : ℕ) (tx : Transaction) (u final : UTXO) (fee : ℕ)
    (h : applyTransaction identify verify height medianTime tx u = some (final, fee)) :
    balance final + fee + burnedValue tx.outputs = balance u ∧ unique final := by
  unfold applyTransaction at h
  split at h
  · contradiction
  · cases e : spendInputs verify tx height tx.inputs 0 u with
    | none => simp [e] at h
    | some out =>
      simp only [e, bind, Option.bind] at h
      split at h
      · rename_i valid
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        constructor
        · have hc := spendInputs_conservation verify tx height tx.inputs 0 u out.1 out.2 e
          have ho := createOutputs_balance (identify tx) height false tx.outputs
          simp only [balance, List.map_append, List.sum_append] at *
          unfold outputValue at *
          omega
        · exact valid.2.2
      · contradiction

def applyTransactions (identify : Transaction → Digest) (verify : ScriptChecker)
    (height medianTime : ℕ) : List Transaction → UTXO → Option (UTXO × ℕ)
  | [], u => some (u, 0)
  | tx :: txs, u => do
      let (next, fee) ← applyTransaction identify verify height medianTime tx u
      let (final, fees) ← applyTransactions identify verify height medianTime txs next
      if fee + fees ≤ maxMoney then some (final, fee + fees) else none

theorem transactions_conservation (identify : Transaction → Digest) (verify : ScriptChecker)
    (height medianTime : ℕ) (txs : List Transaction) (u final : UTXO) (fees : ℕ)
    (hu : unique u)
    (h : applyTransactions identify verify height medianTime txs u = some (final, fees)) :
    balance final + fees + transactionBurns txs = balance u ∧ unique final := by
  induction txs generalizing u final fees with
  | nil => simp only [applyTransactions, Option.some.injEq, Prod.mk.injEq] at h
           rcases h with ⟨rfl,rfl⟩; exact ⟨by simp [transactionBurns], hu⟩
  | cons tx txs ih =>
    simp only [applyTransactions] at h
    cases e : applyTransaction identify verify height medianTime tx u with
    | none => simp [e] at h
    | some out =>
      simp only [e, bind, Option.bind] at h
      cases f : applyTransactions identify verify height medianTime txs out.1 with
      | none => simp [f] at h
      | some tail =>
        simp only [f, bind, Option.bind] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          have hc := transaction_conservation identify verify height medianTime tx u out.1 out.2 e
          have ht := ih out.1 tail.1 tail.2 hc.2 f
          exact ⟨by simp only [transactionBurns, List.map_cons, List.sum_cons] at *; omega, ht.2⟩
        · contradiction

end Dovetail.Consensus.Bitcoin
