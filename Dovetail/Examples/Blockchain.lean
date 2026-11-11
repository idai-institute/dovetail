import Dovetail.Primitives.Emulation
import Dovetail.FiniteGame

namespace Dovetail.Examples.Blockchain

/-- Four validators: proposer 0 may be Byzantine, and validators 1--3 are honest.
    A chain includes the height; signatures cannot be replayed into another height. -/
structure Chain where
  height : ℕ
  value : Bool
  signers : List (Fin 4)
  deriving DecidableEq, Repr

def relay (height : ℕ) (sender : Fin 3) (value : Bool) : Chain :=
  ⟨height, value, [0, sender.succ]⟩

/-- Ideal signature provenance: a second, distinct honest signer signs only a
    proposer-authenticated value it received in round 1. This is a primitive contract. -/
def Authentic (height : ℕ) (first : Fin 3 → Set Bool) (m : Chain) : Prop :=
  ∃ sender : Fin 3, m = relay height sender m.value ∧ m.value ∈ first sender

/-- Arbitrarily many injected messages are allowed. The synchronous delivery
    assumption requires each actual honest round-1 relay to reach every honest receiver. -/
def Reliable (height : ℕ) (first : Fin 3 → Set Bool) (received : Fin 3 → List Chain) : Prop :=
  ∀ sender value, value ∈ first sender → ∀ receiver,
    relay height sender value ∈ received receiver

def seen (height : ℕ) (first : Fin 3 → Set Bool) (received : Fin 3 → List Chain)
    (receiver : Fin 3) : Set Bool :=
  {v | v ∈ first receiver ∨ ∃ m ∈ received receiver, Authentic height first m ∧ m.value = v}

theorem accepted_has_honest_provenance (height : ℕ) (first : Fin 3 → Set Bool)
    (m : Chain) (h : Authentic height first m) :
    m.height = height ∧ ∃ sender, m.value ∈ first sender := by
  obtain ⟨sender, hm, hv⟩ := h
  exact ⟨by rw [hm]; rfl, sender, hv⟩

/-- Agreement is derived from message provenance and delivery, rather than put
    into the definition of the decision function. -/
theorem seen_equals_union (height : ℕ) (first : Fin 3 → Set Bool)
    (received : Fin 3 → List Chain) (delivery : Reliable height first received) (i : Fin 3) :
    seen height first received i = {v | ∃ sender, v ∈ first sender} := by
  ext v
  constructor
  · intro hv
    rcases hv with hv | ⟨m, _, ⟨sender, _, hm⟩, rfl⟩
    · exact ⟨i, hv⟩
    · exact ⟨sender, hm⟩
  · rintro ⟨sender, hv⟩
    exact Or.inr ⟨relay height sender v, delivery sender v hv i, ⟨sender, rfl, hv⟩, rfl⟩

noncomputable def decision (s : Set Bool) : Option Bool := by
  classical
  exact if false ∈ s ∧ true ∉ s then some false
    else if true ∈ s ∧ false ∉ s then some true else none

theorem byzantine_agreement (height : ℕ) (first : Fin 3 → Set Bool)
    (received : Fin 3 → List Chain) (delivery : Reliable height first received) (i j : Fin 3) :
    decision (seen height first received i) = decision (seen height first received j) := by
  rw [seen_equals_union height first received delivery i,
    seen_equals_union height first received delivery j]

theorem honest_validity (height : ℕ) (value : Bool) (received : Fin 3 → List Chain)
    (delivery : Reliable height (fun _ => {value}) received) (i : Fin 3) :
    decision (seen height (fun _ => {value}) received i) = some value := by
  rw [seen_equals_union height (fun _ => {value}) received delivery i]
  cases value <;> simp [decision]

/-- Once the honest proposer's authenticated value has reached every honest
    observer in round 1, faulty relays may be omitted entirely. -/
theorem honest_validity_without_relays (height : ℕ) (value : Bool)
    (received : Fin 3 → List Chain) (i : Fin 3) :
    decision (seen height (fun _ => {value}) received i) = some value := by
  have hs : seen height (fun _ => {value}) received i = {value} := by
    ext v
    constructor
    · intro hv
      rcases hv with hv | ⟨m, _, ⟨sender, _, hm⟩, rfl⟩
      · exact hv
      · exact hm
    · intro hv
      exact Or.inl hv
  rw [hs]
  cases value <;> simp [decision]

theorem wrong_height_rejected (height : ℕ) (first : Fin 3 → Set Bool) (m : Chain)
    (h : m.height ≠ height) : ¬ Authentic height first m := by
  intro ha
  exact h (accepted_has_honest_provenance height first m ha).1

theorem late_single_signature_rejected (height : ℕ) (first : Fin 3 → Set Bool) (v : Bool) :
    ¬ Authentic height first ⟨height, v, [0]⟩ := by
  rintro ⟨sender, hm, _⟩
  have hl := congrArg (fun m : Chain => m.signers.length) hm
  simp [relay] at hl

theorem four_validator_quorums (left right faults : Finset (Fin 4))
    (hl : left.card = 3) (hr : right.card = 3) (hf : faults.card ≤ 1) :
    ∃ v, v ∈ left ∧ v ∈ right ∧ v ∉ faults := by
  apply Primitives.honest_quorum_intersection Finset.univ left right faults
    (Finset.subset_univ _) (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

theorem two_fault_counterexample :
    ¬ ∃ v : Fin 4, v ∈ ({0, 1, 2} : Finset (Fin 4)) ∧
      v ∈ ({0, 1, 3} : Finset (Fin 4)) ∧ v ∉ ({0, 1} : Finset (Fin 4)) := by decide

/-- A valid block is applied by a deterministic state machine. This one-output
    ledger has three accounts and rejects attempts to spend an exhausted output. -/
structure Ledger where
  unspent : Bool
  paidLeft : ℕ
  paidRight : ℕ
  deriving DecidableEq, Repr

def applyBlock (s : Ledger) (block : Option Bool) : Ledger :=
  if s.unspent then match block with
    | none => s
    | some false => ⟨false, s.paidLeft + 1, s.paidRight⟩
    | some true => ⟨false, s.paidLeft, s.paidRight + 1⟩
  else s

def total (s : Ledger) : ℕ := (if s.unspent then 1 else 0) + s.paidLeft + s.paidRight

theorem ledger_conservation (s : Ledger) (block : Option Bool) : total (applyBlock s block) = total s := by
  cases s with
  | mk unspent l r => cases unspent <;> cases block with
    | none => simp [applyBlock, total]
    | some b => cases b <;> simp [applyBlock, total] <;> omega

theorem spent_output_replay (s : Ledger) (block : Option Bool) (h : s.unspent = false) :
    applyBlock s block = s := by simp [applyBlock, h]

theorem chain_conservation (blocks : List (Option Bool)) (s : Ledger) :
    total (blocks.foldl applyBlock s) = total s := by
  induction blocks generalizing s with
  | nil => rfl
  | cons b bs ih => simpa only [List.foldl_cons, ih] using ledger_conservation s b

/-- Feasible proposal choices can both satisfy BFT while creating different
    external payoffs. The proposer really controls the selected block in this game. -/
abbrev orderingGame : RationalGame (Fin 4) where
  Strategy := fun _ => Bool
  payoff profile i := if profile 0 then if i = 0 then 4 else if i = 1 then 3 else 1 else 1

def prescribed : Fin 4 → Bool := fun _ => false
def reordered : Fin 4 → Bool := ![true, false, false, false]
theorem ordering_coalition_profit :
    orderingGame.payoff prescribed 0 < orderingGame.payoff reordered 0 ∧
    orderingGame.payoff prescribed 1 < orderingGame.payoff reordered 1 := by decide +kernel

end Dovetail.Examples.Blockchain
