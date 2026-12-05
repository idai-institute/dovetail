import Dovetail.Prelude
import Dovetail.Sampling
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Relation

/-! The classic instance of the dining cryptographers (Chaum): three coins in a
ring, at most one payer, each cryptographer announces whether its two coins
differ, inverted if it paid. A cryptographer's local state is its two coins,
whether it paid, and the parity of the announcements.

The two standard epistemic properties are proved here for all three
cryptographers by exhaustive evaluation of this fixed instance:

* if the parity is odd and a cryptographer did not pay, it knows that one of the
  other two paid but not which (`formula_one`);
* if the parity is even, it is common knowledge that nobody paid (`formula_two`).

Knowledge is possibilistic: a fact is known when it holds in every world the
cryptographer cannot tell from the actual one. The results for every number of
parties and every group are in `Privacy.DiningCryptographers` and
`Privacy.DiningCryptographersArc`; they are probabilistic, which the epistemic
properties are not. `transcript_anonymity` gives the probabilistic statement for
this instance against an observer who also hears each announcement. -/
namespace Dovetail.Examples.DiningCryptographers
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

/-- Who paid: nobody, or exactly one of the three cryptographers. -/
inductive Payer where
  | nobody
  | first
  | second
  | third
  deriving DecidableEq

instance : Fintype Payer where
  elems := {Payer.nobody, Payer.first, Payer.second, Payer.third}
  complete := fun p => by cases p <;> simp

/-- Coin `i` is shared by cryptographers `i` and `i + 1`. -/
abbrev Coins := Fin 3 → Bool

def payerOf : Fin 3 → Payer := ![Payer.first, Payer.second, Payer.third]

def paid (p : Payer) (i : Fin 3) : Bool := decide (p = payerOf i)

/-- `true` means "my coins differ": the two coins differ, inverted by a payer. -/
def declares (p : Payer) (coins : Coins) (i : Fin 3) : Bool :=
  Bool.xor (Bool.xor (coins i) (coins (i + 2))) (paid p i)

/-- The public parity: whether an odd number of cryptographers said "differ". -/
def odd (p : Payer) (coins : Coins) : Bool :=
  Bool.xor (Bool.xor (declares p coins 0) (declares p coins 1)) (declares p coins 2)

/-- Local state of cryptographer `i`: its two coins, whether it
paid, and the public parity. -/
def localState (i : Fin 3) (p : Payer) (coins : Coins) : Bool × Bool × Bool × Bool :=
  (coins i, coins (i + 2), paid p i, odd p coins)

/-- A stronger observer that also hears each individual announcement. -/
def transcriptState (i : Fin 3) (p : Payer) (coins : Coins) :
    Bool × Bool × Bool × (Fin 3 → Bool) :=
  (coins i, coins (i + 2), paid p i, declares p coins)

/-- Possibilistic knowledge: the fact holds in every world that
cryptographer `i` cannot tell from the actual one. -/
abbrev Knows (i : Fin 3) (fact : Payer → Coins → Prop) (p : Payer) (coins : Coins) : Prop :=
  ∀ (p' : Payer) (coins' : Coins), localState i p' coins' = localState i p coins → fact p' coins'

/-- Knowledge for the observer that hears every announcement. -/
abbrev KnowsHearing (i : Fin 3) (fact : Payer → Coins → Prop) (p : Payer) (coins : Coins) :
    Prop :=
  ∀ (p' : Payer) (coins' : Coins),
    transcriptState i p' coins' = transcriptState i p coins → fact p' coins'

/-- The parity is the exclusive-or of the three payer bits: the coins cancel. -/
theorem odd_iff_paid : ∀ (p : Payer) (coins : Coins),
    odd p coins = decide (p ≠ Payer.nobody) := by
  decide +kernel

/-- With three cryptographers, when the parity is odd and cryptographer `i` did not pay, `i`
knows that one of the other two paid: in every state it cannot tell from the actual one, somebody
paid and it was not `i`. -/
theorem formula_one_knows : ∀ (i : Fin 3) (p : Payer) (coins : Coins),
    odd p coins = true → p ≠ payerOf i →
      ∀ (p' : Payer) (coins' : Coins), localState i p' coins' = localState i p coins →
        p' ≠ Payer.nobody ∧ p' ≠ payerOf i := by
  decide +kernel

/-- With three cryptographers, when the parity is odd and cryptographer `i` did not pay, `i` does
not know which of the other two paid: for neither of them does every state it cannot tell from
the actual one have that one as the payer. -/
theorem formula_one_cannot_tell : ∀ (i : Fin 3) (p : Payer) (coins : Coins),
    odd p coins = true → p ≠ payerOf i → ∀ j : Fin 3, j ≠ i →
      ¬ ∀ (p' : Payer) (coins' : Coins),
        localState i p' coins' = localState i p coins → p' = payerOf j := by
  decide +kernel

/-- First epistemic property, for every cryptographer `i`: if the parity is odd
and `i` did not pay, then `i` knows that one of the other two paid, and for
neither of them does `i` know that it was that one. -/
theorem formula_one : ∀ (i : Fin 3) (p : Payer) (coins : Coins),
    odd p coins = true → p ≠ payerOf i →
      Knows i (fun p' _ => p' ≠ Payer.nobody ∧ p' ≠ payerOf i) p coins ∧
      ∀ j : Fin 3, j ≠ i → ¬ Knows i (fun p' _ => p' = payerOf j) p coins :=
  fun i p coins parity other =>
    ⟨formula_one_knows i p coins parity other, formula_one_cannot_tell i p coins parity other⟩

/-- For an observer that also hears each announcement: when the parity is odd and cryptographer
`i` did not pay, `i` knows that one of the other two paid. -/
theorem formula_one_hearing_knows : ∀ (i : Fin 3) (p : Payer) (coins : Coins),
    odd p coins = true → p ≠ payerOf i →
      ∀ (p' : Payer) (coins' : Coins),
        transcriptState i p' coins' = transcriptState i p coins →
          p' ≠ Payer.nobody ∧ p' ≠ payerOf i := by
  decide +kernel

/-- For an observer that also hears each announcement: when the parity is odd and cryptographer
`i` did not pay, `i` still does not know which of the other two paid. -/
theorem formula_one_hearing_cannot_tell : ∀ (i : Fin 3) (p : Payer) (coins : Coins),
    odd p coins = true → p ≠ payerOf i → ∀ j : Fin 3, j ≠ i →
      ¬ ∀ (p' : Payer) (coins' : Coins),
        transcriptState i p' coins' = transcriptState i p coins → p' = payerOf j := by
  decide +kernel

/-- The first formula still holds for an observer who hears every announcement. -/
theorem formula_one_hearing : ∀ (i : Fin 3) (p : Payer) (coins : Coins),
    odd p coins = true → p ≠ payerOf i →
      KnowsHearing i (fun p' _ => p' ≠ Payer.nobody ∧ p' ≠ payerOf i) p coins ∧
      ∀ j : Fin 3, j ≠ i → ¬ KnowsHearing i (fun p' _ => p' = payerOf j) p coins :=
  fun i p coins parity other =>
    ⟨formula_one_hearing_knows i p coins parity other,
      formula_one_hearing_cannot_tell i p coins parity other⟩

/-- Worlds linked by a chain of cryptographers, each unable to tell two
consecutive worlds apart. -/
abbrev CommonlyPossible : Payer × Coins → Payer × Coins → Prop :=
  Relation.ReflTransGen fun w w' => ∃ i : Fin 3, localState i w.1 w.2 = localState i w'.1 w'.2

/-- Common knowledge among the three cryptographers. -/
def CommonKnowledge (fact : Payer → Coins → Prop) (p : Payer) (coins : Coins) : Prop :=
  ∀ w' : Payer × Coins, CommonlyPossible (p, coins) w' → fact w'.1 w'.2

/-- The public parity is the same in any two states joined by a chain of states that some
cryptographer cannot tell apart, so it is common knowledge. -/
theorem parity_is_common (w w' : Payer × Coins)
    (reach : Relation.ReflTransGen
      (fun a b : Payer × Coins => ∃ i : Fin 3, localState i a.1 a.2 = localState i b.1 b.2)
      w w') :
    odd w'.1 w'.2 = odd w.1 w.2 := by
  induction reach with
  | refl => rfl
  | @tail b c _ step ih =>
      obtain ⟨i, same⟩ := step
      have parity : odd b.1 b.2 = odd c.1 c.2 :=
        congrArg (fun s : Bool × Bool × Bool × Bool => s.2.2.2) same
      exact parity.symm.trans ih

/-- With three cryptographers, when the parity is even nobody paid. -/
theorem even_means_nobody : ∀ (p : Payer) (coins : Coins),
    odd p coins = false → p = Payer.nobody := by
  decide +kernel

/-- Second epistemic property: if the parity is even, it is common knowledge
among the three cryptographers that nobody paid. -/
theorem formula_two (p : Payer) (coins : Coins) (even : odd p coins = false) :
    CommonKnowledge (fun p' _ => p' = Payer.nobody) p coins := by
  intro w' reach
  have parity : odd w'.1 w'.2 = odd p coins := parity_is_common (p, coins) w' reach
  exact even_means_nobody w'.1 w'.2 (parity.trans even)

/-- For fair coins and an observer `i` who hears every announcement, each
observation occurs equally often whichever of the other two cryptographers paid. -/
theorem transcript_counts : ∀ (i : Fin 3) (p q : Payer),
    p ≠ Payer.nobody → q ≠ Payer.nobody → p ≠ payerOf i → q ≠ payerOf i →
    ∀ y, Sampling.count (transcriptState i p) y = Sampling.count (transcriptState i q) y := by
  decide +kernel

/-- The probabilistic statement for this instance: the observer's whole
observation has the same law whichever of the other two cryptographers paid. -/
theorem transcript_anonymity (i : Fin 3) (p q : Payer)
    (hp : p ≠ Payer.nobody) (hq : q ≠ Payer.nobody)
    (notp : p ≠ payerOf i) (notq : q ≠ payerOf i) :
    Sampling.law (transcriptState i p) = Sampling.law (transcriptState i q) :=
  Sampling.laws_equal _ _ (transcript_counts i p q hp hq notp notq)

end Dovetail.Examples.DiningCryptographers
