import Dovetail.GameTheory

/-! # Audit (property 10): the property is fine; the risk is the strategy space

**Review status: not checked by Angelo.**

```
Dominant i s := ∀ σ τ, payoff (change σ i τ) i ≤ payoff (change σ i s) i
```
is standard weak dominance. It quantifies only over the strategies the game's
`Strategy` type contains, so it says nothing about deviations left out of it.

Example: a first-price sealed-bid auction, a textbook example of a mechanism that
is **not** truthful. Bidder 0 values the item at 10, bidder 1 at 6.

* `restricted`: strategies are only "bid your value" or "abstain".
  `restricted_truthful_dominant`: truthful bidding is a dominant profile.
* `full`: strategies are any bid. `shading_beats_truth`: against a bid of 3,
  bidding 4 earns 6 while bidding the true value 10 earns 0, so
  `full_truthful_not_dominant`.
* `restricted_abstain_dominant`: in the restricted game abstaining is dominant
  too. Weak dominance does not single out truth-telling. -/

namespace DovetailAudit.Dominant
open Dovetail

def value (i : Fin 2) : ℕ := if i = 0 then 10 else 6
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- `i` wins if it bids and beats the other bid; ties go to bidder 0. -/
def wins (bids : Fin 2 → Option ℕ) (i : Fin 2) : Bool :=
  match bids i, bids (other i) with
  | none, _ => false
  | some _, none => true
  | some b, some c => decide (c < b) || (decide (b = c) && decide (i = 0))

/-- First price: the winner pays its own bid. -/
def firstPrice (bids : Fin 2 → Option ℕ) (i : Fin 2) : ℝ :=
  match bids i with
  | some b => if wins bids i then (value i : ℝ) - b else 0
  | none => 0

/-- Any bid, or no bid. -/
def full : StrategicGame (Fin 2) := ⟨fun _ => Option ℕ, firstPrice⟩

/-- `true` bids the bidder's value; `false` abstains. -/
def truthOrAbstain (s : Fin 2 → Bool) : Fin 2 → Option ℕ :=
  fun i => if s i then some (value i) else none

/-- Only "bid your value" (`true`) or "abstain" (`false`). -/
def restricted : StrategicGame (Fin 2) := ⟨fun _ => Bool, fun s => firstPrice (truthOrAbstain s)⟩

/-! ## Restricted strategies: truthful bidding is dominant -/

theorem truthOrAbstain_zero (s : Fin 2 → Bool) (i : Fin 2) :
    firstPrice (truthOrAbstain s) i = 0 := by
  unfold firstPrice truthOrAbstain
  cases h : s i <;> simp [h]

theorem restricted_zero (s : restricted.Profile) (i : Fin 2) : restricted.payoff s i = 0 :=
  truthOrAbstain_zero s i

theorem restricted_truthful_dominant : restricted.DominantProfile (fun _ => true) :=
  fun i σ τ => by rw [restricted_zero, restricted_zero]

theorem restricted_abstain_dominant : restricted.DominantProfile (fun _ => false) :=
  fun i σ τ => by rw [restricted_zero, restricted_zero]

/-! ## All bids: shading beats truth -/

def truthful : full.Profile := fun i => some (value i)
def opponent : full.Profile := fun _ => some 3

theorem shading_beats_truth :
    full.payoff (full.change opponent 0 (some 4)) 0 = 6 ∧
      full.payoff (full.change opponent 0 (truthful 0)) 0 = 0 := by
  constructor
  all_goals
    simp [full, firstPrice, wins, other, value, truthful, opponent, StrategicGame.change,
      Function.update] <;> norm_num

theorem full_truthful_not_dominant : ¬ full.Dominant 0 (truthful 0) := by
  intro h
  have := h opponent (some 4)
  rw [shading_beats_truth.1, shading_beats_truth.2] at this
  norm_num at this

end DovetailAudit.Dominant

#print axioms DovetailAudit.Dominant.restricted_truthful_dominant
#print axioms DovetailAudit.Dominant.restricted_abstain_dominant
#print axioms DovetailAudit.Dominant.shading_beats_truth
#print axioms DovetailAudit.Dominant.full_truthful_not_dominant
