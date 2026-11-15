import Dovetail.Protocol.RustSource
import Dovetail.Examples.Vickrey

/-! Connecting a compiled auction to the existing bounded Vickrey game.
The service contract supplies one authenticated, binding bid per channel and
acknowledges output. It is an enabled-service model, not a socket or ledger proof.
Every permitted bid (including every tie and unilateral bid deviation) is covered.
Cancellation, withholding, transport failure and payments require other contracts. -/
namespace Dovetail.Examples.RustAuction
open Protocol.RustMachine
open Vickrey

def reply (bids : Bids) (s : State) : Input :=
  match s.status with
  | .waiting ⟨.recv, [channel]⟩ _ _ =>
    if h : channel < 4 then .reply (bids ⟨channel, h⟩).val else .failure 6
  | .waiting ⟨.send, [_, _]⟩ _ _ | .waiting ⟨.emit, [_]⟩ _ _ => .reply 0
  | .waiting _ _ _ => .failure 8
  | _ => .tick

def drive (code : List Instruction) (bids : Bids) : Nat → State → State
  | 0, s => s
  | fuel + 1, s => drive code bids fuel (step code s (reply bids s))

def settlement (bids : Bids) : Nat := (winner bids).val * 4 + price bids

def Correct (code : List Instruction) (initial : State) (fuel : Nat) : Prop :=
  ∀ bids : Bids, (drive code bids fuel initial).status = .returned (settlement bids)

instance (code initial fuel) : Decidable (Correct code initial fuel) :=
  inferInstanceAs (Decidable (∀ bids : Bids, _))

def outcomeUtility (value : Bid) (outcome : Status) (i : Fin 4) : ℚ :=
  match outcome with
  | .returned encoded => if encoded / 4 = i.val then (value.val : ℚ) - ((encoded % 4 : Nat) : ℚ) else 0
  | _ => 0

theorem price_bound : ∀ bids : Bids, price bids < 4 := by decide +kernel

theorem allocated_iff_winner : ∀ (bids : Bids) (i : Fin 4),
    allocated bids i = true ↔ winner bids = i := by
  decide +kernel

theorem settlement_utility (value : Bid) (bids : Bids) (i : Fin 4) :
    outcomeUtility value (.returned (settlement bids)) i = utility value bids i := by
  have bound := price_bound bids
  dsimp only [outcomeUtility, settlement, utility]
  have div : ((winner bids).val * 4 + price bids) / 4 = (winner bids).val := by omega
  have mod : ((winner bids).val * 4 + price bids) % 4 = price bids := by omega
  rw [div, mod]
  by_cases h : winner bids = i
  · subst h
    simp [(allocated_iff_winner bids (winner bids)).2 rfl, price]
  · have hv : (winner bids).val ≠ i.val := fun e => h (Fin.ext e)
    have ha : allocated bids i ≠ true := fun e => h ((allocated_iff_winner bids i).1 e)
    simp [hv, ha]

abbrev game (code : List Instruction) (initial : State) (fuel : Nat) (values : Bids) :
    RationalGame (Fin 4) where
  Strategy := fun _ => Bid
  payoff bids i := outcomeUtility (values i) (drive code bids fuel initial).status i

theorem payoff_correspondence {code initial fuel} (correct : Correct code initial fuel)
    (values bids : Bids) (i : Fin 4) :
    (game code initial fuel values).payoff bids i = (Vickrey.game values).payoff bids i := by
  simp only [game, Vickrey.game, correct bids, settlement_utility]

theorem truthful_nash {code initial fuel} (correct : Correct code initial fuel) (values : Bids) :
    (game code initial fuel values).Nash values := by
  intro i deviation
  change outcomeUtility (values i)
      (drive code (Function.update values i deviation) fuel initial).status i ≤
    outcomeUtility (values i) (drive code values fuel initial).status i
  rw [correct _, correct _, settlement_utility, settlement_utility]
  exact Vickrey.truthful_nash values i deviation

theorem individual_rational {code initial fuel} (correct : Correct code initial fuel) (values : Bids) (i : Fin 4) :
    0 ≤ (game code initial fuel values).payoff values i := by
  rw [payoff_correspondence correct]
  exact Vickrey.individual_rational values i

end Dovetail.Examples.RustAuction
