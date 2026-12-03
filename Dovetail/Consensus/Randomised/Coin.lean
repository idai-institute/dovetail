import Dovetail.Consensus.Randomised.Progress
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

/-! What the coin must provide, and what one process can steer.

The base uses an ideal coin: one fair bit for all, tossed after the round's
proposals. Four statements separate what the protocol needs of it.

* Fairness is not needed, only that neither value is rare. For any law of a
  common coin tossed after the proposals, the round ends with every receiver
  holding the same bit with probability at least that of the coin's rarer
  value.
* A common coin is not needed for termination, only for speed. If every
  process tosses its own fair coin, as in Ben-Or's protocol, the round ends in
  agreement with probability at least one in the number of outcomes of the `n`
  tosses, which is `2ⁿ`. The safety results hold for any coin of any receiver.
* The coin must not be known in advance. With four processes of which one does
  not follow, and a coin whose every toss is known a round ahead, that process
  keeps the three followers split for ever with nothing decided, whatever the
  tosses are. Round by round it has reports and proposals that do it.
* What one process can steer. With the three followers holding two of one bit
  and one of the other, the fourth process can have the majority's bit decided
  at once, or can leave every receiver to the coin. It chooses between a
  certain outcome and a toss.

The third and fourth statements are about rounds, as tables of messages, for
four processes. They are not executions of the arena, whose coin nobody
foresees. That the fourth process cannot have the minority's bit decided in
that round, coins built from the beacon or from shared secrets, asynchronous
delivery, and a game in which processes prefer outcomes are not covered. -/
noncomputable section
namespace Dovetail.Consensus.Randomised

section Coins
variable {n : ℕ}

/-- For any law of a common coin, some value of the coin gives agreement, so
the round ends in agreement with at least that value's probability. -/
theorem any_coin_agrees (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (held : Fin n → Bool) (reports proposals : Table n) (follow : Reports H held reports)
    (act : Proposes f H reports proposals) (coinLaw : PMF Bool) :
    ∃ coin : Bool, coinLaw coin ≤
      (coinLaw.map (fun toss => fun k => adopt f proposals k toss)).toOuterMeasure
        {after : Fin n → Bool | ∃ v : Bool, ∀ k, after k = v} := by
  obtain ⟨coin, v, agree⟩ := coin_can_agree f H few held reports proposals follow act
  refine ⟨coin, ?_⟩
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (le_of_eq (PMF.toOuterMeasure_apply_singleton coinLaw coin).symm)
    (PMF.toOuterMeasure_mono _ ?_)
  intro toss member
  have same : toss = coin := member.1
  show ∃ w : Bool, ∀ k, adopt f proposals k toss = w
  rw [same]
  exact ⟨v, agree⟩

/-- A common coin need not be fair: if each of its values has probability at
least `δ`, the round ends in agreement with probability at least `δ`. -/
theorem biased_coin_agrees (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (held : Fin n → Bool) (reports proposals : Table n) (follow : Reports H held reports)
    (act : Proposes f H reports proposals) (coinLaw : PMF Bool) (δ : ENNReal)
    (each : ∀ b : Bool, δ ≤ coinLaw b) :
    δ ≤ (coinLaw.map (fun toss => fun k => adopt f proposals k toss)).toOuterMeasure
      {after : Fin n → Bool | ∃ v : Bool, ∀ k, after k = v} := by
  obtain ⟨coin, bound⟩ :=
    any_coin_agrees f H few held reports proposals follow act coinLaw
  exact (each coin).trans bound

/-- The `n` tosses of the processes' own coins have `2ⁿ` outcomes. -/
theorem own_coin_outcomes (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- If every process tosses its own fair coin, the round ends in agreement with
probability at least one in the number of outcomes of the tosses. -/
theorem own_coins_agree (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (held : Fin n → Bool) (reports proposals : Table n) (follow : Reports H held reports)
    (act : Proposes f H reports proposals) :
    ((Fintype.card (Fin n → Bool) : ENNReal))⁻¹ ≤
      ((PMF.uniformOfFintype (Fin n → Bool)).map
        (fun coins => fun k => adopt f proposals k (coins k))).toOuterMeasure
          {after : Fin n → Bool | ∃ v : Bool, ∀ k, after k = v} := by
  obtain ⟨coin, v, agree⟩ := coin_can_agree f H few held reports proposals follow act
  have point : (PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
      {fun _ : Fin n => coin} = ((Fintype.card (Fin n → Bool) : ENNReal))⁻¹ :=
    (PMF.toOuterMeasure_apply_singleton _ _).trans (PMF.uniformOfFintype_apply _)
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (le_of_eq point.symm) (PMF.toOuterMeasure_mono _ ?_)
  intro coins member
  have same : coins = fun _ : Fin n => coin := member.1
  show ∃ w : Bool, ∀ k, adopt f proposals k (coins k) = w
  rw [same]
  exact ⟨v, agree⟩

end Coins

/-- Three followers among four processes. -/
def trio : Finset (Fin 4) := {0, 1, 2}

/-- The followers hold two of `v` and one of the other bit. -/
def splitHeld (v : Bool) : Fin 4 → Bool := ![v, v, !v, v]

/-- In the split example the first and the third follower hold different bits, whichever bit the
two others hold. -/
theorem splitHeld_differs : ∀ v : Bool, splitHeld v 0 ≠ splitHeld v 2 := by
  decide +kernel

/-- Reports that let exactly one follower propose: the fourth process reports
`v` to the first follower and the other bit to the rest. -/
def foreseenReports (v : Bool) : Table 4 :=
  ![fun _ => some v, fun _ => some v, fun _ => some (!v),
    ![some v, some (!v), some (!v), none]]

/-- Proposals that leave the followers split with two of `w`: the fourth
process adds its proposal for those it wants to adopt `v`. -/
def foreseenProposals (v w : Bool) : Table 4 :=
  ![fun _ => some v, fun _ => none, fun _ => none,
    if w = v then ![some v, some v, none, none] else ![none, none, some v, none]]

/-- One round against a coin known in advance. The followers hold two of the
bit other than the coin; they end with two of whichever bit the fourth process
wants, and nothing is decided. -/
theorem foreseen_round : ∀ c w : Bool,
    (∀ i ∈ trio, ∀ j, foreseenReports (!c) i j = some (splitHeld (!c) i)) ∧
      (∀ i ∈ trio, ∀ j,
        foreseenProposals (!c) w i j = majority 1 (foreseenReports (!c)) i) ∧
      (∀ k ∈ trio, adopt 1 (foreseenProposals (!c) w) k c = splitHeld w k) ∧
      (∀ j, majority 1 (foreseenProposals (!c) w) j = none) := by
  decide +kernel

/-- The coin must not be known in advance. Whatever the tosses, if each is
known a round ahead the fourth process has, in every round, reports and
proposals that leave the followers split and nothing decided. -/
theorem foreseen_coin_never_agrees (coins : ℕ → Bool) (r : ℕ) :
    ∃ reports proposals : Table 4,
      Reports trio (splitHeld (!coins r)) reports ∧ Proposes 1 trio reports proposals ∧
        (∀ k ∈ trio, adopt 1 proposals k (coins r) = splitHeld (!coins (r + 1)) k) ∧
        (∀ j, majority 1 proposals j = none) := by
  obtain ⟨sent, proposed, adopted, undecided⟩ := foreseen_round (coins r) (!coins (r + 1))
  exact ⟨foreseenReports (!coins r), foreseenProposals (!coins r) (!coins (r + 1)), sent,
    proposed, adopted, undecided⟩

/-- The fourth process sides with the majority of the followers. -/
def sidingReports (v : Bool) : Table 4 :=
  ![fun _ => some v, fun _ => some v, fun _ => some (!v), fun _ => some v]

/-- Every follower proposes. -/
def sidingProposals (v : Bool) : Table 4 :=
  ![fun _ => some v, fun _ => some v, fun _ => some v, fun _ => none]

/-- The fourth process sides with the minority, so that no follower proposes. -/
def stallingReports (v : Bool) : Table 4 :=
  ![fun _ => some v, fun _ => some v, fun _ => some (!v), fun _ => some (!v)]

/-- Nobody proposes. -/
def silentProposals : Table 4 := fun _ _ => none

/-- The fourth process can have the majority's bit decided at once. -/
theorem siding_decides : ∀ v : Bool,
    (∀ i ∈ trio, ∀ j, sidingReports v i j = some (splitHeld v i)) ∧
      (∀ i ∈ trio, ∀ j, sidingProposals v i j = majority 1 (sidingReports v) i) ∧
      (∀ j, majority 1 (sidingProposals v) j = some v) := by
  decide +kernel

/-- The fourth process can leave every receiver to the coin, with nothing decided. -/
theorem stalling_leaves_the_coin : ∀ v coin : Bool,
    (∀ i ∈ trio, ∀ j, stallingReports v i j = some (splitHeld v i)) ∧
      (∀ i ∈ trio, ∀ j, silentProposals i j = majority 1 (stallingReports v) i) ∧
      (∀ k, adopt 1 silentProposals k coin = coin) ∧
      (∀ j, majority 1 silentProposals j = none) := by
  decide +kernel

end Dovetail.Consensus.Randomised
