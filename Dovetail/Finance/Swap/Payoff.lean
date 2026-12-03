import Dovetail.Utility
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A hashed timelock swap: outcomes, payoffs and the price range.

The initiator holds token a and wants token b; the participant holds one unit
of token b. They have agreed that the initiator gives `rate` units of token a
for it. The initiator has locked its tokens, with any collateral, under the
hash of a secret. The participant may lock its token under the same hash; the
initiator may then show the secret, which takes the participant's token if it
is locked; the participant may then use the secret to take the initiator's
tokens. Whatever is still locked returns to its owner. Collateral goes to the
participant if it locked and the secret was never shown.

Amounts are valued in token a, and `P` is the final price of token b. Each
party values the token it wants a fixed fraction above the market.

* Safety: a party that conforms never ends with neither token, whatever the
  other does. The initiator conforms if it shows the secret only when the
  participant has locked; the participant conforms if it takes the tokens
  whenever the secret has been shown.
* The initiator prefers completing to walking away exactly when its premium
  price is at least the rate less the collateral. The participant prefers
  having completed to having kept its token exactly when the price is at most
  its premium rate. Together these are the range of final prices in which
  completing is right for both.
* With the price moving twice, up or down by fixed factors: if the lowest price
  is below the range and a fall is possible, walking away after two falls is
  strictly better for the initiator in expectation; if the expected price after
  a rise is above the participant's premium rate and a rise is possible, not
  locking after a rise is strictly better for the participant.
* The collateral covers every price path exactly when it is at least the rate
  less the initiator's premium on the lowest price.

There is no discounting and no fee. Whether to start is a comparison of the
expected payoffs given here with keeping one's tokens. -/
noncomputable section
namespace Dovetail.Finance.Swap
open scoped BigOperators

/-- The agreed rate, the initiator's collateral, and the fraction above the
market at which each party values the token it wants. -/
structure Terms where
  rate : ℝ
  collateral : ℝ
  initiatorPremium : ℝ
  participantPremium : ℝ
  rate_nonneg : 0 ≤ rate
  collateral_nonneg : 0 ≤ collateral
  initiatorPremium_nonneg : 0 ≤ initiatorPremium
  participantPremium_nonneg : 0 ≤ participantPremium

/-- What happened: whether the participant locked, whether the initiator showed
the secret, and whether the participant used it. -/
structure Outcome where
  locked : Bool
  revealed : Bool
  claimed : Bool

/-- The initiator's tokens return to it unless the participant took them. -/
def initiatorKeeps (o : Outcome) : Bool := !(o.revealed && o.claimed)

/-- The initiator takes the participant's token if it was locked and the secret shown. -/
def initiatorGets (o : Outcome) : Bool := o.locked && o.revealed

/-- The participant's token returns to it unless the initiator took it. -/
def participantKeeps (o : Outcome) : Bool := !(o.locked && o.revealed)

/-- The participant takes the initiator's tokens if the secret was shown and it used it. -/
def participantGets (o : Outcome) : Bool := o.revealed && o.claimed

/-- The collateral goes to the participant if it locked and the secret was never shown. -/
def forfeited (o : Outcome) : Bool := o.locked && !o.revealed

def initiatorPayoff (t : Terms) (P : ℝ) (o : Outcome) : ℝ :=
  (bif initiatorKeeps o then t.rate else 0) +
    (bif initiatorGets o then (1 + t.initiatorPremium) * P else 0) -
    (bif forfeited o then t.collateral else 0)

def participantPayoff (t : Terms) (P : ℝ) (o : Outcome) : ℝ :=
  (bif participantKeeps o then P else 0) +
    (bif participantGets o then (1 + t.participantPremium) * t.rate else 0) +
    (bif forfeited o then t.collateral else 0)

/-- The swap completed. -/
def completed : Outcome := ⟨true, true, true⟩

/-- The participant locked and the initiator walked away. -/
def abandoned : Outcome := ⟨true, false, false⟩

/-- The participant did not lock. -/
def declined : Outcome := ⟨false, false, false⟩

/-- A conforming initiator never ends with neither token. -/
theorem initiator_safe (o : Outcome) (conforming : o.revealed = true → o.locked = true) :
    initiatorKeeps o = true ∨ initiatorGets o = true := by
  rcases o with ⟨locked, revealed, claimed⟩
  revert locked revealed claimed
  decide

/-- A conforming participant never ends with neither token. -/
theorem participant_safe (o : Outcome) (conforming : o.revealed = true → o.claimed = true) :
    participantKeeps o = true ∨ participantGets o = true := by
  rcases o with ⟨locked, revealed, claimed⟩
  revert locked revealed claimed
  decide

/-- The initiator takes the participant's token only by showing the secret, and
the participant takes the initiator's tokens only if the secret was shown. -/
theorem secret_needed (o : Outcome) :
    (initiatorGets o = true → o.revealed = true) ∧
      (participantGets o = true → o.revealed = true) := by
  rcases o with ⟨locked, revealed, claimed⟩
  revert locked revealed claimed
  decide

/-- At every final price, an initiator whose swap completed ends with the participant's token,
worth the price raised by the initiator's premium. -/
theorem initiator_completed (t : Terms) (P : ℝ) :
    initiatorPayoff t P completed = (1 + t.initiatorPremium) * P := by
  show (0 : ℝ) + (1 + t.initiatorPremium) * P - 0 = (1 + t.initiatorPremium) * P
  ring

/-- At every final price, an initiator that walked away after the participant locked ends with
its own tokens, worth the rate, less the collateral. -/
theorem initiator_abandoned (t : Terms) (P : ℝ) :
    initiatorPayoff t P abandoned = t.rate - t.collateral := by
  show t.rate + (0 : ℝ) - t.collateral = t.rate - t.collateral
  ring

/-- At every final price, when the participant did not lock, the initiator ends with its own
tokens, worth the rate. -/
theorem initiator_declined (t : Terms) (P : ℝ) : initiatorPayoff t P declined = t.rate := by
  show t.rate + (0 : ℝ) - 0 = t.rate
  ring

/-- At every final price, a participant whose swap completed ends with the initiator's tokens,
worth the rate raised by the participant's premium. -/
theorem participant_completed (t : Terms) (P : ℝ) :
    participantPayoff t P completed = (1 + t.participantPremium) * t.rate := by
  show (0 : ℝ) + (1 + t.participantPremium) * t.rate + 0 = (1 + t.participantPremium) * t.rate
  ring

/-- At every final price, a participant that locked and was abandoned ends with its token, worth
the price, and the collateral. -/
theorem participant_abandoned (t : Terms) (P : ℝ) :
    participantPayoff t P abandoned = P + t.collateral := by
  show P + (0 : ℝ) + t.collateral = P + t.collateral
  ring

/-- At every final price, a participant that did not lock ends with its token, worth the price. -/
theorem participant_declined (t : Terms) (P : ℝ) : participantPayoff t P declined = P := by
  show P + (0 : ℝ) + 0 = P
  ring

/-- The initiator prefers completing to walking away exactly when its premium
price is at least the rate less the collateral. -/
theorem initiator_reveals_iff (t : Terms) (P : ℝ) :
    initiatorPayoff t P abandoned ≤ initiatorPayoff t P completed ↔
      t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P := by
  rw [initiator_abandoned, initiator_completed]

/-- The participant prefers having completed to having kept its token exactly
when the price is at most its premium rate. -/
theorem participant_content_iff (t : Terms) (P : ℝ) :
    participantPayoff t P declined ≤ participantPayoff t P completed ↔
      P ≤ (1 + t.participantPremium) * t.rate := by
  rw [participant_declined, participant_completed]

/-- The range of final prices in which completing is right for both parties. -/
def InRange (t : Terms) (P : ℝ) : Prop :=
  t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P ∧
    P ≤ (1 + t.participantPremium) * t.rate

/-- The range as an interval of prices. -/
theorem inRange_iff (t : Terms) (P : ℝ) :
    InRange t P ↔
      (t.rate - t.collateral) / (1 + t.initiatorPremium) ≤ P ∧
        P ≤ (1 + t.participantPremium) * t.rate := by
  have positive : 0 < 1 + t.initiatorPremium := by linarith [t.initiatorPremium_nonneg]
  constructor
  · intro inside
    have both : t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P ∧
        P ≤ (1 + t.participantPremium) * t.rate := inside
    have lower := both.1
    exact ⟨(div_le_iff₀ positive).mpr (by linarith), both.2⟩
  · intro inside
    have lower := (div_le_iff₀ positive).mp inside.1
    show t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P ∧
      P ≤ (1 + t.participantPremium) * t.rate
    exact ⟨by linarith, inside.2⟩

/-- What the option to walk away is worth to the initiator at a given price:
the amount by which walking away beats completing, if it does. -/
theorem option_value (t : Terms) (P : ℝ) :
    max (initiatorPayoff t P completed) (initiatorPayoff t P abandoned) -
        initiatorPayoff t P completed =
      max (t.rate - t.collateral - (1 + t.initiatorPremium) * P) 0 := by
  rw [initiator_completed, initiator_abandoned]
  rcases le_total ((1 + t.initiatorPremium) * P) (t.rate - t.collateral) with below | above
  · rw [max_eq_right below, max_eq_left (sub_nonneg.mpr below)]
  · rw [max_eq_left above, max_eq_right (sub_nonpos.mpr above), sub_self]

/-- The price: where it starts, the factors by which it rises or falls, and the
probability of a rise. -/
structure Market where
  start : ℝ
  up : ℝ
  down : ℝ
  chance : ℝ
  start_pos : 0 < start
  down_pos : 0 < down
  down_le_up : down ≤ up
  chance_nonneg : 0 ≤ chance
  chance_le_one : chance ≤ 1

/-- The two price moves: `true` is a rise. -/
abbrev Moves := Bool × Bool

def factor (k : Market) (rise : Bool) : ℝ := bif rise then k.up else k.down

/-- The final price after the two moves. -/
def price (k : Market) : Moves → ℝ
  | (first, second) => k.start * factor k first * factor k second

def odds (k : Market) (rise : Bool) : ℝ := bif rise then k.chance else 1 - k.chance

/-- The probability of a pair of moves. -/
def weight (k : Market) : Moves → ℝ
  | (first, second) => odds k first * odds k second

/-- The expected factor of one move. -/
def drift (k : Market) : ℝ := k.chance * k.up + (1 - k.chance) * k.down

/-- The expectation of a quantity that depends on the two moves. -/
def expect (k : Market) (f : Moves → ℝ) : ℝ := ∑ x, weight k x * f x

/-- In every market, either price move multiplies the price by at least the factor for a fall. -/
theorem factor_ge (k : Market) (rise : Bool) : k.down ≤ factor k rise := by
  cases rise
  · exact le_refl k.down
  · exact k.down_le_up

/-- In every market, either price move multiplies the price by at most the factor for a rise. -/
theorem factor_le (k : Market) (rise : Bool) : factor k rise ≤ k.up := by
  cases rise
  · exact k.down_le_up
  · exact le_refl k.up

/-- In every market, either price move multiplies the price by a positive factor. -/
theorem factor_pos (k : Market) (rise : Bool) : 0 < factor k rise :=
  lt_of_lt_of_le k.down_pos (factor_ge k rise)

/-- No path ends below two falls. -/
theorem price_ge (k : Market) (x : Moves) : k.start * k.down * k.down ≤ price k x := by
  obtain ⟨first, second⟩ := x
  show k.start * k.down * k.down ≤ k.start * factor k first * factor k second
  have firstStep : k.start * k.down ≤ k.start * factor k first :=
    mul_le_mul_of_nonneg_left (factor_ge k first) k.start_pos.le
  exact mul_le_mul firstStep (factor_ge k second) k.down_pos.le
    (mul_nonneg k.start_pos.le (factor_pos k first).le)

/-- No path ends above two rises. -/
theorem price_le (k : Market) (x : Moves) : price k x ≤ k.start * k.up * k.up := by
  obtain ⟨first, second⟩ := x
  show k.start * factor k first * factor k second ≤ k.start * k.up * k.up
  have firstStep : k.start * factor k first ≤ k.start * k.up :=
    mul_le_mul_of_nonneg_left (factor_le k first) k.start_pos.le
  exact mul_le_mul firstStep (factor_le k second) (factor_pos k second).le
    (mul_nonneg k.start_pos.le (lt_of_lt_of_le k.down_pos k.down_le_up).le)

/-- After two falls the final price is the starting price multiplied twice by the factor for a
fall. -/
theorem price_falls (k : Market) : price k (false, false) = k.start * k.down * k.down := rfl

/-- After two rises the final price is the starting price multiplied twice by the factor for a
rise. -/
theorem price_rises (k : Market) : price k (true, true) = k.start * k.up * k.up := rfl

/-- In every market, the chance of a rise and the chance of a fall are both nonnegative. -/
theorem odds_nonneg (k : Market) (rise : Bool) : 0 ≤ odds k rise := by
  cases rise
  · show 0 ≤ 1 - k.chance
    linarith [k.chance_le_one]
  · exact k.chance_nonneg

/-- In every market, each pair of price moves has a nonnegative probability. -/
theorem weight_nonneg (k : Market) (x : Moves) : 0 ≤ weight k x := by
  obtain ⟨first, second⟩ := x
  show 0 ≤ odds k first * odds k second
  exact mul_nonneg (odds_nonneg k first) (odds_nonneg k second)

/-- In every market, the probabilities of the four pairs of price moves sum to one. -/
theorem weight_sum (k : Market) : ∑ x, weight k x = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, odds, Bool.cond_true,
    Bool.cond_false]
  ring

/-- The law of the two moves. -/
def law (k : Market) : PMF Moves :=
  PMF.ofFintype (fun x => ENNReal.ofReal (weight k x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nonneg k x), weight_sum,
      ENNReal.ofReal_one])

/-- The probability that the market's law gives a pair of price moves is the weight of that pair. -/
theorem law_toReal (k : Market) (x : Moves) : (law k x).toReal = weight k x := by
  show (ENNReal.ofReal (weight k x)).toReal = weight k x
  exact ENNReal.toReal_ofReal (weight_nonneg k x)

/-- An expectation over the two moves, written out. -/
theorem expect_eq (k : Market) (f : Moves → ℝ) :
    expect k f =
      k.chance * k.chance * f (true, true) + k.chance * (1 - k.chance) * f (true, false) +
        (1 - k.chance) * k.chance * f (false, true) +
        (1 - k.chance) * (1 - k.chance) * f (false, false) := by
  simp only [expect, Fintype.sum_prod_type, Fintype.sum_bool, weight, odds, Bool.cond_true,
    Bool.cond_false]
  ring

/-- The expected final price. -/
theorem expected_price (k : Market) : expect k (price k) = k.start * drift k * drift k := by
  simp only [expect_eq, price, factor, drift, Bool.cond_true, Bool.cond_false]
  ring

/-- The initiator's expected payoff when the swap always completes. -/
theorem initiator_expected (k : Market) (t : Terms) :
    expect k (fun x => initiatorPayoff t (price k x) completed) =
      (1 + t.initiatorPremium) * (k.start * drift k * drift k) := by
  simp only [expect_eq, initiator_completed, price, factor, drift, Bool.cond_true,
    Bool.cond_false]
  ring

/-- The participant's expected payoff when the swap always completes. -/
theorem participant_expected (k : Market) (t : Terms) :
    expect k (fun x => participantPayoff t (price k x) completed) =
      (1 + t.participantPremium) * t.rate := by
  simp only [expect_eq, participant_completed]
  ring

/-- The participant's expected payoff if it never locks: the expected price. -/
theorem participant_outside (k : Market) (t : Terms) :
    expect k (fun x => participantPayoff t (price k x) declined) =
      k.start * drift k * drift k := by
  simp only [expect_eq, participant_declined, price, factor, drift, Bool.cond_true,
    Bool.cond_false]
  ring

/-- The initiator walks away after two falls and completes otherwise. -/
def walk : Moves → Outcome
  | (true, true) => completed
  | (true, false) => completed
  | (false, true) => completed
  | (false, false) => abandoned

/-- The participant does not lock after a first rise and completes otherwise. -/
def refuse : Moves → Outcome
  | (true, true) => declined
  | (true, false) => declined
  | (false, true) => completed
  | (false, false) => completed

/-- The initiator's option is in the money. If a fall is possible and the
lowest price is below the range, walking away after two falls is strictly
better for the initiator in expectation than always completing. -/
theorem walk_gain (k : Market) (t : Terms) (canFall : k.chance < 1)
    (below : (1 + t.initiatorPremium) * (k.start * k.down * k.down) <
      t.rate - t.collateral) :
    expect k (fun x => initiatorPayoff t (price k x) completed) <
      expect k (fun x => initiatorPayoff t (price k x) (walk x)) := by
  have gap : 0 < (1 - k.chance) * (1 - k.chance) *
      (t.rate - t.collateral - (1 + t.initiatorPremium) * (k.start * k.down * k.down)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  simp only [expect_eq, walk, initiator_completed, initiator_abandoned, price, factor,
    Bool.cond_true, Bool.cond_false]
  nlinarith [gap]

/-- The participant's option is in the money. If a rise is possible and the
expected price after a rise is above the participant's premium rate, not
locking after a rise is strictly better for the participant in expectation than
always completing. -/
theorem refuse_gain (k : Market) (t : Terms) (canRise : 0 < k.chance)
    (above : (1 + t.participantPremium) * t.rate < k.start * k.up * drift k) :
    expect k (fun x => participantPayoff t (price k x) completed) <
      expect k (fun x => participantPayoff t (price k x) (refuse x)) := by
  have gap : 0 < k.chance *
      (k.start * k.up * (k.chance * k.up + (1 - k.chance) * k.down) -
        (1 + t.participantPremium) * t.rate) :=
    mul_pos canRise (by
      have unfolded : k.start * k.up * drift k =
          k.start * k.up * (k.chance * k.up + (1 - k.chance) * k.down) := rfl
      linarith)
  simp only [expect_eq, refuse, participant_completed, participant_declined, price, factor,
    Bool.cond_true, Bool.cond_false]
  nlinarith [gap]

/-- The collateral keeps the initiator from walking away on every path exactly
when it is at least the rate less its premium on the lowest price. -/
theorem collateral_covers_iff (k : Market) (t : Terms) :
    (∀ x, t.rate - t.collateral ≤ (1 + t.initiatorPremium) * price k x) ↔
      t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤ t.collateral := by
  have positive : 0 ≤ 1 + t.initiatorPremium := by linarith [t.initiatorPremium_nonneg]
  constructor
  · intro covers
    have lowest := covers (false, false)
    rw [price_falls] at lowest
    linarith
  · intro enough x
    have scaled := mul_le_mul_of_nonneg_left (price_ge k x) positive
    linarith

/-- The participant never regrets locking on any path exactly when its premium
rate is at least the highest price. -/
theorem rate_covers_iff (k : Market) (t : Terms) :
    (∀ x, price k x ≤ (1 + t.participantPremium) * t.rate) ↔
      k.start * k.up * k.up ≤ (1 + t.participantPremium) * t.rate := by
  constructor
  · intro covers
    have highest := covers (true, true)
    rw [price_rises] at highest
    exact highest
  · intro enough x
    exact (price_le k x).trans enough

end Dovetail.Finance.Swap
