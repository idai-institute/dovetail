import Dovetail.Finance.Swap.Payoff

/-! A hashed timelock swap with a cost of waiting and a pledge from the participant.

`Payoff` has no cost of waiting, and only the initiator posts collateral. Two
frictions are added here, at the level of the payoffs.

* **Waiting.** A token that comes back to its owner only when its lock times
  out is worth a fraction `refund` of its value to that owner. This applies to
  the initiator's tokens whenever the participant does not take them, and to
  the participant's token when it was locked and the initiator did not take it.
  Tokens that change hands do so at once. Collateral is not discounted.
* **A pledge.** The participant posts an amount that goes to the initiator if
  the participant does not lock.

With a refund fraction of one and no pledge these are the payoffs of `Payoff`.

Results on waiting:

* the initiator completes rather than walks away exactly when its premium price
  is at least the refunded rate less the collateral, a lower bar than before;
* a participant that locked and was abandoned ends with less than the token it
  started with exactly when the collateral is below the cost of the wait;
* without waiting and without collateral the initiator's choice costs it
  nothing: facing a locked participant it never ends below what it started
  with. With a cost of waiting it does end below, at every price at which
  completing is worth less than the rate;
* the collateral that keeps the initiator from walking away on every price path
  is the refunded rate less its premium on the lowest price.

Results on the pledge:

* the participant prefers completing to not locking exactly when the price less
  the pledge is at most its premium rate;
* the pledge keeps the participant locking after either first move, in
  expectation, exactly when it is at least the expected price after a rise less
  the participant's premium rate;
* a collateral and a pledge at those levels make each decision of honest play
  right given what is then known.

These are statements about payoffs. The arena of `Arena` has neither friction,
so no equilibrium of an arena is claimed here. The pledge has the triggers of
the collateral that the published analysis with a deposit from each party has
the participant post: it goes to the initiator if the participant does not
lock, and is the participant's again once it has locked. There the two
deposits are equal, are held by a trusted party and are discounted while held;
here the amounts may differ and the holding is not modelled. The cost of
waiting is a simplification of discounting. -/
noncomputable section
namespace Dovetail.Finance.Swap

/-- The fraction of its value that a token keeps when it comes back only at a
timeout, and the participant's pledge. -/
structure Frictions where
  refund : ℝ
  pledge : ℝ
  refund_pos : 0 < refund
  refund_le_one : refund ≤ 1
  pledge_nonneg : 0 ≤ pledge

/-- No cost of waiting and no pledge. -/
def frictionless : Frictions := ⟨1, 0, zero_lt_one, le_refl 1, le_refl 0⟩

def initiatorNet (t : Terms) (f : Frictions) (P : ℝ) (o : Outcome) : ℝ :=
  (bif initiatorKeeps o then f.refund * t.rate else 0) +
    (bif initiatorGets o then (1 + t.initiatorPremium) * P else 0) -
    (bif forfeited o then t.collateral else 0) +
    (bif o.locked then 0 else f.pledge)

def participantNet (t : Terms) (f : Frictions) (P : ℝ) (o : Outcome) : ℝ :=
  (bif participantKeeps o then (bif o.locked then f.refund * P else P) else 0) +
    (bif participantGets o then (1 + t.participantPremium) * t.rate else 0) +
    (bif forfeited o then t.collateral else 0) -
    (bif o.locked then 0 else f.pledge)

/-- Without frictions the initiator's payoff is that of `Payoff`. -/
theorem initiatorNet_frictionless (t : Terms) (P : ℝ) (o : Outcome) :
    initiatorNet t frictionless P o = initiatorPayoff t P o := by
  rcases o with ⟨locked, revealed, claimed⟩
  cases locked <;> cases revealed <;> cases claimed <;>
    simp [initiatorNet, initiatorPayoff, initiatorKeeps, initiatorGets, forfeited,
      frictionless]

/-- Without frictions the participant's payoff is that of `Payoff`. -/
theorem participantNet_frictionless (t : Terms) (P : ℝ) (o : Outcome) :
    participantNet t frictionless P o = participantPayoff t P o := by
  rcases o with ⟨locked, revealed, claimed⟩
  cases locked <;> cases revealed <;> cases claimed <;>
    simp [participantNet, participantPayoff, participantKeeps, participantGets, forfeited,
      frictionless]

/-- With a cost of waiting and a pledge, at every final price an initiator whose swap completed
ends with the price raised by its premium, as without them. -/
theorem initiatorNet_completed (t : Terms) (f : Frictions) (P : ℝ) :
    initiatorNet t f P completed = (1 + t.initiatorPremium) * P := by
  show (0 : ℝ) + (1 + t.initiatorPremium) * P - 0 + 0 = (1 + t.initiatorPremium) * P
  ring

/-- With a cost of waiting and a pledge, an initiator that walked away ends with the refund
fraction of the rate less the collateral. -/
theorem initiatorNet_abandoned (t : Terms) (f : Frictions) (P : ℝ) :
    initiatorNet t f P abandoned = f.refund * t.rate - t.collateral := by
  show f.refund * t.rate + (0 : ℝ) - t.collateral + 0 = f.refund * t.rate - t.collateral
  ring

/-- With a cost of waiting and a pledge, when the participant did not lock the initiator ends
with the refund fraction of the rate and the pledge. -/
theorem initiatorNet_declined (t : Terms) (f : Frictions) (P : ℝ) :
    initiatorNet t f P declined = f.refund * t.rate + f.pledge := by
  show f.refund * t.rate + (0 : ℝ) - 0 + f.pledge = f.refund * t.rate + f.pledge
  ring

/-- With a cost of waiting and a pledge, a participant whose swap completed ends with the rate
raised by its premium, as without them. -/
theorem participantNet_completed (t : Terms) (f : Frictions) (P : ℝ) :
    participantNet t f P completed = (1 + t.participantPremium) * t.rate := by
  show (0 : ℝ) + (1 + t.participantPremium) * t.rate + 0 - 0 =
    (1 + t.participantPremium) * t.rate
  ring

/-- With a cost of waiting and a pledge, a participant that locked and was abandoned ends with
the refund fraction of the price and the collateral. -/
theorem participantNet_abandoned (t : Terms) (f : Frictions) (P : ℝ) :
    participantNet t f P abandoned = f.refund * P + t.collateral := by
  show f.refund * P + (0 : ℝ) + t.collateral - 0 = f.refund * P + t.collateral
  ring

/-- With a cost of waiting and a pledge, a participant that did not lock ends with the price less
the pledge. -/
theorem participantNet_declined (t : Terms) (f : Frictions) (P : ℝ) :
    participantNet t f P declined = P - f.pledge := by
  show P + (0 : ℝ) + 0 - f.pledge = P - f.pledge
  ring

/-- With a cost of waiting, the initiator prefers completing to walking away
exactly when its premium price is at least the refunded rate less the
collateral. -/
theorem initiator_reveals_iff_waiting (t : Terms) (f : Frictions) (P : ℝ) :
    initiatorNet t f P abandoned ≤ initiatorNet t f P completed ↔
      f.refund * t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P := by
  rw [initiatorNet_abandoned, initiatorNet_completed]

/-- Waiting lowers the bar: at any price at which the initiator completes
without a cost of waiting, it completes with one. -/
theorem waiting_lowers_bar (t : Terms) (f : Frictions) (P : ℝ)
    (completes : t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P) :
    f.refund * t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P := by
  have shrink := mul_le_mul_of_nonneg_right f.refund_le_one t.rate_nonneg
  linarith

/-- A participant that locked and was abandoned ends with less than the token
it started with exactly when the collateral is below the cost of the wait. -/
theorem abandoned_loses_iff (t : Terms) (f : Frictions) (P : ℝ) :
    participantNet t f P abandoned < P ↔ t.collateral < (1 - f.refund) * P := by
  rw [participantNet_abandoned]
  constructor <;> intro h <;> linarith

/-- Without a cost of waiting and without collateral, the initiator's choice
costs it nothing: facing a locked participant, the better of completing and
walking away never leaves it below the tokens it started with. -/
theorem option_free (t : Terms) (f : Frictions) (P : ℝ) (prompt : f.refund = 1)
    (bare : t.collateral = 0) :
    t.rate ≤ max (initiatorNet t f P completed) (initiatorNet t f P abandoned) := by
  have walk : initiatorNet t f P abandoned = t.rate := by
    rw [initiatorNet_abandoned, prompt, bare]
    ring
  exact le_of_eq_of_le walk.symm (le_max_right _ _)

/-- With a cost of waiting the choice is no longer free: at any price at which
completing is worth less than the rate, the initiator ends below the tokens it
started with whatever it does. -/
theorem option_costs (t : Terms) (f : Frictions) (P : ℝ) (waits : f.refund < 1)
    (trades : 0 < t.rate) (low : (1 + t.initiatorPremium) * P < t.rate) :
    max (initiatorNet t f P completed) (initiatorNet t f P abandoned) < t.rate := by
  have shrink := mul_lt_mul_of_pos_right waits trades
  rw [initiatorNet_completed, initiatorNet_abandoned]
  exact max_lt low (by linarith [t.collateral_nonneg])

/-- An initiator whose counterparty never locks gets its tokens back late, and
the pledge. -/
theorem declined_cost (t : Terms) (f : Frictions) (P : ℝ) :
    t.rate - initiatorNet t f P declined = (1 - f.refund) * t.rate - f.pledge := by
  rw [initiatorNet_declined]
  ring

/-- With a cost of waiting, the collateral keeps the initiator from walking
away on every price path exactly when it is at least the refunded rate less
its premium on the lowest price. -/
theorem collateral_covers_waiting_iff (k : Market) (t : Terms) (f : Frictions) :
    (∀ x, f.refund * t.rate - t.collateral ≤ (1 + t.initiatorPremium) * price k x) ↔
      f.refund * t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤
        t.collateral := by
  have positive : 0 ≤ 1 + t.initiatorPremium := by linarith [t.initiatorPremium_nonneg]
  constructor
  · intro covers
    have lowest := covers (false, false)
    rw [price_falls] at lowest
    linarith
  · intro enough x
    have scaled := mul_le_mul_of_nonneg_left (price_ge k x) positive
    linarith

/-- With a pledge, the participant prefers completing to not locking exactly
when the price less the pledge is at most its premium rate. -/
theorem participant_locks_iff_pledge (t : Terms) (f : Frictions) (P : ℝ) :
    participantNet t f P declined ≤ participantNet t f P completed ↔
      P - f.pledge ≤ (1 + t.participantPremium) * t.rate := by
  rw [participantNet_declined, participantNet_completed]

/-- What not locking is worth after a first price move, in expectation over
the second: the expected final price less the pledge. -/
theorem declined_expected (k : Market) (t : Terms) (f : Frictions) (rise : Bool) :
    k.chance * participantNet t f (price k (rise, true)) declined +
        (1 - k.chance) * participantNet t f (price k (rise, false)) declined =
      k.start * factor k rise * drift k - f.pledge := by
  rw [participantNet_declined, participantNet_declined]
  show k.chance * (k.start * factor k rise * k.up - f.pledge) +
      (1 - k.chance) * (k.start * factor k rise * k.down - f.pledge) =
    k.start * factor k rise * (k.chance * k.up + (1 - k.chance) * k.down) - f.pledge
  ring

/-- In every market, the expected factor of one price move is nonnegative. Restated here for the
results on the pledge. -/
theorem drift_ge_zero (k : Market) : 0 ≤ drift k := by
  have rise := mul_nonneg k.chance_nonneg (lt_of_lt_of_le k.down_pos k.down_le_up).le
  have fall := mul_nonneg (show (0 : ℝ) ≤ 1 - k.chance by linarith [k.chance_le_one])
    k.down_pos.le
  show 0 ≤ k.chance * k.up + (1 - k.chance) * k.down
  linarith

/-- The pledge keeps the participant locking after either first price move, in
expectation and against an initiator that completes, exactly when it is at
least the expected final price after a rise less the participant's premium
rate. -/
theorem pledge_covers_iff (k : Market) (t : Terms) (f : Frictions) :
    (∀ rise : Bool, k.start * factor k rise * drift k - f.pledge ≤
        (1 + t.participantPremium) * t.rate) ↔
      k.start * k.up * drift k - (1 + t.participantPremium) * t.rate ≤ f.pledge := by
  constructor
  · intro covers
    have highest := covers true
    have top : factor k true = k.up := rfl
    rw [top] at highest
    linarith
  · intro enough rise
    have lower : k.start * factor k rise ≤ k.start * k.up :=
      mul_le_mul_of_nonneg_left (factor_le k rise) k.start_pos.le
    have scaled := mul_le_mul_of_nonneg_right lower (drift_ge_zero k)
    linarith

/-- A collateral and a pledge at their least levels make each decision of
honest play right given what is then known: the initiator completes on every
price path, and the participant locks after either first move. -/
theorem both_cover (k : Market) (t : Terms) (f : Frictions)
    (collateral : f.refund * t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤
      t.collateral)
    (pledge : k.start * k.up * drift k - (1 + t.participantPremium) * t.rate ≤ f.pledge) :
    (∀ x, initiatorNet t f (price k x) abandoned ≤ initiatorNet t f (price k x) completed) ∧
      ∀ rise : Bool,
        k.chance * participantNet t f (price k (rise, true)) declined +
            (1 - k.chance) * participantNet t f (price k (rise, false)) declined ≤
          k.chance * participantNet t f (price k (rise, true)) completed +
            (1 - k.chance) * participantNet t f (price k (rise, false)) completed := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [initiator_reveals_iff_waiting]
    exact (collateral_covers_waiting_iff k t f).mpr collateral x
  · intro rise
    rw [declined_expected, participantNet_completed, participantNet_completed]
    have covered := (pledge_covers_iff k t f).mpr pledge rise
    linarith

/-- An instance. The rate is one hundred and both premiums are a quarter; the
price starts at one hundred and rises by three tenths or falls by a fifth with
equal chance. The lowest price is sixty-four and the expected price after a
rise is one hundred and thirty-six and a half. Without a cost of waiting the
collateral must be twenty; if a late token is worth nine tenths, ten is
enough. The pledge must be eleven and a half. -/
theorem frictions_instance :
    (100 : ℝ) - (1 + 1 / 4) * (100 * (4 / 5) * (4 / 5)) = 20 ∧
      (9 / 10 : ℝ) * 100 - (1 + 1 / 4) * (100 * (4 / 5) * (4 / 5)) = 10 ∧
      (100 : ℝ) * (13 / 10) * (1 / 2 * (13 / 10) + (1 - 1 / 2) * (4 / 5)) -
        (1 + 1 / 4) * 100 = 23 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end Dovetail.Finance.Swap
