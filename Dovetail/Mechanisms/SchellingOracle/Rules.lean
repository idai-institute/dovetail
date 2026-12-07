import Dovetail.Mechanisms.SchellingOracle.Payoff

/-! The bribe against any way of counting reports.

`Payoff` has a yes-or-no question, a simple majority, a reward for matching the
result exactly and a fixed stake. None of the four matters to the attack. Here
voters report values of any kind, an arbitrary rule turns the reports into a
result, an arbitrary test says which voters are rewarded, and the stake lost by
a voter that is not rewarded may depend on all the reports. The briber pays its
bribe to every voter that reports the target if the result is not the target.

* Whatever the rule, as long as a report equal to the result is rewarded and
  the stake never exceeds a bound: if the bribe is at least the reward plus
  that bound, a voter does at least as well reporting the target as reporting
  anything else, whatever the others report. When the result is the target the
  briber pays nothing.
* If one voter cannot move a result on which all the others agree, and a voter
  that alone departs from the others is not rewarded: every voter reporting the
  same value is an equilibrium outcome whenever the bribe is at most the reward
  plus the stake, whatever that value is; and above the reward plus the bound a
  voter gains by leaving any such agreement for the target.
* If a voter that alone reports the target is still rewarded, as when reports
  within some distance of the result are rewarded and the target is within that
  distance of what the others report, it earns the reward and the whole bribe.
  Any positive bribe then moves a voter.

The simple majority among at least three voters and the median of three
reported numbers are rules that one voter cannot move, and with a reward for
matching the result exactly they meet all the conditions. So the three facts of
`Payoff` hold for the median rule as they do for the majority, and `Payoff` is
the special case of a majority, an exact reward and a constant stake.

A larger required majority changes one thing, the amount the briber must be
able to pay if it fails: with `k` votes needed for yes, a briber that wants yes
pays at most `k - 1` voters, and one that wants no at most `n - k`.

Sealed reports and rules that one voter can move are not covered. A stake that
grows with disagreement is treated only through its bound; its form in the
literature was not read. -/
noncomputable section
namespace Dovetail.Mechanisms.SchellingOracle
open scoped BigOperators

/-- The reward, a bound on the stake lost by a voter that is not rewarded, the
result the briber wants, and the bribe it has promised. -/
structure Offer (R : Type) where
  reward : ℝ
  stake : ℝ
  target : R
  bribe : ℝ
  reward_nonneg : 0 ≤ reward
  stake_nonneg : 0 ≤ stake
  bribe_nonneg : 0 ≤ bribe

/-- A vote and its opposite differ. -/
theorem flip_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

/-- With at least three voters, one vote does not change a result on which all
the others agree. -/
theorem others_decide (n : ℕ) (three : 3 ≤ n) (v x : Bool) :
    result n (ballots (if v = true then n - 1 else 0) x) = v := by
  cases v with
  | false =>
    cases x with
    | false =>
      exact decide_eq_false (by
        show ¬ n < 2 * (0 + 0)
        omega)
    | true =>
      exact decide_eq_false (by
        show ¬ n < 2 * (0 + 1)
        omega)
  | true =>
    cases x with
    | false =>
      exact decide_eq_true (by
        show n < 2 * (n - 1 + 0)
        omega)
    | true =>
      exact decide_eq_true (by
        show n < 2 * (n - 1 + 1)
        omega)

variable {n : ℕ} {R : Type} [DecidableEq R]

/-- A voter's payoff under a rule `agg` for the result, a test `rewarded` for
who receives the reward, and a schedule `penalty` for the stake lost. -/
def rulePay (o : Offer R) (agg : (Fin n → R) → R) (rewarded : (Fin n → R) → Fin n → Bool)
    (penalty : (Fin n → R) → ℝ) (reports : Fin n → R) (i : Fin n) : ℝ :=
  (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0)

/-- A report that matches the result earns exactly the reward, if matching
reports are rewarded. -/
theorem rule_matched (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (covers : ∀ (p : Fin n → R) (j : Fin n), p j = agg p → rewarded p j = true)
    (reports : Fin n → R) (i : Fin n) (matched : reports i = agg reports) :
    rulePay o agg rewarded penalty reports i = o.reward := by
  have first : (if rewarded reports i = true then o.reward else -penalty reports) =
      o.reward := ite_eq_left (covers reports i matched)
  have unpaid : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) = 0 :=
    ite_eq_right (fun c => c.2 (matched.symm.trans c.1))
  show (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) = o.reward
  rw [first, unpaid, add_zero]

/-- A report other than the target never earns more than the reward. -/
theorem rule_le_reward_of_ne (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (reports : Fin n → R) (i : Fin n) (against : reports i ≠ o.target)
    (nonneg : 0 ≤ penalty reports) : rulePay o agg rewarded penalty reports i ≤ o.reward := by
  have unpaid : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) = 0 :=
    ite_eq_right (fun c => against c.1)
  show (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) ≤ o.reward
  rw [unpaid, add_zero]
  by_cases paid : rewarded reports i = true
  · exact le_of_eq (ite_eq_left paid)
  · have value : (if rewarded reports i = true then o.reward else -penalty reports) =
        -penalty reports := ite_eq_right paid
    rw [value]
    linarith [o.reward_nonneg]

/-- If the bribe is at least the reward plus the bound on the stake, a report
of the target earns at least the reward. -/
theorem reward_le_rule_target (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (covers : ∀ (p : Fin n → R) (j : Fin n), p j = agg p → rewarded p j = true)
    (reports : Fin n → R) (i : Fin n) (own : reports i = o.target)
    (bounded : penalty reports ≤ o.stake) (large : o.reward + o.stake ≤ o.bribe) :
    o.reward ≤ rulePay o agg rewarded penalty reports i := by
  show o.reward ≤ (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0)
  by_cases paid : rewarded reports i = true
  · have value : (if rewarded reports i = true then o.reward else -penalty reports) =
        o.reward := ite_eq_left paid
    have extra : 0 ≤ (if reports i = o.target ∧ agg reports ≠ o.target
        then o.bribe else 0) := by
      by_cases due : reports i = o.target ∧ agg reports ≠ o.target
      · have bribed : (if reports i = o.target ∧ agg reports ≠ o.target
            then o.bribe else 0) = o.bribe := ite_eq_left due
        exact o.bribe_nonneg.trans (le_of_eq bribed.symm)
      · have quiet : (if reports i = o.target ∧ agg reports ≠ o.target
            then o.bribe else 0) = 0 := ite_eq_right due
        exact le_of_eq quiet.symm
    rw [value]
    linarith
  · have value : (if rewarded reports i = true then o.reward else -penalty reports) =
        -penalty reports := ite_eq_right paid
    have due : reports i = o.target ∧ agg reports ≠ o.target :=
      ⟨own, fun same => paid (covers reports i (own.trans same.symm))⟩
    have bribed : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
        o.bribe := ite_eq_left due
    rw [value, bribed]
    linarith

/-- The attack does not depend on the rule. Whatever rule gives the result,
whoever is rewarded as long as matching reports are, and whatever the stake as
long as it stays within its bound, a voter does at least as well reporting the
target as reporting anything else, whatever the others report, once the bribe
is at least the reward plus the bound. -/
theorem rule_target_dominant (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (covers : ∀ (p : Fin n → R) (j : Fin n), p j = agg p → rewarded p j = true)
    (bounded : ∀ p, 0 ≤ penalty p ∧ penalty p ≤ o.stake)
    (large : o.reward + o.stake ≤ o.bribe) (reports : Fin n → R) (i : Fin n) :
    rulePay o agg rewarded penalty reports i ≤
      rulePay o agg rewarded penalty (Function.update reports i o.target) i := by
  by_cases same : reports i = o.target
  · have fixed : Function.update reports i o.target = reports := by
      rw [← same]
      exact Function.update_eq_self i reports
    rw [fixed]
  · have upper := rule_le_reward_of_ne o agg rewarded penalty reports i same
      (bounded reports).1
    have lower := reward_le_rule_target o agg rewarded penalty covers
      (Function.update reports i o.target) i (Function.update_self i o.target reports)
      (bounded (Function.update reports i o.target)).2 large
    exact upper.trans lower

/-- What the briber pays under a rule. -/
def ruleCost (o : Offer R) (agg : (Fin n → R) → R) (reports : Fin n → R) : ℝ :=
  ∑ i, (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0)

/-- Under any rule the attack is free when it succeeds. -/
theorem rule_cost_zero (o : Offer R) (agg : (Fin n → R) → R) (reports : Fin n → R)
    (success : agg reports = o.target) : ruleCost o agg reports = 0 :=
  Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun c => c.2 success))

/-- When it fails, the briber pays every voter that reported the target. -/
theorem rule_cost_failed (o : Offer R) (agg : (Fin n → R) → R) (reports : Fin n → R)
    (failed : agg reports ≠ o.target) :
    ruleCost o agg reports =
      ((Finset.univ.filter (fun i => reports i = o.target)).card : ℝ) * o.bribe := by
  have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
        (if reports i = o.target then o.bribe else 0) := by
    intro i _
    by_cases isTarget : reports i = o.target
    · have due : reports i = o.target ∧ agg reports ≠ o.target := ⟨isTarget, failed⟩
      have paid : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
          o.bribe := ite_eq_left due
      have plain : (if reports i = o.target then o.bribe else 0) = o.bribe :=
        ite_eq_left isTarget
      exact paid.trans plain.symm
    · have paid : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
          0 := ite_eq_right (fun c => isTarget c.1)
      have plain : (if reports i = o.target then o.bribe else 0) = 0 :=
        ite_eq_right isTarget
      exact paid.trans plain.symm
  have moved := (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
    (fun i => reports i = o.target) (fun _ => o.bribe)).symm
  show ∑ i, (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) = _
  rw [Finset.sum_congr rfl each, moved, Finset.sum_const, nsmul_eq_mul]

/-- One voter cannot move a result on which all the others agree. -/
def Robust (agg : (Fin n → R) → R) : Prop :=
  ∀ (reports : Fin n → R) (i : Fin n) (v : R), (∀ j, j ≠ i → reports j = v) → agg reports = v

/-- A voter that alone departs from what all the others report is not rewarded. -/
def DissentUnpaid (rewarded : (Fin n → R) → Fin n → Bool) : Prop :=
  ∀ (reports : Fin n → R) (i : Fin n) (v : R),
    (∀ j, j ≠ i → reports j = v) → reports i ≠ v → rewarded reports i = false

/-- Under a rule that one voter cannot move, when all report alike each earns
the reward, whatever they report. -/
theorem rule_unanimous (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (robust : Robust agg)
    (covers : ∀ (p : Fin n → R) (j : Fin n), p j = agg p → rewarded p j = true)
    (i : Fin n) (v : R) : rulePay o agg rewarded penalty (fun _ => v) i = o.reward :=
  rule_matched o agg rewarded penalty covers (fun _ => v) i
    (robust (fun _ => v) i v (fun _ _ => rfl)).symm

/-- Agreement is an equilibrium outcome, true or not. Against others that all
report the same value, a voter earns no more than the reward whatever it
reports, if the bribe is at most the reward plus the stake. -/
theorem rule_agreement_stable (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (robust : Robust agg) (unpaid : DissentUnpaid rewarded) (reports : Fin n → R)
    (i : Fin n) (v : R) (others : ∀ j, j ≠ i → reports j = v)
    (nonneg : 0 ≤ penalty reports) (small : o.bribe ≤ o.reward + penalty reports) :
    rulePay o agg rewarded penalty reports i ≤ o.reward := by
  have outcome : agg reports = v := robust reports i v others
  show (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) ≤ o.reward
  by_cases own : reports i = v
  · have quiet : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) = 0 :=
      ite_eq_right (fun c => c.2 ((outcome.trans own.symm).trans c.1))
    rw [quiet, add_zero]
    by_cases paid : rewarded reports i = true
    · exact le_of_eq (ite_eq_left paid)
    · have value : (if rewarded reports i = true then o.reward else -penalty reports) =
          -penalty reports := ite_eq_right paid
      rw [value]
      linarith [o.reward_nonneg]
  · have lost : rewarded reports i = false := unpaid reports i v others own
    have value : (if rewarded reports i = true then o.reward else -penalty reports) =
        -penalty reports :=
      ite_eq_right (fun paid => Bool.false_ne_true (lost.symm.trans paid))
    rw [value]
    by_cases due : reports i = o.target ∧ agg reports ≠ o.target
    · have bribed : (if reports i = o.target ∧ agg reports ≠ o.target
          then o.bribe else 0) = o.bribe := ite_eq_left due
      rw [bribed]
      linarith
    · have quiet : (if reports i = o.target ∧ agg reports ≠ o.target
          then o.bribe else 0) = 0 := ite_eq_right due
      rw [quiet]
      linarith [o.reward_nonneg]

/-- Above the reward plus the bound on the stake, a voter gains by leaving any
agreement on another value for the target. -/
theorem rule_agreement_breaks (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (robust : Robust agg) (unpaid : DissentUnpaid rewarded) (reports : Fin n → R)
    (i : Fin n) (v : R) (others : ∀ j, j ≠ i → reports j = v) (own : reports i = o.target)
    (off : v ≠ o.target) (bounded : penalty reports ≤ o.stake)
    (strict : o.reward + o.stake < o.bribe) :
    o.reward < rulePay o agg rewarded penalty reports i := by
  have outcome : agg reports = v := robust reports i v others
  have lost : rewarded reports i = false :=
    unpaid reports i v others (fun same => off (same.symm.trans own))
  have value : (if rewarded reports i = true then o.reward else -penalty reports) =
      -penalty reports :=
    ite_eq_right (fun paid => Bool.false_ne_true (lost.symm.trans paid))
  have due : reports i = o.target ∧ agg reports ≠ o.target :=
    ⟨own, fun same => off (outcome.symm.trans same)⟩
  have bribed : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
      o.bribe := ite_eq_left due
  show o.reward < (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0)
  rw [value, bribed]
  linarith

/-- A voter that reports the target, is rewarded all the same, and does not
carry the result earns the reward and the whole bribe. -/
theorem rule_rewarded_dissent (o : Offer R) (agg : (Fin n → R) → R)
    (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ)
    (reports : Fin n → R) (i : Fin n) (own : reports i = o.target)
    (failed : agg reports ≠ o.target) (paid : rewarded reports i = true) :
    rulePay o agg rewarded penalty reports i = o.reward + o.bribe := by
  have value : (if rewarded reports i = true then o.reward else -penalty reports) =
      o.reward := ite_eq_left paid
  have due : reports i = o.target ∧ agg reports ≠ o.target := ⟨own, failed⟩
  have bribed : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
      o.bribe := ite_eq_left due
  show (if rewarded reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
    o.reward + o.bribe
  rw [value, bribed]

/-- The reward for a report that matches the result exactly. -/
def exactReward (agg : (Fin n → R) → R) : (Fin n → R) → Fin n → Bool :=
  fun reports i => decide (reports i = agg reports)

/-- Under any aggregation rule, a report that matches the result is rewarded by the rule that
rewards exact matches. -/
theorem exact_covers (agg : (Fin n → R) → R) (p : Fin n → R) (j : Fin n)
    (matched : p j = agg p) : exactReward agg p j = true :=
  decide_eq_true matched

/-- With an exact reward under a rule that one voter cannot move, a voter that
alone departs from the others is not rewarded. -/
theorem exact_unpaid (agg : (Fin n → R) → R) (robust : Robust agg) :
    DissentUnpaid (exactReward agg) := by
  intro reports i v others apart
  have outcome : agg reports = v := robust reports i v others
  exact decide_eq_false (fun same => apart (same.trans outcome))

/-- With an exact reward, a report that does not match the result loses the
stake, and earns the bribe if it was the target. -/
theorem rule_exact_unmatched (o : Offer R) (agg : (Fin n → R) → R)
    (penalty : (Fin n → R) → ℝ) (reports : Fin n → R) (i : Fin n)
    (unmatched : reports i ≠ agg reports) :
    rulePay o agg (exactReward agg) penalty reports i =
      -penalty reports + (if reports i = o.target then o.bribe else 0) := by
  have first : (if exactReward agg reports i = true then o.reward else -penalty reports) =
      -penalty reports := ite_eq_right (fun paid => unmatched (of_decide_eq_true paid))
  have second : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
      (if reports i = o.target then o.bribe else 0) := by
    by_cases isTarget : reports i = o.target
    · have due : reports i = o.target ∧ agg reports ≠ o.target :=
        ⟨isTarget, fun same => unmatched (isTarget.trans same.symm)⟩
      have paid : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
          o.bribe := ite_eq_left due
      have plain : (if reports i = o.target then o.bribe else 0) = o.bribe :=
        ite_eq_left isTarget
      exact paid.trans plain.symm
    · have paid : (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
          0 := ite_eq_right (fun c => isTarget c.1)
      have plain : (if reports i = o.target then o.bribe else 0) = 0 :=
        ite_eq_right isTarget
      exact paid.trans plain.symm
  show (if exactReward agg reports i = true then o.reward else -penalty reports) +
    (if reports i = o.target ∧ agg reports ≠ o.target then o.bribe else 0) =
    -penalty reports + (if reports i = o.target then o.bribe else 0)
  rw [first, second]

/-- The simple majority of `Payoff` as a rule. -/
def majority : (Fin n → Bool) → Bool := fun votes => result n (yesCount votes)

/-- The offer that corresponds to a setting of `Payoff`. -/
def Setting.offer (s : Setting) : Offer Bool :=
  ⟨s.reward, s.stake, s.target, s.bribe, s.reward_nonneg, s.stake_nonneg, s.bribe_nonneg⟩

/-- `Payoff` is the special case of a majority, an exact reward and a constant stake. -/
theorem rule_majority (s : Setting) (votes : Fin n → Bool) (i : Fin n) :
    rulePay s.offer majority (exactReward majority) (fun _ => s.stake) votes i =
      voterPay s votes i := by
  have split : result n (yesCount votes) =
      result n (ballots (othersYes votes i) (votes i)) :=
    congrArg (result n) (yes_split votes i)
  by_cases matched : votes i = result n (yesCount votes)
  · have general : rulePay s.offer majority (exactReward majority) (fun _ => s.stake)
        votes i = s.reward :=
      rule_matched s.offer majority (exactReward majority) (fun _ => s.stake)
        (exact_covers majority) votes i matched
    have base : voterPay s votes i = s.reward :=
      pay_matched s n (othersYes votes i) (votes i) (matched.trans split)
    exact general.trans base.symm
  · have general : rulePay s.offer majority (exactReward majority) (fun _ => s.stake)
        votes i = -s.stake + (if votes i = s.target then s.bribe else 0) :=
      rule_exact_unmatched s.offer majority (fun _ => s.stake) votes i matched
    have base : voterPay s votes i =
        -s.stake + (if votes i = s.target then s.bribe else 0) :=
      pay_unmatched s n (othersYes votes i) (votes i)
        (fun same => matched (same.trans split.symm))
    exact general.trans base.symm

/-- A simple majority among at least three voters cannot be moved by one of them. -/
theorem majority_robust (three : 3 ≤ n) : Robust (majority : (Fin n → Bool) → Bool) := by
  intro votes i v others
  show result n (yesCount votes) = v
  rw [yes_split votes i, others_agree votes (fun _ : Fin n => v) i others,
    others_unanimous v i]
  exact others_decide n three v (votes i)

/-- The median of three numbers. -/
def median3 (a b c : ℤ) : ℤ := max (min a b) (min (max a b) c)

/-- The median of three numbers of which the last two are equal is their common value. -/
theorem median3_first (x v : ℤ) : median3 x v v = v := by
  show max (min x v) (min (max x v) v) = v
  rcases le_total x v with below | above
  · rw [min_eq_left below, max_eq_right below, min_self, max_eq_right below]
  · rw [min_eq_right above, max_eq_left above, min_eq_right above, max_self]

/-- The median of three numbers of which the first and the last are equal is their common value. -/
theorem median3_second (x v : ℤ) : median3 v x v = v := by
  show max (min v x) (min (max v x) v) = v
  rcases le_total x v with below | above
  · rw [min_eq_right below, max_eq_left below, min_self, max_eq_right below]
  · rw [min_eq_left above, max_eq_right above, min_eq_right above, max_self]

/-- The median of three numbers of which the first two are equal is their common value. -/
theorem median3_third (x v : ℤ) : median3 v v x = v := by
  show max (min v v) (min (max v v) x) = v
  rw [min_self, max_self]
  rcases le_total x v with below | above
  · rw [min_eq_right below, max_eq_left below]
  · rw [min_eq_left above, max_self]

/-- The median rule for three voters reporting numbers. -/
def medianRule : (Fin 3 → ℤ) → ℤ :=
  fun reports => median3 (reports 0) (reports 1) (reports 2)

/-- One voter in three cannot move a median on which the other two agree. -/
theorem median_robust : Robust medianRule := by
  intro reports i v others
  show median3 (reports 0) (reports 1) (reports 2) = v
  have zeroOne : (0 : Fin 3) ≠ 1 := by decide
  have zeroTwo : (0 : Fin 3) ≠ 2 := by decide
  have oneZero : (1 : Fin 3) ≠ 0 := by decide
  have oneTwo : (1 : Fin 3) ≠ 2 := by decide
  have twoZero : (2 : Fin 3) ≠ 0 := by decide
  have twoOne : (2 : Fin 3) ≠ 1 := by decide
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · rw [others 1 oneZero, others 2 twoZero]
    exact median3_first (reports 0) v
  · rw [others 0 zeroOne, others 2 twoOne]
    exact median3_second (reports 1) v
  · rw [others 0 zeroTwo, others 1 oneTwo]
    exact median3_third (reports 2) v

/-- A reward for every report within `band` of the result. -/
def nearReward (agg : (Fin n → ℤ) → ℤ) (band : ℤ) : (Fin n → ℤ) → Fin n → Bool :=
  fun reports i => decide (|reports i - agg reports| ≤ band)

/-- Under any aggregation rule and any nonnegative band, a report that matches the result is
rewarded by the rule that rewards every report within the band. -/
theorem near_covers (agg : (Fin n → ℤ) → ℤ) (band : ℤ) (nonneg : 0 ≤ band)
    (p : Fin n → ℤ) (j : Fin n) (matched : p j = agg p) : nearReward agg band p j = true := by
  have close : |p j - agg p| ≤ band := by
    rw [matched, sub_self, abs_zero]
    exact nonneg
  exact decide_eq_true close

/-- A reward for nearby reports lets any bribe move a voter. Against others
that all report a value within the band of the target, a voter that reports
the target keeps its reward and collects the bribe. -/
theorem near_dissent_paid (o : Offer ℤ) (agg : (Fin n → ℤ) → ℤ) (band : ℤ)
    (penalty : (Fin n → ℤ) → ℝ) (robust : Robust agg) (reports : Fin n → ℤ) (i : Fin n)
    (v : ℤ) (others : ∀ j, j ≠ i → reports j = v) (own : reports i = o.target)
    (off : v ≠ o.target) (close : |o.target - v| ≤ band) :
    rulePay o agg (nearReward agg band) penalty reports i = o.reward + o.bribe := by
  have outcome : agg reports = v := robust reports i v others
  have within : |reports i - agg reports| ≤ band := by
    rw [own, outcome]
    exact close
  have paid : nearReward agg band reports i = true := decide_eq_true within
  exact rule_rewarded_dissent o agg (nearReward agg band) penalty reports i own
    (fun same => off (outcome.symm.trans same)) paid

/-- A rule that needs at least `k` votes for yes. -/
def atLeast (k : ℕ) : (Fin n → Bool) → Bool := fun votes => decide (k ≤ yesCount votes)

/-- With `k` votes needed for yes, a briber that wants yes pays at most `k - 1`
voters if it fails. -/
theorem threshold_budget_yes (o : Offer Bool) (k : ℕ) (votes : Fin n → Bool)
    (wantsYes : o.target = true) :
    ruleCost o (atLeast k) votes ≤ ((k - 1 : ℕ) : ℝ) * o.bribe := by
  by_cases success : atLeast k votes = o.target
  · rw [rule_cost_zero o (atLeast k) votes success]
    exact mul_nonneg (Nat.cast_nonneg _) o.bribe_nonneg
  · have short : ¬ k ≤ yesCount votes := by
      intro enough
      have yes : atLeast k votes = true := decide_eq_true enough
      exact success (yes.trans wantsYes.symm)
    have counted : (Finset.univ.filter (fun i => votes i = o.target)).card =
        yesCount votes := by
      rw [wantsYes]
      rfl
    have few : (Finset.univ.filter (fun i => votes i = o.target)).card ≤ k - 1 := by
      rw [counted]
      omega
    have cast : ((Finset.univ.filter (fun i => votes i = o.target)).card : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr few
    rw [rule_cost_failed o (atLeast k) votes success]
    exact mul_le_mul_of_nonneg_right cast o.bribe_nonneg

/-- With `k` votes needed for yes, a briber that wants no pays at most `n - k`
voters if it fails. -/
theorem threshold_budget_no (o : Offer Bool) (k : ℕ) (votes : Fin n → Bool)
    (wantsNo : o.target = false) :
    ruleCost o (atLeast k) votes ≤ ((n - k : ℕ) : ℝ) * o.bribe := by
  by_cases success : atLeast k votes = o.target
  · rw [rule_cost_zero o (atLeast k) votes success]
    exact mul_nonneg (Nat.cast_nonneg _) o.bribe_nonneg
  · have enough : k ≤ yesCount votes := by
      by_contra short
      have no : atLeast k votes = false := decide_eq_false short
      exact success (no.trans wantsNo.symm)
    have total : yesCount votes +
        (Finset.univ.filter (fun i : Fin n => votes i = false)).card = n := by
      have parts := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun i => votes i = true)
      have same : Finset.univ.filter (fun i : Fin n => ¬ votes i = true) =
          Finset.univ.filter (fun i : Fin n => votes i = false) :=
        Finset.filter_congr (fun i _ => by cases votes i <;> decide)
      rw [same, Finset.card_univ, Fintype.card_fin] at parts
      exact parts
    have few : (Finset.univ.filter (fun i => votes i = o.target)).card ≤ n - k := by
      rw [wantsNo]
      omega
    have cast : ((Finset.univ.filter (fun i => votes i = o.target)).card : ℝ) ≤
        ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr few
    rw [rule_cost_failed o (atLeast k) votes success]
    exact mul_le_mul_of_nonneg_right cast o.bribe_nonneg

end Dovetail.Mechanisms.SchellingOracle
