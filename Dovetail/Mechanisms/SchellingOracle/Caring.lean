import Dovetail.Mechanisms.SchellingOracle.Rules

/-! Voters who care about the result.

In `Payoff` a voter's payoff does not mention the true answer. Here each voter
also receives a value when the result is the true answer. The value enters the
comparison of two votes only when the voter's own vote decides the result.

* Every count of the others' votes is of one of two kinds: the voter's vote
  decides the result, or the result is the same whatever the voter does. With
  `n` voters the count `n / 2` is of the first kind.
* When its vote decides, a voter earns the reward either way and the value only
  for the true answer. So for any positive value, and for any bribe however
  large, a vote for a false target is strictly worse there than the truth.
  Lying is no longer dominant.
* When its vote does not decide, the value is received or not whatever the
  voter does, and the comparison of `Payoff` stands: the target is at least as
  good once the bribe is at least the reward plus the stake. Voting for the
  target instead of against it gains the reward plus the stake where the target
  wins, and the bribe less the reward and the stake where it loses.
* With at least three voters no vote decides against others that agree. So
  agreement on either answer is still an equilibrium below the threshold, and a
  voter still gains by leaving a unanimous truthful vote for the target above
  it, however much every voter cares.

So caring removes the dominance and nothing else. Whether a voter that cares
follows the bribe depends on how likely it thinks it is that its vote decides;
that belief is not modelled here. -/
noncomputable section
namespace Dovetail.Mechanisms.SchellingOracle

/-- A voter's payoff when it also receives `value` if the result is the true answer. -/
def carePay (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ) (x : Bool) : ℝ :=
  pay s n others x + (if result n (ballots others x) = truth then value else 0)

/-- The voter's own vote decides the result. -/
def Pivotal (n others : ℕ) : Prop :=
  result n (ballots others true) = true ∧ result n (ballots others false) = false

/-- The result is the same whatever the voter does. -/
def Decided (n others : ℕ) : Prop :=
  result n (ballots others true) = result n (ballots others false)

/-- Every count of the others' votes is of one of the two kinds. -/
theorem pivotal_or_decided (n others : ℕ) : Pivotal n others ∨ Decided n others := by
  cases low : result n (ballots others false) with
  | true =>
    have many : n < 2 * (others + 0) := of_decide_eq_true low
    have high : result n (ballots others true) = true := decide_eq_true (by
      show n < 2 * (others + 1)
      omega)
    have same : result n (ballots others true) = result n (ballots others false) :=
      high.trans low.symm
    exact Or.inr same
  | false =>
    cases high : result n (ballots others true) with
    | true =>
      have both : result n (ballots others true) = true ∧
          result n (ballots others false) = false := ⟨high, low⟩
      exact Or.inl both
    | false =>
      have same : result n (ballots others true) = result n (ballots others false) :=
        high.trans low.symm
      exact Or.inr same

/-- A vote can decide: with `n` voters it does when `n / 2` of the others vote yes. -/
theorem pivotal_half (n : ℕ) : Pivotal n (n / 2) := by
  have high : result n (ballots (n / 2) true) = true := decide_eq_true (by
    show n < 2 * (n / 2 + 1)
    omega)
  have low : result n (ballots (n / 2) false) = false := decide_eq_false (by
    show ¬ n < 2 * (n / 2 + 0)
    omega)
  show result n (ballots (n / 2) true) = true ∧ result n (ballots (n / 2) false) = false
  exact ⟨high, low⟩

/-- When a vote decides, the result is that vote. -/
theorem pivotal_own (n others : ℕ) (pivotal : Pivotal n others) (x : Bool) :
    result n (ballots others x) = x := by
  have both : result n (ballots others true) = true ∧
      result n (ballots others false) = false := pivotal
  cases x with
  | false => exact both.2
  | true => exact both.1

/-- When its vote decides, a voter earns the reward either way and the value
only for the true answer. -/
theorem care_pivotal (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ)
    (pivotal : Pivotal n others) (x : Bool) :
    carePay s value truth n others x = s.reward + (if x = truth then value else 0) := by
  have own := pivotal_own n others pivotal x
  show pay s n others x + (if result n (ballots others x) = truth then value else 0) =
    s.reward + (if x = truth then value else 0)
  rw [pay_matched s n others x own.symm, own]

/-- Lying is no longer dominant. For a voter with any positive value for the
truth whose vote decides, a vote for a false target is strictly worse than the
truth, whatever the bribe. -/
theorem care_truth_better (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ)
    (pivotal : Pivotal n others) (positive : 0 < value) (lie : s.target ≠ truth) :
    carePay s value truth n others s.target < carePay s value truth n others truth := by
  have off : (if s.target = truth then value else 0) = 0 := ite_eq_right lie
  have on : (if truth = truth then value else 0) = value := ite_eq_left rfl
  rw [care_pivotal s value truth n others pivotal s.target,
    care_pivotal s value truth n others pivotal truth, off, on]
  linarith

/-- When its vote does not decide, the value makes no difference between a
voter's two votes. -/
theorem care_decided (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ)
    (decided : Decided n others) (x y : Bool) :
    carePay s value truth n others x - carePay s value truth n others y =
      pay s n others x - pay s n others y := by
  have both : result n (ballots others true) = result n (ballots others false) := decided
  have same : result n (ballots others x) = result n (ballots others y) := by
    cases x with
    | false =>
      cases y with
      | false => rfl
      | true => exact both.symm
    | true =>
      cases y with
      | false => exact both
      | true => rfl
  show (pay s n others x + (if result n (ballots others x) = truth then value else 0)) -
    (pay s n others y + (if result n (ballots others y) = truth then value else 0)) =
    pay s n others x - pay s n others y
  rw [same]
  ring

/-- When its vote does not decide, the target is still at least as good as any
vote once the bribe is at least the reward plus the stake. -/
theorem care_target_decided (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ)
    (decided : Decided n others) (large : s.reward + s.stake ≤ s.bribe) (x : Bool) :
    carePay s value truth n others x ≤ carePay s value truth n others s.target := by
  have gap := care_decided s value truth n others decided x s.target
  have base := target_dominant s n others x large
  linarith

/-- Where the target wins whatever the voter does, voting for it instead of
against it gains the reward plus the stake. -/
theorem care_gap_winning (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ)
    (wins : ∀ x, result n (ballots others x) = s.target) :
    carePay s value truth n others s.target - carePay s value truth n others (!s.target) =
      s.reward + s.stake := by
  have decided : Decided n others := (wins true).trans (wins false).symm
  have gap := care_decided s value truth n others decided s.target (!s.target)
  have differ := flip_ne s.target
  have won : pay s n others s.target = s.reward :=
    pay_matched s n others s.target (wins s.target).symm
  have value0 : (if (!s.target) = s.target then s.bribe else 0) = 0 := ite_eq_right differ
  have lost : pay s n others (!s.target) = -s.stake := by
    rw [pay_unmatched s n others (!s.target)
      (fun same => differ (same.trans (wins (!s.target)))), value0, add_zero]
  linarith

/-- Where the target loses whatever the voter does, voting for it instead of
against it gains the bribe less the reward and the stake. -/
theorem care_gap_losing (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ)
    (loses : ∀ x, result n (ballots others x) = !s.target) :
    carePay s value truth n others s.target - carePay s value truth n others (!s.target) =
      s.bribe - s.stake - s.reward := by
  have decided : Decided n others := (loses true).trans (loses false).symm
  have gap := care_decided s value truth n others decided s.target (!s.target)
  have differ := flip_ne s.target
  have bribed : (if s.target = s.target then s.bribe else 0) = s.bribe := ite_eq_left rfl
  have lost : pay s n others s.target = -s.stake + s.bribe := by
    rw [pay_unmatched s n others s.target
      (fun same => differ (same.trans (loses s.target)).symm), bribed]
  have won : pay s n others (!s.target) = s.reward :=
    pay_matched s n others (!s.target) (loses (!s.target)).symm
  linarith

/-- With at least three voters, against others that all vote `v` a voter
receives the value exactly when `v` is the truth, whatever it votes. -/
theorem care_agreement (s : Setting) (value : ℝ) (truth : Bool) (n : ℕ) (three : 3 ≤ n)
    (v x : Bool) :
    carePay s value truth n (if v = true then n - 1 else 0) x =
      pay s n (if v = true then n - 1 else 0) x + (if v = truth then value else 0) := by
  show pay s n (if v = true then n - 1 else 0) x +
    (if result n (ballots (if v = true then n - 1 else 0) x) = truth then value else 0) =
    pay s n (if v = true then n - 1 else 0) x + (if v = truth then value else 0)
  rw [others_decide n three v x]

/-- However much the voters care, agreement is still an equilibrium outcome,
true or not: below the threshold no vote does better against others that agree. -/
theorem care_agreement_stable (s : Setting) (value : ℝ) (truth : Bool) (n : ℕ)
    (three : 3 ≤ n) (small : s.bribe ≤ s.reward + s.stake) (v x : Bool) :
    carePay s value truth n (if v = true then n - 1 else 0) x ≤
      carePay s value truth n (if v = true then n - 1 else 0) v := by
  have one : 1 ≤ n := by omega
  have bound := pay_le_reward s n (if v = true then n - 1 else 0) x small
  have agreed := unanimous_pay s n one v
  have mine := care_agreement s value truth n three v x
  have theirs := care_agreement s value truth n three v v
  linarith

/-- However much the voters care, above the threshold a voter gains by leaving
a unanimous vote against the target, even when that vote is the truth. -/
theorem care_switch_gain (s : Setting) (value : ℝ) (truth : Bool) (n : ℕ) (three : 3 ≤ n)
    (strict : s.reward + s.stake < s.bribe) :
    carePay s value truth n (if (!s.target) = true then n - 1 else 0) (!s.target) <
      carePay s value truth n (if (!s.target) = true then n - 1 else 0) s.target := by
  have one : 1 ≤ n := by omega
  have agreed := unanimous_pay s n one (!s.target)
  have switched := switch_pay s n three
  have mine := care_agreement s value truth n three (!s.target) (!s.target)
  have theirs := care_agreement s value truth n three (!s.target) s.target
  linarith

end Dovetail.Mechanisms.SchellingOracle
