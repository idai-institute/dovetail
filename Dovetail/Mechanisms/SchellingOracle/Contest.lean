import Dovetail.Mechanisms.SchellingOracle.Caring

/-! A counter-bribe, and the briber's own account.

A defender answers the briber in kind: it promises a counter-bribe to every
voter that votes against the target if the result is the target.

* A counter-bribe of at most the reward plus the stake changes nothing: the
  target is still at least as good as any vote once the bribe is at least the
  reward plus the stake.
* With both promises above the reward plus the stake and at least three voters,
  neither unanimous vote is an equilibrium. A voter leaves a unanimous vote
  against the target to collect the bribe, and a unanimous vote for the target
  to collect the counter-bribe.
* A voter whose vote decides earns the reward either way, whatever the two
  promises. A voter against the target, where the target wins whatever it does,
  loses the stake and collects the counter-bribe. So a vote that the target
  wins by the smallest margin is one that no voter gains by leaving: those for
  the target decide and are indifferent, and those against it are paid at least
  the reward. The same holds with the sides exchanged.
* At most one side pays. The briber pays nothing when the result is the target
  and the defender nothing when it is not. The loser pays every voter that
  voted its way. The defence works only by turning a free attack into a contest
  that one of the two pays for.

The briber's account is the gain it takes from the result less what it pays.

* When the result is the target it keeps the whole gain. When every voter votes
  for the target that is the case, so any gain at all makes the promise worth
  making.
* Whatever the votes it loses at most the bribe for half the voters.

The literature on contests between two bribers was not read; these statements
are derived here. Who moves first, and promises that depend on the other
side's promise, are not modelled. -/
noncomputable section
namespace Dovetail.Mechanisms.SchellingOracle
open scoped BigOperators

/-- A voter's payoff when a defender has promised `counter` to every voter
against the target if the result is the target. -/
def contestPay (s : Setting) (counter : ℝ) (n others : ℕ) (x : Bool) : ℝ :=
  pay s n others x +
    (if x ≠ s.target ∧ result n (ballots others x) = s.target then counter else 0)

/-- A vote for the target is never paid the counter-bribe. -/
theorem contest_target (s : Setting) (counter : ℝ) (n others : ℕ) :
    contestPay s counter n others s.target = pay s n others s.target := by
  have quiet : (if s.target ≠ s.target ∧ result n (ballots others s.target) = s.target
      then counter else 0) = 0 := ite_eq_right (fun c => c.1 rfl)
  show pay s n others s.target +
    (if s.target ≠ s.target ∧ result n (ballots others s.target) = s.target
      then counter else 0) = pay s n others s.target
  rw [quiet, add_zero]

/-- With a counter-bribe of at most the reward plus the stake, a vote against
the target earns no more than the reward. -/
theorem contest_against_le (s : Setting) (counter : ℝ) (n others : ℕ) (x : Bool)
    (against : x ≠ s.target) (small : counter ≤ s.reward + s.stake) :
    contestPay s counter n others x ≤ s.reward := by
  show pay s n others x +
    (if x ≠ s.target ∧ result n (ballots others x) = s.target then counter else 0) ≤ s.reward
  by_cases matched : x = result n (ballots others x)
  · have quiet : (if x ≠ s.target ∧ result n (ballots others x) = s.target
        then counter else 0) = 0 := ite_eq_right (fun c => against (matched.trans c.2))
    have earned := pay_matched s n others x matched
    rw [quiet, add_zero]
    exact le_of_eq earned
  · have value : (if x = s.target then s.bribe else 0) = 0 := ite_eq_right against
    have earned : pay s n others x = -s.stake := by
      rw [pay_unmatched s n others x matched, value, add_zero]
    rw [earned]
    by_cases due : x ≠ s.target ∧ result n (ballots others x) = s.target
    · have paid : (if x ≠ s.target ∧ result n (ballots others x) = s.target
          then counter else 0) = counter := ite_eq_left due
      rw [paid]
      linarith
    · have quiet : (if x ≠ s.target ∧ result n (ballots others x) = s.target
          then counter else 0) = 0 := ite_eq_right due
      rw [quiet]
      linarith [s.stake_nonneg, s.reward_nonneg]

/-- A small counter-bribe does not help. If it is at most the reward plus the
stake and the bribe is at least that, the target is still at least as good as
any vote, whatever the others do. -/
theorem contest_target_dominant (s : Setting) (counter : ℝ) (n others : ℕ) (x : Bool)
    (large : s.reward + s.stake ≤ s.bribe) (small : counter ≤ s.reward + s.stake) :
    contestPay s counter n others x ≤ contestPay s counter n others s.target := by
  by_cases same : x = s.target
  · rw [same]
  · have upper := contest_against_le s counter n others x same small
    have lower := reward_le_pay_target s n others large
    have top := contest_target s counter n others
    linarith

/-- When all vote alike, each earns the reward, counter-bribe or not. -/
theorem contest_unanimous (s : Setting) (counter : ℝ) (n : ℕ) (pos : 1 ≤ n) (v : Bool) :
    contestPay s counter n (if v = true then n - 1 else 0) v = s.reward := by
  have matched := unanimous_result n pos v
  have quiet : (if v ≠ s.target ∧
      result n (ballots (if v = true then n - 1 else 0) v) = s.target
      then counter else 0) = 0 := ite_eq_right (fun c => c.1 (matched.trans c.2))
  have earned := unanimous_pay s n pos v
  show pay s n (if v = true then n - 1 else 0) v +
    (if v ≠ s.target ∧ result n (ballots (if v = true then n - 1 else 0) v) = s.target
      then counter else 0) = s.reward
  rw [quiet, add_zero]
  exact earned

/-- With at least three voters, a voter that leaves a unanimous vote for the
target loses the stake and collects the counter-bribe. -/
theorem contest_leave_target (s : Setting) (counter : ℝ) (n : ℕ) (three : 3 ≤ n) :
    contestPay s counter n (if s.target = true then n - 1 else 0) (!s.target) =
      -s.stake + counter := by
  have differ := flip_ne s.target
  have stays := others_decide n three s.target (!s.target)
  have value : (if (!s.target) = s.target then s.bribe else 0) = 0 := ite_eq_right differ
  have earned : pay s n (if s.target = true then n - 1 else 0) (!s.target) = -s.stake := by
    rw [pay_unmatched s n (if s.target = true then n - 1 else 0) (!s.target)
      (fun same => differ (same.trans stays)), value, add_zero]
  have due : (!s.target) ≠ s.target ∧
      result n (ballots (if s.target = true then n - 1 else 0) (!s.target)) = s.target :=
    ⟨differ, stays⟩
  have paid : (if (!s.target) ≠ s.target ∧
      result n (ballots (if s.target = true then n - 1 else 0) (!s.target)) = s.target
      then counter else 0) = counter := ite_eq_left due
  show pay s n (if s.target = true then n - 1 else 0) (!s.target) +
    (if (!s.target) ≠ s.target ∧
      result n (ballots (if s.target = true then n - 1 else 0) (!s.target)) = s.target
      then counter else 0) = -s.stake + counter
  rw [earned, paid]

/-- With a bribe above the reward plus the stake and at least three voters, a
unanimous vote against the target is not an equilibrium, counter-bribe or not. -/
theorem contest_attack_breaks (s : Setting) (counter : ℝ) (n : ℕ) (three : 3 ≤ n)
    (strict : s.reward + s.stake < s.bribe) :
    contestPay s counter n (if (!s.target) = true then n - 1 else 0) (!s.target) <
      contestPay s counter n (if (!s.target) = true then n - 1 else 0) s.target := by
  have one : 1 ≤ n := by omega
  have agreed := contest_unanimous s counter n one (!s.target)
  have top := contest_target s counter n (if (!s.target) = true then n - 1 else 0)
  have switched := switch_pay s n three
  linarith

/-- With a counter-bribe above the reward plus the stake and at least three
voters, a unanimous vote for the target is not an equilibrium either. -/
theorem contest_defence_breaks (s : Setting) (counter : ℝ) (n : ℕ) (three : 3 ≤ n)
    (strict : s.reward + s.stake < counter) :
    contestPay s counter n (if s.target = true then n - 1 else 0) s.target <
      contestPay s counter n (if s.target = true then n - 1 else 0) (!s.target) := by
  have one : 1 ≤ n := by omega
  have agreed := contest_unanimous s counter n one s.target
  have switched := contest_leave_target s counter n three
  linarith

/-- A voter whose vote decides earns the reward either way, whatever the two
promises. -/
theorem contest_pivotal (s : Setting) (counter : ℝ) (n others : ℕ)
    (pivotal : Pivotal n others) (x : Bool) : contestPay s counter n others x = s.reward := by
  have own := pivotal_own n others pivotal x
  have quiet : (if x ≠ s.target ∧ result n (ballots others x) = s.target
      then counter else 0) = 0 := ite_eq_right (fun c => c.1 (own.symm.trans c.2))
  have earned := pay_matched s n others x own.symm
  show pay s n others x +
    (if x ≠ s.target ∧ result n (ballots others x) = s.target then counter else 0) = s.reward
  rw [quiet, add_zero]
  exact earned

/-- Where the target wins whatever the voter does, a vote for it earns the reward. -/
theorem contest_winning_for (s : Setting) (counter : ℝ) (n others : ℕ)
    (wins : ∀ x, result n (ballots others x) = s.target) :
    contestPay s counter n others s.target = s.reward := by
  have top := contest_target s counter n others
  have earned := pay_matched s n others s.target (wins s.target).symm
  linarith

/-- Where the target wins whatever the voter does, a vote against it loses the
stake and collects the counter-bribe. -/
theorem contest_winning_against (s : Setting) (counter : ℝ) (n others : ℕ)
    (wins : ∀ x, result n (ballots others x) = s.target) :
    contestPay s counter n others (!s.target) = -s.stake + counter := by
  have differ := flip_ne s.target
  have value : (if (!s.target) = s.target then s.bribe else 0) = 0 := ite_eq_right differ
  have earned : pay s n others (!s.target) = -s.stake := by
    rw [pay_unmatched s n others (!s.target)
      (fun same => differ (same.trans (wins (!s.target)))), value, add_zero]
  have due : (!s.target) ≠ s.target ∧ result n (ballots others (!s.target)) = s.target :=
    ⟨differ, wins (!s.target)⟩
  have paid : (if (!s.target) ≠ s.target ∧ result n (ballots others (!s.target)) = s.target
      then counter else 0) = counter := ite_eq_left due
  show pay s n others (!s.target) +
    (if (!s.target) ≠ s.target ∧ result n (ballots others (!s.target)) = s.target
      then counter else 0) = -s.stake + counter
  rw [earned, paid]

variable {n : ℕ}

/-- What the defender pays: the counter-bribe to each voter against the target,
if the result is the target. -/
def defenceCost (s : Setting) (counter : ℝ) (votes : Fin n → Bool) : ℝ :=
  ∑ i, (if votes i ≠ s.target ∧ result n (yesCount votes) = s.target then counter else 0)

/-- The defence is free when it succeeds. -/
theorem defence_cost_zero (s : Setting) (counter : ℝ) (votes : Fin n → Bool)
    (held : result n (yesCount votes) ≠ s.target) : defenceCost s counter votes = 0 :=
  Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun c => held c.2))

/-- At most one side pays: whatever the votes, the briber or the defender pays
nothing. -/
theorem one_side_pays (s : Setting) (counter : ℝ) (votes : Fin n → Bool) :
    cost s votes = 0 ∨ defenceCost s counter votes = 0 := by
  by_cases success : result n (yesCount votes) = s.target
  · exact Or.inl (cost_zero s votes success)
  · exact Or.inr (defence_cost_zero s counter votes success)

/-- When the result is the target, the defender pays every voter that voted
against it. -/
theorem defence_cost_lost (s : Setting) (counter : ℝ) (votes : Fin n → Bool)
    (lost : result n (yesCount votes) = s.target) :
    defenceCost s counter votes =
      ((Finset.univ.filter (fun i => votes i ≠ s.target)).card : ℝ) * counter := by
  have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if votes i ≠ s.target ∧ result n (yesCount votes) = s.target then counter else 0) =
        (if votes i ≠ s.target then counter else 0) := by
    intro i _
    by_cases against : votes i ≠ s.target
    · have due : votes i ≠ s.target ∧ result n (yesCount votes) = s.target := ⟨against, lost⟩
      have paid : (if votes i ≠ s.target ∧ result n (yesCount votes) = s.target
          then counter else 0) = counter := ite_eq_left due
      have plain : (if votes i ≠ s.target then counter else 0) = counter :=
        ite_eq_left against
      exact paid.trans plain.symm
    · have paid : (if votes i ≠ s.target ∧ result n (yesCount votes) = s.target
          then counter else 0) = 0 := ite_eq_right (fun c => against c.1)
      have plain : (if votes i ≠ s.target then counter else 0) = 0 :=
        ite_eq_right against
      exact paid.trans plain.symm
  have moved := (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
    (fun i => votes i ≠ s.target) (fun _ => counter)).symm
  show ∑ i, (if votes i ≠ s.target ∧ result n (yesCount votes) = s.target
    then counter else 0) = _
  rw [Finset.sum_congr rfl each, moved, Finset.sum_const, nsmul_eq_mul]

/-- The briber's account: the gain it takes from the result being the target,
less what it pays. -/
def briberNet (s : Setting) (gain : ℝ) (votes : Fin n → Bool) : ℝ :=
  (if result n (yesCount votes) = s.target then gain else 0) - cost s votes

/-- When the result is the target the briber keeps the whole gain. -/
theorem briber_success (s : Setting) (gain : ℝ) (votes : Fin n → Bool)
    (success : result n (yesCount votes) = s.target) : briberNet s gain votes = gain := by
  have won : (if result n (yesCount votes) = s.target then gain else 0) = gain :=
    ite_eq_left success
  have free := cost_zero s votes success
  show (if result n (yesCount votes) = s.target then gain else 0) - cost s votes = gain
  rw [won, free, sub_zero]

/-- When every voter votes for the target, the result is the target. -/
theorem all_target_result (s : Setting) (pos : 1 ≤ n) :
    result n (yesCount (fun _ : Fin n => s.target)) = s.target := by
  have i : Fin n := ⟨0, by omega⟩
  have split := yes_split (fun _ : Fin n => s.target) i
  have rest := others_unanimous (n := n) s.target i
  have agreed := unanimous_result n pos s.target
  have count : yesCount (fun _ : Fin n => s.target) =
      ballots (if s.target = true then n - 1 else 0) s.target := by
    rw [← rest]
    exact split
  rw [count]
  exact agreed.symm

/-- Any gain at all makes the promise worth making: when every voter votes for
the target, as each does at least as well by doing, the briber keeps the whole
gain and pays nothing. -/
theorem briber_all_target (s : Setting) (gain : ℝ) (pos : 1 ≤ n) :
    briberNet s gain (fun _ : Fin n => s.target) = gain :=
  briber_success s gain (fun _ : Fin n => s.target) (all_target_result s pos)

/-- Whatever the votes, the briber loses at most the bribe for half the voters. -/
theorem briber_floor (s : Setting) (gain : ℝ) (votes : Fin n → Bool) (nonneg : 0 ≤ gain) :
    -((n : ℝ) / 2 * s.bribe) ≤ briberNet s gain votes := by
  have spent := cost_le s votes
  have got : 0 ≤ (if result n (yesCount votes) = s.target then gain else 0) := by
    by_cases success : result n (yesCount votes) = s.target
    · have won : (if result n (yesCount votes) = s.target then gain else 0) = gain :=
        ite_eq_left success
      exact nonneg.trans (le_of_eq won.symm)
    · have nothing : (if result n (yesCount votes) = s.target then gain else 0) = 0 :=
        ite_eq_right success
      exact le_of_eq nothing.symm
  show -((n : ℝ) / 2 * s.bribe) ≤
    (if result n (yesCount votes) = s.target then gain else 0) - cost s votes
  linarith

end Dovetail.Mechanisms.SchellingOracle
