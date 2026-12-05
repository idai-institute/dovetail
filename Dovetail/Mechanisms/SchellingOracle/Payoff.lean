import Dovetail.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! A Schelling-point oracle and the bribe that takes it over.

There are `n` voters and a yes-or-no question. All vote at once. The result is
yes if strictly more than half vote yes, and no otherwise. A voter whose vote
matches the result receives a reward; one whose vote does not match loses a
stake. An outside party wants a particular result, the target, and has promised
a bribe to every voter who votes for the target if the result is not the target.

Nothing in the payoffs refers to the true answer. A voter's payoff depends on
the others only through how many of them vote yes.

* A vote that matches the result earns exactly the reward, bribe or no bribe.
* If the bribe is at most the reward plus the stake, no vote earns more than the
  reward. Every voter voting yes earns each of them the reward, and so does every
  voter voting no, so both are equilibria and the payoffs do not tell them apart.
* If the bribe is at least the reward plus the stake, voting for the target is
  at least as good as voting against it, whatever the others do.
* If the bribe is strictly more than the reward plus the stake and there are at
  least three voters, a voter who switches to the target while all the others
  vote against it gains.
* When the result is the target the briber pays nothing. Whatever the votes, it
  pays at most half the voters.

With no stake and a bribe just above the reward this is the attack described by
Buterin and attributed to Andrew Miller. A voter whose own vote decides the
result earns the reward either way, which is why the dominance is not strict
and why the fourth statement needs three voters. -/
noncomputable section
namespace Dovetail.Mechanisms.SchellingOracle
open scoped BigOperators

/-- The reward for matching the result, the stake lost otherwise, the result the
briber wants, and the bribe it has promised. -/
structure Setting where
  reward : ℝ
  stake : ℝ
  target : Bool
  bribe : ℝ
  reward_nonneg : 0 ≤ reward
  stake_nonneg : 0 ≤ stake
  bribe_nonneg : 0 ≤ bribe

/-- The result among `n` voters: yes only with strictly more than half. -/
def result (n yes : ℕ) : Bool := decide (n < 2 * yes)

/-- The number of yes votes, from the others' and one's own. -/
def ballots (others : ℕ) (x : Bool) : ℕ := others + (if x = true then 1 else 0)

/-- A voter's payoff, given how many of the others vote yes and its own vote. -/
def pay (s : Setting) (n others : ℕ) (x : Bool) : ℝ :=
  (if x = result n (ballots others x) then s.reward else -s.stake) +
    (if x = s.target ∧ result n (ballots others x) ≠ s.target then s.bribe else 0)

/-- A vote that matches the result earns exactly the reward. -/
theorem pay_matched (s : Setting) (n others : ℕ) (x : Bool)
    (matched : x = result n (ballots others x)) : pay s n others x = s.reward := by
  have first : (if x = result n (ballots others x) then s.reward else -s.stake) = s.reward :=
    ite_eq_left matched
  have unpaid : (if x = s.target ∧ result n (ballots others x) ≠ s.target
      then s.bribe else 0) = 0 :=
    ite_eq_right (fun c => c.2 (matched.symm.trans c.1))
  show (if x = result n (ballots others x) then s.reward else -s.stake) +
    (if x = s.target ∧ result n (ballots others x) ≠ s.target then s.bribe else 0) = s.reward
  rw [first, unpaid, add_zero]

/-- A vote that does not match the result loses the stake, and earns the bribe
if it was for the target. -/
theorem pay_unmatched (s : Setting) (n others : ℕ) (x : Bool)
    (unmatched : x ≠ result n (ballots others x)) :
    pay s n others x = -s.stake + (if x = s.target then s.bribe else 0) := by
  have first : (if x = result n (ballots others x) then s.reward else -s.stake) = -s.stake :=
    ite_eq_right unmatched
  have second : (if x = s.target ∧ result n (ballots others x) ≠ s.target
      then s.bribe else 0) = (if x = s.target then s.bribe else 0) := by
    by_cases isTarget : x = s.target
    · have due : x = s.target ∧ result n (ballots others x) ≠ s.target :=
        ⟨isTarget, fun same => unmatched (isTarget.trans same.symm)⟩
      have left : (if x = s.target ∧ result n (ballots others x) ≠ s.target
          then s.bribe else 0) = s.bribe := ite_eq_left due
      have right : (if x = s.target then s.bribe else 0) = s.bribe := ite_eq_left isTarget
      exact left.trans right.symm
    · have left : (if x = s.target ∧ result n (ballots others x) ≠ s.target
          then s.bribe else 0) = 0 := ite_eq_right (fun c => isTarget c.1)
      have right : (if x = s.target then s.bribe else 0) = 0 := ite_eq_right isTarget
      exact left.trans right.symm
  show (if x = result n (ballots others x) then s.reward else -s.stake) +
    (if x = s.target ∧ result n (ballots others x) ≠ s.target then s.bribe else 0) =
    -s.stake + (if x = s.target then s.bribe else 0)
  rw [first, second]

/-- If the bribe is at most the reward plus the stake, no vote earns more than
the reward. -/
theorem pay_le_reward (s : Setting) (n others : ℕ) (x : Bool)
    (small : s.bribe ≤ s.reward + s.stake) : pay s n others x ≤ s.reward := by
  by_cases matched : x = result n (ballots others x)
  · exact le_of_eq (pay_matched s n others x matched)
  · rw [pay_unmatched s n others x matched]
    by_cases isTarget : x = s.target
    · have value : (if x = s.target then s.bribe else 0) = s.bribe := ite_eq_left isTarget
      rw [value]
      linarith
    · have value : (if x = s.target then s.bribe else 0) = 0 := ite_eq_right isTarget
      rw [value]
      linarith [s.stake_nonneg, s.reward_nonneg]

/-- A vote against the target never earns more than the reward. -/
theorem pay_le_reward_of_ne (s : Setting) (n others : ℕ) (x : Bool) (against : x ≠ s.target) :
    pay s n others x ≤ s.reward := by
  by_cases matched : x = result n (ballots others x)
  · exact le_of_eq (pay_matched s n others x matched)
  · have value : (if x = s.target then s.bribe else 0) = 0 := ite_eq_right against
    rw [pay_unmatched s n others x matched, value]
    linarith [s.stake_nonneg, s.reward_nonneg]

/-- If the bribe is at least the reward plus the stake, a vote for the target
earns at least the reward. -/
theorem reward_le_pay_target (s : Setting) (n others : ℕ)
    (large : s.reward + s.stake ≤ s.bribe) : s.reward ≤ pay s n others s.target := by
  by_cases matched : s.target = result n (ballots others s.target)
  · exact le_of_eq (pay_matched s n others s.target matched).symm
  · have value : (if s.target = s.target then s.bribe else 0) = s.bribe := ite_eq_left rfl
    rw [pay_unmatched s n others s.target matched, value]
    linarith

/-- Lying becomes dominant. If the bribe is at least the reward plus the stake,
voting for the target is at least as good as any vote, whatever the others do. -/
theorem target_dominant (s : Setting) (n others : ℕ) (x : Bool)
    (large : s.reward + s.stake ≤ s.bribe) : pay s n others x ≤ pay s n others s.target := by
  by_cases same : x = s.target
  · rw [same]
  · exact (pay_le_reward_of_ne s n others x same).trans (reward_le_pay_target s n others large)

/-- When all vote alike, the result is that vote. -/
theorem unanimous_result (n : ℕ) (pos : 1 ≤ n) (v : Bool) :
    v = result n (ballots (if v = true then n - 1 else 0) v) := by
  cases v
  · exact (decide_eq_false (by
      show ¬ n < 2 * (0 + 0)
      omega)).symm
  · exact (decide_eq_true (by
      show n < 2 * (n - 1 + 1)
      omega)).symm

/-- When all vote alike, each earns the reward, whichever way they vote. -/
theorem unanimous_pay (s : Setting) (n : ℕ) (pos : 1 ≤ n) (v : Bool) :
    pay s n (if v = true then n - 1 else 0) v = s.reward :=
  pay_matched s n _ v (unanimous_result n pos v)

/-- With at least three voters, one voter switching to the target does not
change a result that all the others vote against. -/
theorem switch_result (n : ℕ) (three : 3 ≤ n) (t : Bool) :
    t ≠ result n (ballots (if (!t) = true then n - 1 else 0) t) := by
  cases t
  · have yes : result n (ballots (n - 1) false) = true := decide_eq_true (by
      show n < 2 * (n - 1 + 0)
      omega)
    show false ≠ result n (ballots (n - 1) false)
    rw [yes]
    decide
  · have no : result n (ballots 0 true) = false := decide_eq_false (by
      show ¬ n < 2 * (0 + 1)
      omega)
    show true ≠ result n (ballots 0 true)
    rw [no]
    decide

/-- With at least three voters, a voter who switches to the target while all
the others vote against it loses the stake and earns the bribe. -/
theorem switch_pay (s : Setting) (n : ℕ) (three : 3 ≤ n) :
    pay s n (if (!s.target) = true then n - 1 else 0) s.target = -s.stake + s.bribe := by
  have value : (if s.target = s.target then s.bribe else 0) = s.bribe := ite_eq_left rfl
  rw [pay_unmatched s n _ s.target (switch_result n three s.target), value]

variable {n : ℕ}

/-- The number of yes votes. -/
def yesCount (votes : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun j => votes j = true)).card

/-- The number of yes votes among the voters other than `i`. -/
def othersYes (votes : Fin n → Bool) (i : Fin n) : ℕ :=
  ((Finset.univ.erase i).filter (fun j => votes j = true)).card

/-- A voter's payoff from a vote of all the voters. -/
def voterPay (s : Setting) (votes : Fin n → Bool) (i : Fin n) : ℝ :=
  pay s n (othersYes votes i) (votes i)

/-- What the briber pays: the bribe to each voter for the target, if the result
is not the target. -/
def cost (s : Setting) (votes : Fin n → Bool) : ℝ :=
  ∑ i, (if votes i = s.target ∧ result n (yesCount votes) ≠ s.target then s.bribe else 0)

/-- For any voter, the number of yes votes is the number among the other voters plus that voter's
own vote. -/
theorem yes_split (votes : Fin n → Bool) (i : Fin n) :
    yesCount votes = ballots (othersYes votes i) (votes i) := by
  show (Finset.univ.filter (fun j => votes j = true)).card =
    ((Finset.univ.erase i).filter (fun j => votes j = true)).card +
      (if votes i = true then 1 else 0)
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase Finset.univ (fun j => if votes j = true then 1 else 0)
      (Finset.mem_univ i)]
  exact add_comm _ _

/-- What the others do is the same in two votes that differ only in voter `i`. -/
theorem others_agree (votes votes' : Fin n → Bool) (i : Fin n)
    (same : ∀ j, j ≠ i → votes j = votes' j) : othersYes votes i = othersYes votes' i := by
  have equal : (Finset.univ.erase i).filter (fun j => votes j = true) =
      (Finset.univ.erase i).filter (fun j => votes' j = true) :=
    Finset.filter_congr (fun j member => by rw [same j (Finset.ne_of_mem_erase member)])
  show ((Finset.univ.erase i).filter (fun j => votes j = true)).card =
    ((Finset.univ.erase i).filter (fun j => votes' j = true)).card
  rw [equal]

/-- When every voter votes the same way, the yes votes among the others of any voter number all
of them if the vote is yes and none if it is no. -/
theorem others_unanimous (v : Bool) (i : Fin n) :
    othersYes (fun _ : Fin n => v) i = if v = true then n - 1 else 0 := by
  cases v
  · have empty : othersYes (fun _ : Fin n => false) i = 0 := by
      show ((Finset.univ.erase i).filter (fun _ : Fin n => false = true)).card = 0
      rw [Finset.card_filter]
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (by decide))
    rw [empty]
    exact (ite_eq_right (by decide)).symm
  · have all : othersYes (fun _ : Fin n => true) i = n - 1 := by
      have full : (Finset.univ.erase i).filter (fun _ : Fin n => true = true) =
          Finset.univ.erase i := Finset.filter_true_of_mem (fun _ _ => rfl)
      show ((Finset.univ.erase i).filter (fun _ : Fin n => true = true)).card = n - 1
      rw [full, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    rw [all]
    exact (ite_eq_left rfl).symm

/-- Agreement is an equilibrium outcome, true or not: when all vote alike, each
earns the reward. -/
theorem unanimous_voter (s : Setting) (pos : 1 ≤ n) (v : Bool) (i : Fin n) :
    voterPay s (fun _ : Fin n => v) i = s.reward := by
  show pay s n (othersYes (fun _ : Fin n => v) i) v = s.reward
  rw [others_unanimous v i]
  exact unanimous_pay s n pos v

/-- If the bribe is at most the reward plus the stake, no voter earns more than
the reward in any vote. -/
theorem voter_le_reward (s : Setting) (votes : Fin n → Bool) (i : Fin n)
    (small : s.bribe ≤ s.reward + s.stake) : voterPay s votes i ≤ s.reward :=
  pay_le_reward s n (othersYes votes i) (votes i) small

/-- If the bribe is at least the reward plus the stake, a voter does at least as
well voting for the target as in any vote that differs only in its own vote. -/
theorem target_vote_dominant (s : Setting) (votes votes' : Fin n → Bool) (i : Fin n)
    (same : ∀ j, j ≠ i → votes j = votes' j) (own : votes' i = s.target)
    (large : s.reward + s.stake ≤ s.bribe) : voterPay s votes i ≤ voterPay s votes' i := by
  show pay s n (othersYes votes i) (votes i) ≤ pay s n (othersYes votes' i) (votes' i)
  rw [others_agree votes votes' i same, own]
  exact target_dominant s n (othersYes votes' i) (votes i) large

/-- With at least three voters, a voter who votes for the target while all the
others vote against it loses the stake and earns the bribe. -/
theorem switch_voter (s : Setting) (three : 3 ≤ n) (votes : Fin n → Bool) (i : Fin n)
    (own : votes i = s.target) (rest : ∀ j, j ≠ i → votes j = !s.target) :
    voterPay s votes i = -s.stake + s.bribe := by
  have others : othersYes votes i = if (!s.target) = true then n - 1 else 0 :=
    (others_agree votes (fun _ : Fin n => !s.target) i rest).trans
      (others_unanimous (!s.target) i)
  show pay s n (othersYes votes i) (votes i) = -s.stake + s.bribe
  rw [others, own]
  exact switch_pay s n three

/-- The attack is free: when the result is the target the briber pays nothing. -/
theorem cost_zero (s : Setting) (votes : Fin n → Bool)
    (success : result n (yesCount votes) = s.target) : cost s votes = 0 :=
  Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun c => c.2 success))

/-- When the result is not the target, at most half the voters voted for the target. -/
theorem target_voters_few (s : Setting) (votes : Fin n → Bool)
    (failed : result n (yesCount votes) ≠ s.target) :
    2 * (Finset.univ.filter (fun i => votes i = s.target)).card ≤ n := by
  have total : yesCount votes + (Finset.univ.filter (fun i : Fin n => votes i = false)).card =
      n := by
    have parts := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => votes i = true)
    have same : Finset.univ.filter (fun i : Fin n => ¬ votes i = true) =
        Finset.univ.filter (fun i : Fin n => votes i = false) :=
      Finset.filter_congr (fun i _ => by cases votes i <;> decide)
    rw [same, Finset.card_univ, Fintype.card_fin] at parts
    exact parts
  cases target : s.target with
  | false =>
    rw [target] at failed
    cases outcome : result n (yesCount votes) with
    | false => exact absurd outcome failed
    | true =>
      have many : n < 2 * yesCount votes := of_decide_eq_true outcome
      omega
  | true =>
    rw [target] at failed
    cases outcome : result n (yesCount votes) with
    | true => exact absurd outcome failed
    | false =>
      have notMany : ¬ n < 2 * yesCount votes := fun many =>
        Bool.false_ne_true (outcome.symm.trans (decide_eq_true many))
      show 2 * yesCount votes ≤ n
      omega

/-- What must be promised: whatever the votes, the briber pays at most half the voters. -/
theorem cost_le (s : Setting) (votes : Fin n → Bool) :
    cost s votes ≤ (n : ℝ) / 2 * s.bribe := by
  by_cases success : result n (yesCount votes) = s.target
  · rw [cost_zero s votes success]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) s.bribe_nonneg
  · have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if votes i = s.target ∧ result n (yesCount votes) ≠ s.target then s.bribe else 0) =
          (if votes i = s.target then s.bribe else 0) := by
      intro i _
      by_cases isTarget : votes i = s.target
      · have due : votes i = s.target ∧ result n (yesCount votes) ≠ s.target :=
          ⟨isTarget, success⟩
        have left : (if votes i = s.target ∧ result n (yesCount votes) ≠ s.target
            then s.bribe else 0) = s.bribe := ite_eq_left due
        have right : (if votes i = s.target then s.bribe else 0) = s.bribe :=
          ite_eq_left isTarget
        exact left.trans right.symm
      · have left : (if votes i = s.target ∧ result n (yesCount votes) ≠ s.target
            then s.bribe else 0) = 0 := ite_eq_right (fun c => isTarget c.1)
        have right : (if votes i = s.target then s.bribe else 0) = 0 :=
          ite_eq_right isTarget
        exact left.trans right.symm
    have moved := (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
      (fun i => votes i = s.target) (fun _ => s.bribe)).symm
    have counted : cost s votes =
        ((Finset.univ.filter (fun i => votes i = s.target)).card : ℝ) * s.bribe := by
      show ∑ i, (if votes i = s.target ∧ result n (yesCount votes) ≠ s.target
        then s.bribe else 0) = _
      rw [Finset.sum_congr rfl each, moved, Finset.sum_const, nsmul_eq_mul]
    have few := target_voters_few s votes success
    have cast : (2 : ℝ) * ((Finset.univ.filter (fun i => votes i = s.target)).card : ℝ) ≤
        (n : ℝ) := by exact_mod_cast few
    rw [counted]
    exact mul_le_mul_of_nonneg_right (by linarith) s.bribe_nonneg

end Dovetail.Mechanisms.SchellingOracle
