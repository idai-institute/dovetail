import Dovetail.Bellman
import Dovetail.Consensus.Bitcoin.SelfishMiningPatience

/-! Selfish mining as a decision problem: when honest mining is the best policy.

The pool chooses, at every moment it holds blocks back, whether to publish them
all or to go on. How it answers the honest miners is fixed, and is the answer
of `SelfishMiningPatience`: when they find a block and the pool holds one, the
pool publishes it and the two branches tie; when it holds two, it publishes
both and they are the main chain; when it holds more, it publishes one and
stays ahead. A tie is settled by the next discovery. A pool that has nothing
held back may also give up for good and mine honestly from then on, which is
worth nothing. The reward is the excess over a proportional share. At the
horizon the pool publishes what it holds and an open tie counts at its expected
value. The number of blocks held back is capped; at the cap a further block of
the pool's is published with all the others.

Results, for a share below one half:

* one function of the position bounds the value of every policy, randomised
  and time-dependent ones included, at every horizon and every cap, provided
  `α (3 - 2γ) ≤ 1 - γ`; from the starting position the bound is zero;
* always publishing is worth exactly zero, so under that condition honest
  mining is a best policy;
* the policy that always goes on, and gives up after one cycle, is worth the
  gain of `SelfishMiningPatience`, which is positive for some horizon when the
  condition fails;
* hence no policy has a positive value at any horizon and cap exactly when
  `α ≤ (1 - γ) / (3 - 2γ)`.

This is an equivalence for the policies described. The pool decides when to
publish and nothing else. A pool that keeps mining on a branch that has fallen
behind, or holds a block back during a tie, is outside the problem, so the
threshold is not claimed to be the lowest share at which some strategy beats
honest mining. The assumptions of `SelfishMining` stand: independent
discoveries, fixed difficulty, one pool, one reward per block, `γ` a parameter. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.SelfishMining
open scoped BigOperators

/-- A policy that takes one action in each position at each time. -/
def deterministic {S : Type} [Fintype S] (D : DecisionProblem S Bool)
    (choose : ℕ → S → Bool) : D.Policy where
  probability n s a := if a = choose n s then 1 else 0
  nonnegative n s a := by
    show (0 : ℝ) ≤ if a = choose n s then 1 else 0
    by_cases same : a = choose n s
    · have on : (if a = choose n s then (1 : ℝ) else 0) = 1 := ite_eq_left same
      rw [on]
      exact zero_le_one
    · have off : (if a = choose n s then (1 : ℝ) else 0) = 0 := ite_eq_right same
      exact le_of_eq off.symm
  normalized n s := by
    show ∑ a, (if a = choose n s then (1 : ℝ) else 0) = 1
    rw [Fintype.sum_bool]
    cases choose n s <;> simp

/-- The value of such a policy: the reward of its action, then its value from
where the action leads. -/
theorem value_deterministic {S : Type} [Fintype S] (D : DecisionProblem S Bool)
    (choose : ℕ → S → Bool) (n : ℕ) (s : S) :
    D.value (deterministic D choose) (n + 1) s =
      D.reward s (choose n s) +
        ∑ t, D.transition s (choose n s) t * D.value (deterministic D choose) n t := by
  show ∑ a, (if a = choose n s then (1 : ℝ) else 0) *
      (D.reward s a + ∑ t, D.transition s a t * D.value (deterministic D choose) n t) = _
  rw [Fintype.sum_bool]
  cases choose n s with
  | false =>
    have no : (if true = false then (1 : ℝ) else 0) = 0 := ite_eq_right (by decide)
    have yes : (if false = false then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    rw [no, yes, zero_mul, zero_add, one_mul]
  | true =>
    have yes : (if true = true then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    have no : (if false = true then (1 : ℝ) else 0) = 0 := ite_eq_right (by decide)
    rw [no, yes, one_mul, zero_mul, add_zero]

/-- Where the pool stands. `start` and `idle` both have nothing held back;
`start` is the beginning and `idle` is any later moment. `retired` is a pool
that has gone back to honest mining for good. `lead i` holds `i + 1` blocks. -/
inductive Position (K : ℕ) where
  | start
  | idle
  | retired
  | tie
  | lead (held : Fin K)
  deriving DecidableEq, Fintype

variable {K : ℕ}

/-- All weight on one position. -/
def point (s : Position K) : Position K → ℝ := fun t => if t = s then 1 else 0

/-- Weight `p` on one position and the rest on another. -/
def mix (p : ℝ) (a b : Position K) : Position K → ℝ :=
  fun t => p * point a t + (1 - p) * point b t

/-- The distribution with all weight on one position gives every position a nonnegative weight. -/
theorem point_nonneg (s t : Position K) : 0 ≤ point s t := by
  by_cases same : t = s
  · have on : point s t = 1 := ite_eq_left same
    rw [on]
    exact zero_le_one
  · have off : point s t = 0 := ite_eq_right same
    exact le_of_eq off.symm

/-- Averaging a function under the distribution with all weight on one position gives the
function's value there. -/
theorem sum_point (s : Position K) (f : Position K → ℝ) : ∑ t, point s t * f t = f s := by
  have single : ∑ t, point s t * f t = point s s * f s := by
    refine Finset.sum_eq_single s ?_ ?_
    · intro t _ other
      have off : point s t = 0 := ite_eq_right other
      rw [off, zero_mul]
    · intro missing
      exact absurd (Finset.mem_univ s) missing
  have on : point s s = 1 := ite_eq_left rfl
  rw [single, on, one_mul]

/-- The weights of the distribution with all weight on one position sum to one. -/
theorem point_sum (s : Position K) : ∑ t, point s t = 1 :=
  (Finset.sum_congr rfl (fun t _ => (mul_one (point s t)).symm)).trans
    (sum_point s (fun _ => 1))

/-- For a weight in the unit interval, the mixture of two positions gives every position a
nonnegative weight. -/
theorem mix_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b t : Position K) :
    0 ≤ mix p a b t := by
  show 0 ≤ p * point a t + (1 - p) * point b t
  exact add_nonneg (mul_nonneg h0 (point_nonneg a t))
    (mul_nonneg (by linarith) (point_nonneg b t))

/-- Averaging a function under the mixture of two positions gives the weight times its value at
the first plus the remaining weight times its value at the second. -/
theorem sum_mix (p : ℝ) (a b : Position K) (f : Position K → ℝ) :
    ∑ t, mix p a b t * f t = p * f a + (1 - p) * f b := by
  have each : ∀ t ∈ (Finset.univ : Finset (Position K)),
      mix p a b t * f t = p * (point a t * f t) + (1 - p) * (point b t * f t) := by
    intro t _
    show (p * point a t + (1 - p) * point b t) * f t = _
    ring
  have parts : ∑ t, mix p a b t * f t =
      p * ∑ t, point a t * f t + (1 - p) * ∑ t, point b t * f t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl each
  rw [parts, sum_point, sum_point]

/-- The weights of a mixture of two positions sum to one. -/
theorem mix_sum (p : ℝ) (a b : Position K) : ∑ t, mix p a b t = 1 := by
  have weighted : ∑ t, mix p a b t * 1 = p * 1 + (1 - p) * 1 := sum_mix p a b (fun _ => 1)
  have same : ∑ t, mix p a b t = ∑ t, mix p a b t * 1 :=
    Finset.sum_congr rfl (fun t _ => (mul_one (mix p a b t)).symm)
  rw [same, weighted]
  ring

/-- The pool's share of the hash power and the tie-breaking fraction. -/
structure Odds where
  share : ℝ
  tie : ℝ
  share_nonneg : 0 ≤ share
  share_le_one : share ≤ 1

/-- One block held back. -/
def lowest (K : ℕ) : Fin (K + 1) := ⟨0, Nat.succ_pos K⟩

/-- After the pool finds a block while going on: one more held back, or at the
cap everything published. -/
def raise (i : Fin (K + 1)) : Position (K + 1) :=
  if room : i.val + 1 < K + 1 then Position.lead ⟨i.val + 1, room⟩ else Position.idle

/-- Blocks credited to the pool when it finds a block at the cap. -/
def raiseCredit (α : ℝ) (i : Fin (K + 1)) : ℝ :=
  if i.val + 1 < K + 1 then 0 else ((i.val : ℝ) + 2) * (1 - α)

/-- After the honest miners find a block while the pool goes on: a tie from one
block held, everything published from two, one block fewer from more. -/
def lower (i : Fin (K + 1)) : Position (K + 1) :=
  if i.val = 0 then Position.tie
  else if i.val = 1 then Position.idle
  else Position.lead ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

/-- Excess credited to the pool at that moment: nothing in a tie, both blocks
from two, and one block from more. -/
def lowerCredit (α : ℝ) (i : Fin (K + 1)) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 2 * (1 - α) else 1 - α

/-- Where one step leads. `go` means: at a lead, go on withholding; with
nothing held back, keep playing. Otherwise the pool publishes everything, or
with nothing held back gives up for good. -/
def moves (o : Odds) (K : ℕ) (s : Position (K + 1)) (go : Bool) : Position (K + 1) → ℝ :=
  match s with
  | .start => mix o.share (.lead (lowest K)) .idle
  | .idle => bif go then mix o.share (.lead (lowest K)) .idle else point .retired
  | .retired => point .retired
  | .tie => point .idle
  | .lead i => bif go then mix o.share (raise i) (lower i) else point .idle

/-- Expected excess over a proportional share earned in one step. -/
def income (o : Odds) (K : ℕ) (s : Position (K + 1)) (go : Bool) : ℝ :=
  match s with
  | .start => -(o.share * (1 - o.share))
  | .idle => bif go then -(o.share * (1 - o.share)) else 0
  | .retired => 0
  | .tie => o.tie * (1 - o.share)
  | .lead i =>
    bif go then o.share * raiseCredit o.share i + (1 - o.share) * lowerCredit o.share i
    else ((i.val : ℝ) + 1) * (1 - o.share)

/-- What a position is worth at the horizon: blocks held back are published,
and an open tie counts at its expected value. -/
def closing (o : Odds) (K : ℕ) (s : Position (K + 1)) : ℝ :=
  match s with
  | .tie => o.tie * (1 - o.share)
  | .lead i => ((i.val : ℝ) + 1) * (1 - o.share)
  | _ => 0

/-- In every position and for either action, one step of the decision problem leads to each
position with nonnegative probability. -/
theorem moves_nonneg (o : Odds) (K : ℕ) (s : Position (K + 1)) (go : Bool)
    (t : Position (K + 1)) : 0 ≤ moves o K s go t := by
  cases s with
  | start =>
    show 0 ≤ mix o.share (Position.lead (lowest K)) Position.idle t
    exact mix_nonneg o.share_nonneg o.share_le_one _ _ t
  | idle =>
    cases go with
    | false =>
      show 0 ≤ point Position.retired t
      exact point_nonneg _ t
    | true =>
      show 0 ≤ mix o.share (Position.lead (lowest K)) Position.idle t
      exact mix_nonneg o.share_nonneg o.share_le_one _ _ t
  | retired =>
    show 0 ≤ point Position.retired t
    exact point_nonneg _ t
  | tie =>
    show 0 ≤ point Position.idle t
    exact point_nonneg _ t
  | lead i =>
    cases go with
    | false =>
      show 0 ≤ point Position.idle t
      exact point_nonneg _ t
    | true =>
      show 0 ≤ mix o.share (raise i) (lower i) t
      exact mix_nonneg o.share_nonneg o.share_le_one _ _ t

/-- In every position and for either action, the probabilities of where one step of the decision
problem leads sum to one. -/
theorem moves_sum (o : Odds) (K : ℕ) (s : Position (K + 1)) (go : Bool) :
    ∑ t, moves o K s go t = 1 := by
  cases s with
  | start =>
    show ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t = 1
    exact mix_sum _ _ _
  | idle =>
    cases go with
    | false =>
      show ∑ t, point Position.retired t = 1
      exact point_sum _
    | true =>
      show ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t = 1
      exact mix_sum _ _ _
  | retired =>
    show ∑ t, point Position.retired t = 1
    exact point_sum _
  | tie =>
    show ∑ t, point Position.idle t = 1
    exact point_sum _
  | lead i =>
    cases go with
    | false =>
      show ∑ t, point Position.idle t = 1
      exact point_sum _
    | true =>
      show ∑ t, mix o.share (raise i) (lower i) t = 1
      exact mix_sum _ _ _

/-- The pool's decision problem with at most `K + 1` blocks held back. -/
def problem (o : Odds) (K : ℕ) : DecisionProblem (Position (K + 1)) Bool where
  transition := moves o K
  nonnegative := moves_nonneg o K
  normalized := moves_sum o K
  reward := income o K
  terminal := closing o K

/-- The bound on every policy: what the position is worth to a pool that goes
on for ever with no cap. -/
def potential (o : Odds) (K : ℕ) (s : Position (K + 1)) : ℝ :=
  match s with
  | .tie => o.tie * (1 - o.share)
  | .lead i =>
    (1 - o.share) * (((i.val : ℝ) + 1) + o.share * (i.val : ℝ) * (1 - 2 * o.share)⁻¹)
  | _ => 0

/-- The bound on every policy is zero at the starting position. -/
theorem potential_start (o : Odds) (K : ℕ) : potential o K Position.start = 0 := rfl

/-- The bound on every policy is zero when nothing is held back. -/
theorem potential_idle (o : Odds) (K : ℕ) : potential o K Position.idle = 0 := rfl

/-- The bound on every policy is zero for a pool that has gone back to honest mining for good. -/
theorem potential_retired (o : Odds) (K : ℕ) : potential o K Position.retired = 0 := rfl

/-- The bound on every policy at an open tie is the tie's expected value: the tie-breaking
fraction times the honest miners' share. -/
theorem potential_tie (o : Odds) (K : ℕ) :
    potential o K Position.tie = o.tie * (1 - o.share) := rfl

/-- The bound on every policy at a lead, written out: the honest miners' share times the blocks
held plus `α i / (1 - 2α)`, where `i + 1` blocks are held. -/
theorem potential_lead (o : Odds) (K : ℕ) (i : Fin (K + 1)) :
    potential o K (Position.lead i) =
      (1 - o.share) * (((i.val : ℝ) + 1) + o.share * (i.val : ℝ) * (1 - 2 * o.share)⁻¹) :=
  rfl

/-- Going on from one block held is no better than publishing it exactly when
the share is at or below the threshold. This is the only step at which the
threshold enters. -/
theorem tie_step {α γ c : ℝ} (half : α < 1 / 2) (unit : (1 - 2 * α) * c = 1)
    (safe : α * (3 - 2 * γ) ≤ 1 - γ) (below : α ≤ 1) :
    α * (2 + α * c) + (1 - α) * γ ≤ 1 := by
  have identity := limit_identity (γ := γ) unit
  have width : (0 : ℝ) < 1 - 2 * α := by linarith
  have product := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith)
    (show (0 : ℝ) ≤ (1 - γ) - α * (3 - 2 * γ) by linarith)
  have scaled : (α * (2 - γ) - (1 - γ) + α * α * c) * (1 - 2 * α) ≤ 0 := by linarith
  have inner : α * (2 - γ) - (1 - γ) + α * α * c ≤ 0 := by
    by_contra positive
    have strict := mul_pos (not_le.mp positive) width
    linarith
  linarith

/-- The step of the walk two or more blocks ahead, as an identity. -/
theorem potential_identity {α c : ℝ} (unit : (1 - 2 * α) * c = 1) (x : ℝ) :
    α * ((x + 2) + α * (x + 1) * c) + (1 - α) * (1 + (x + α * (x - 1) * c)) =
      (x + 1) + α * x * c := by
  have key : α * ((x + 2) + α * (x + 1) * c) + (1 - α) * (1 + (x + α * (x - 1) * c)) =
      (x + 1) + α * x * c + α * (1 - (1 - 2 * α) * c) := by ring
  rw [key, unit]
  ring

/-- An identity used for the step at a lead above two. With `c` the inverse of `1 - 2α`,
averaging the bound one block higher and, with one block credited, the bound one block lower
gives the bound at the lead itself. -/
theorem potential_scaled {α c : ℝ} (unit : (1 - 2 * α) * c = 1) (x : ℝ) :
    (1 - α) * (α * ((x + 2) + α * (x + 1) * c) + (1 - α) * (1 + (x + α * (x - 1) * c))) =
      (1 - α) * ((x + 1) + α * x * c) := by
  rw [potential_identity unit x]

/-- What the pool has after finding a block while going on is within the bound
for one more block held. -/
theorem raise_le (o : Odds) (half : o.share < 1 / 2) (K : ℕ) (i : Fin (K + 1)) :
    raiseCredit o.share i + potential o K (raise i) ≤
      (1 - o.share) *
        (((i.val : ℝ) + 2) + o.share * ((i.val : ℝ) + 1) * (1 - 2 * o.share)⁻¹) := by
  have extra : 0 ≤ (1 - o.share) * (o.share * ((i.val : ℝ) + 1) * (1 - 2 * o.share)⁻¹) :=
    mul_nonneg (by linarith [o.share_le_one])
      (mul_nonneg (mul_nonneg o.share_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one))
        (inverse_pos half).le)
  by_cases room : i.val + 1 < K + 1
  · have credit : raiseCredit o.share i = 0 := ite_eq_left room
    have target : raise i = Position.lead ⟨i.val + 1, room⟩ := dif_pos room
    have cast : (((i.val + 1 : ℕ)) : ℝ) = (i.val : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [credit, target, potential_lead]
    show 0 + (1 - o.share) * ((((i.val + 1 : ℕ) : ℝ) + 1) +
      o.share * ((i.val + 1 : ℕ) : ℝ) * (1 - 2 * o.share)⁻¹) ≤ _
    rw [cast]
    linarith
  · have credit : raiseCredit o.share i = ((i.val : ℝ) + 2) * (1 - o.share) :=
      ite_eq_right room
    have target : raise i = Position.idle := dif_neg room
    rw [credit, target, potential_idle]
    linarith

/-- For a share below one half and any cap, what a position is worth at the horizon is at most
the bound at that position. -/
theorem potential_base (o : Odds) (half : o.share < 1 / 2) (K : ℕ) (s : Position (K + 1)) :
    closing o K s ≤ potential o K s := by
  cases s with
  | start => exact le_refl (0 : ℝ)
  | idle => exact le_refl (0 : ℝ)
  | retired => exact le_refl (0 : ℝ)
  | tie => exact le_refl (o.tie * (1 - o.share))
  | lead i =>
    have extra : 0 ≤ (1 - o.share) * (o.share * (i.val : ℝ) * (1 - 2 * o.share)⁻¹) :=
      mul_nonneg (by linarith [o.share_le_one])
        (mul_nonneg (mul_nonneg o.share_nonneg (Nat.cast_nonneg _)) (inverse_pos half).le)
    show ((i.val : ℝ) + 1) * (1 - o.share) ≤
      (1 - o.share) * (((i.val : ℝ) + 1) + o.share * (i.val : ℝ) * (1 - 2 * o.share)⁻¹)
    linarith

/-- Starting to withhold from the starting position is worth exactly the bound of zero there: the
income of the step and the expected bound of where it leads sum to zero. -/
theorem enter_step (o : Odds) (K : ℕ) :
    -(o.share * (1 - o.share)) +
        ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t * potential o K t = 0 := by
  rw [sum_mix, potential_lead, potential_idle]
  show -(o.share * (1 - o.share)) + (o.share * ((1 - o.share) *
    ((((0 : ℕ) : ℝ) + 1) + o.share * ((0 : ℕ) : ℝ) * (1 - 2 * o.share)⁻¹)) +
      (1 - o.share) * 0) = 0
  rw [Nat.cast_zero]
  ring

/-- Giving up for good is worth exactly the bound of zero: it has no income and leads to a
position whose bound is zero. -/
theorem leave_step (o : Odds) (K : ℕ) :
    (0 : ℝ) + ∑ t, point Position.retired t * potential o K t = 0 := by
  rw [sum_point, potential_retired, add_zero]

/-- The inequality behind the bound: no action in any position does better
than the potential of that position. -/
theorem potential_step (o : Odds) (half : o.share < 1 / 2)
    (safe : o.share * (3 - 2 * o.tie) ≤ 1 - o.tie) (K : ℕ) (s : Position (K + 1))
    (go : Bool) :
    income o K s go + ∑ t, moves o K s go t * potential o K t ≤ potential o K s := by
  have h0 := o.share_nonneg
  have unit := inverse_unit half
  have cpos := inverse_pos half
  have rest : (0 : ℝ) ≤ 1 - o.share := by linarith [o.share_le_one]
  cases s with
  | start =>
    show -(o.share * (1 - o.share)) +
      ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t * potential o K t ≤ 0
    exact le_of_eq (enter_step o K)
  | idle =>
    cases go with
    | false =>
      show (0 : ℝ) + ∑ t, point Position.retired t * potential o K t ≤ 0
      exact le_of_eq (leave_step o K)
    | true =>
      show -(o.share * (1 - o.share)) +
        ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t * potential o K t ≤ 0
      exact le_of_eq (enter_step o K)
  | retired =>
    show (0 : ℝ) + ∑ t, point Position.retired t * potential o K t ≤ 0
    exact le_of_eq (leave_step o K)
  | tie =>
    have settled : o.tie * (1 - o.share) + ∑ t, point Position.idle t * potential o K t =
        o.tie * (1 - o.share) := by
      rw [sum_point, potential_idle, add_zero]
    show o.tie * (1 - o.share) + ∑ t, point Position.idle t * potential o K t ≤
      o.tie * (1 - o.share)
    exact le_of_eq settled
  | lead i =>
    cases go with
    | false =>
      have extra : 0 ≤ (1 - o.share) * (o.share * (i.val : ℝ) * (1 - 2 * o.share)⁻¹) :=
        mul_nonneg rest (mul_nonneg (mul_nonneg h0 (Nat.cast_nonneg _)) cpos.le)
      show ((i.val : ℝ) + 1) * (1 - o.share) +
        ∑ t, point Position.idle t * potential o K t ≤ potential o K (Position.lead i)
      rw [sum_point, potential_idle, add_zero, potential_lead]
      linarith
    | true =>
      have up := mul_le_mul_of_nonneg_left (raise_le o half K i) h0
      show o.share * raiseCredit o.share i + (1 - o.share) * lowerCredit o.share i +
        ∑ t, mix o.share (raise i) (lower i) t * potential o K t ≤
          potential o K (Position.lead i)
      rw [sum_mix, potential_lead]
      by_cases z : i.val = 0
      · have x0 : (i.val : ℝ) = 0 := by rw [z, Nat.cast_zero]
        have low : lower i = Position.tie := ite_eq_left z
        have lowCredit : lowerCredit o.share i = 0 := ite_eq_left z
        have threshold := mul_le_mul_of_nonneg_left
          (tie_step (γ := o.tie) half unit safe o.share_le_one) rest
        rw [low, lowCredit, potential_tie, x0]
        rw [x0] at up
        linarith
      · by_cases single : i.val = 1
        · have x1 : (i.val : ℝ) = 1 := by rw [single, Nat.cast_one]
          have low : lower i = Position.idle := (ite_eq_right z).trans (ite_eq_left single)
          have lowCredit : lowerCredit o.share i = 2 * (1 - o.share) :=
            (ite_eq_right z).trans (ite_eq_left single)
          have identity := potential_scaled (α := o.share) unit 1
          rw [low, lowCredit, potential_idle, x1]
          rw [x1] at up
          linarith
        · have ahead : 1 ≤ i.val := by omega
          have low : lower i =
              Position.lead ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ :=
            (ite_eq_right z).trans (ite_eq_right single)
          have lowCredit : lowerCredit o.share i = 1 - o.share :=
            (ite_eq_right z).trans (ite_eq_right single)
          have cast : (((i.val - 1 : ℕ)) : ℝ) = (i.val : ℝ) - 1 := by
            rw [Nat.cast_sub ahead, Nat.cast_one]
          have lowValue : potential o K (lower i) = (1 - o.share) *
              ((((i.val : ℝ) - 1) + 1) +
                o.share * ((i.val : ℝ) - 1) * (1 - 2 * o.share)⁻¹) := by
            rw [low]
            show (1 - o.share) * ((((i.val - 1 : ℕ) : ℝ) + 1) +
              o.share * ((i.val - 1 : ℕ) : ℝ) * (1 - 2 * o.share)⁻¹) = _
            rw [cast]
          have identity := potential_scaled (α := o.share) unit (i.val : ℝ)
          rw [lowCredit, lowValue]
          linarith

/-- The value of every policy is at most the potential of the position. -/
theorem value_le_potential (o : Odds) (half : o.share < 1 / 2)
    (safe : o.share * (3 - 2 * o.tie) ≤ 1 - o.tie) (K : ℕ) (π : (problem o K).Policy)
    (n : ℕ) (s : Position (K + 1)) : (problem o K).value π n s ≤ potential o K s :=
  (problem o K).bellman_upper (fun _ => potential o K) (potential_base o half K)
    (fun _ s go => potential_step o half safe K s go) π n s

/-- At or below the threshold no policy gains: every policy, randomised or
not, has expected excess at most zero at every horizon and every cap. -/
theorem no_policy_gains (o : Odds) (half : o.share < 1 / 2)
    (safe : o.share * (3 - 2 * o.tie) ≤ 1 - o.tie) (K : ℕ) (π : (problem o K).Policy)
    (n : ℕ) : (problem o K).value π n Position.start ≤ 0 :=
  value_le_potential o half safe K π n Position.start

/-- The value of a policy that takes one action in each position at each time. -/
def worth (o : Odds) (K : ℕ) (choose : ℕ → Position (K + 1) → Bool) (m : ℕ)
    (s : Position (K + 1)) : ℝ :=
  (problem o K).value (deterministic (problem o K) choose) m s

/-- The value of a policy that takes one action in each position at each time, with one more step
to go: the income of its action plus its value with one step fewer, averaged over where the
action leads. -/
theorem worth_succ (o : Odds) (K : ℕ) (choose : ℕ → Position (K + 1) → Bool) (m : ℕ)
    (s : Position (K + 1)) :
    worth o K choose (m + 1) s =
      income o K s (choose m s) + ∑ t, moves o K s (choose m s) t * worth o K choose m t :=
  value_deterministic (problem o K) choose m s

/-- Under every such policy and at every horizon, a pool that has gone back to honest mining for
good is worth zero. -/
theorem worth_retired (o : Odds) (K : ℕ) (choose : ℕ → Position (K + 1) → Bool) :
    ∀ m, worth o K choose m Position.retired = 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [worth_succ]
    show (0 : ℝ) + ∑ t, point Position.retired t * worth o K choose m t = 0
    rw [sum_point, ih, add_zero]

/-- Under a policy that gives up whenever nothing is held back after the start, the idle position
is worth zero at every horizon. -/
theorem worth_idle (o : Odds) (K : ℕ) (choose : ℕ → Position (K + 1) → Bool)
    (halts : ∀ m, choose m Position.idle = false) :
    ∀ m, worth o K choose m Position.idle = 0 := by
  intro m
  cases m with
  | zero => rfl
  | succ m =>
    rw [worth_succ, halts m]
    show (0 : ℝ) + ∑ t, point Position.retired t * worth o K choose m t = 0
    rw [sum_point, worth_retired o K choose m, add_zero]

/-- Under a policy that gives up whenever nothing is held back after the start, an open tie is
worth the tie-breaking fraction times the honest miners' share at every horizon. -/
theorem worth_tie (o : Odds) (K : ℕ) (choose : ℕ → Position (K + 1) → Bool)
    (halts : ∀ m, choose m Position.idle = false) :
    ∀ m, worth o K choose m Position.tie = o.tie * (1 - o.share) := by
  intro m
  cases m with
  | zero => rfl
  | succ m =>
    rw [worth_succ]
    show o.tie * (1 - o.share) + ∑ t, point Position.idle t * worth o K choose m t = _
    rw [sum_point, worth_idle o K choose halts m, add_zero]

/-- Honest mining: publish at once, always. -/
def publishAlways (K : ℕ) : ℕ → Position (K + 1) → Bool := fun _ _ => false

/-- Under the policy that always publishes, one block held back is worth the honest miners' share
at every horizon. -/
theorem publish_lead (o : Odds) (K : ℕ) (m : ℕ) :
    worth o K (publishAlways K) m (Position.lead (lowest K)) = 1 - o.share := by
  cases m with
  | zero =>
    show (((0 : ℕ) : ℝ) + 1) * (1 - o.share) = 1 - o.share
    rw [Nat.cast_zero, zero_add, one_mul]
  | succ m =>
    rw [worth_succ]
    show (((0 : ℕ) : ℝ) + 1) * (1 - o.share) +
      ∑ t, point Position.idle t * worth o K (publishAlways K) m t = 1 - o.share
    rw [sum_point, worth_idle o K (publishAlways K) (fun _ => rfl) m, add_zero,
      Nat.cast_zero, zero_add, one_mul]

/-- Honest mining is worth exactly zero at every horizon. -/
theorem honest_worth (o : Odds) (K : ℕ) (n : ℕ) :
    worth o K (publishAlways K) n Position.start = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [worth_succ]
    show -(o.share * (1 - o.share)) +
      ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t *
        worth o K (publishAlways K) n t = 0
    rw [sum_mix, publish_lead, worth_idle o K (publishAlways K) (fun _ => rfl) n]
    ring

/-- The patient pool: go on at every lead, and give up after one cycle. -/
def patient (K : ℕ) : ℕ → Position (K + 1) → Bool := fun _ s =>
  match s with
  | .idle => false
  | _ => true

/-- Two or more blocks ahead and far enough from the cap, the patient pool is
worth its blocks and the expected number it will add. -/
theorem patient_lead (o : Odds) (K : ℕ) :
    ∀ (m : ℕ) (i : Fin (K + 1)), 1 ≤ i.val → i.val + m ≤ K →
      worth o K (patient K) m (Position.lead i) =
        (1 - o.share) * (((i.val : ℝ) + 1) + o.share * stay o.share m (i.val - 1)) := by
  intro m
  induction m with
  | zero =>
    intro i _ _
    show ((i.val : ℝ) + 1) * (1 - o.share) = _
    rw [stay_zero]
    ring
  | succ m ih =>
    intro i ahead fits
    have room : i.val + 1 < K + 1 := by omega
    have credit : raiseCredit o.share i = 0 := ite_eq_left room
    have target : raise i = Position.lead ⟨i.val + 1, room⟩ := dif_pos room
    have above : worth o K (patient K) m (raise i) =
        (1 - o.share) * (((i.val : ℝ) + 2) + o.share * stay o.share m i.val) := by
      have known := ih ⟨i.val + 1, room⟩ (by show 1 ≤ i.val + 1; omega)
        (by show i.val + 1 + m ≤ K; omega)
      have cast : (((i.val + 1 : ℕ)) : ℝ) = (i.val : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [target, known]
      show (1 - o.share) * ((((i.val + 1 : ℕ) : ℝ) + 1) +
        o.share * stay o.share m (i.val + 1 - 1)) = _
      rw [Nat.add_sub_cancel, cast]
      ring
    have z : ¬ i.val = 0 := by omega
    rw [worth_succ]
    show o.share * raiseCredit o.share i + (1 - o.share) * lowerCredit o.share i +
      ∑ t, mix o.share (raise i) (lower i) t * worth o K (patient K) m t = _
    rw [sum_mix, credit, above]
    by_cases single : i.val = 1
    · have x1 : (i.val : ℝ) = 1 := by rw [single, Nat.cast_one]
      have low : lower i = Position.idle := (ite_eq_right z).trans (ite_eq_left single)
      have lowCredit : lowerCredit o.share i = 2 * (1 - o.share) :=
        (ite_eq_right z).trans (ite_eq_left single)
      rw [low, lowCredit, worth_idle o K (patient K) (fun _ => rfl) m, x1, single]
      show _ = (1 - o.share) * (((1 : ℝ) + 1) + o.share * stay o.share (m + 1) 0)
      rw [stay_base]
      ring
    · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 2 := ⟨i.val - 2, by omega⟩
      have low : lower i =
          Position.lead ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ :=
        (ite_eq_right z).trans (ite_eq_right single)
      have lowCredit : lowerCredit o.share i = 1 - o.share :=
        (ite_eq_right z).trans (ite_eq_right single)
      have below : worth o K (patient K) m (lower i) =
          (1 - o.share) * ((i.val : ℝ) + o.share * stay o.share m j) := by
        have known := ih ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
          (by show 1 ≤ i.val - 1; omega) (by show i.val - 1 + m ≤ K; omega)
        have index : i.val - 1 - 1 = j := by omega
        have cast : (((i.val - 1 : ℕ)) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub ahead, Nat.cast_one]
        rw [low, known]
        show (1 - o.share) * ((((i.val - 1 : ℕ) : ℝ) + 1) +
          o.share * stay o.share m (i.val - 1 - 1)) = _
        rw [index, cast]
        ring
      have upIndex : i.val - 1 = j + 1 := by omega
      have top : stay o.share m i.val = stay o.share m (j + 2) := by rw [hj]
      rw [lowCredit, below, upIndex, stay_step o.share m j, top]
      ring

/-- The patient pool is worth the gain of `SelfishMiningPatience`: with `n`
further discoveries allowed and a cap that does not bind, its value from the
start over `n + 2` discoveries is `patientGain`. -/
theorem patient_worth (o : Odds) (K n : ℕ) (roomy : n + 1 ≤ K) :
    worth o K (patient K) (n + 2) Position.start = patientGain o.share o.tie n := by
  have halts : ∀ m, patient K m Position.idle = false := fun _ => rfl
  have room : (lowest K).val + 1 < K + 1 := by
    show 0 + 1 < K + 1
    omega
  have second : worth o K (patient K) n (raise (lowest K)) =
      (1 - o.share) * (2 + o.share * stay o.share n 0) := by
    have target : raise (lowest K) = Position.lead ⟨(lowest K).val + 1, room⟩ := dif_pos room
    have known := patient_lead o K n ⟨(lowest K).val + 1, room⟩ (by show 1 ≤ 0 + 1; omega)
      (by show 0 + 1 + n ≤ K; omega)
    rw [target, known]
    show (1 - o.share) * ((((1 : ℕ) : ℝ) + 1) + o.share * stay o.share n 0) = _
    rw [Nat.cast_one]
    ring
  have first : worth o K (patient K) (n + 1) (Position.lead (lowest K)) =
      o.share * ((1 - o.share) * (2 + o.share * stay o.share n 0)) +
        (1 - o.share) * (o.tie * (1 - o.share)) := by
    have credit : raiseCredit o.share (lowest K) = 0 := ite_eq_left room
    have low : lower (lowest K) = Position.tie := ite_eq_left rfl
    have lowCredit : lowerCredit o.share (lowest K) = 0 := ite_eq_left rfl
    rw [worth_succ]
    show o.share * raiseCredit o.share (lowest K) +
        (1 - o.share) * lowerCredit o.share (lowest K) +
      ∑ t, mix o.share (raise (lowest K)) (lower (lowest K)) t *
        worth o K (patient K) n t = _
    rw [sum_mix, credit, lowCredit, second, low, worth_tie o K (patient K) halts n]
    ring
  rw [worth_succ]
  show -(o.share * (1 - o.share)) +
    ∑ t, mix o.share (Position.lead (lowest K)) Position.idle t *
      worth o K (patient K) (n + 1) t = _
  rw [sum_mix, first, worth_idle o K (patient K) halts (n + 1)]
  show _ = o.share * (1 - o.share) *
    (o.share * (2 - o.tie) - (1 - o.tie) + o.share * o.share * stay o.share n 0)
  ring

/-- Honest mining is the best the pool can do exactly at or below the
threshold: for a share below one half, no policy has a positive expected
excess at any horizon and any cap if and only if `α (3 - 2γ) ≤ 1 - γ`. -/
theorem no_gain_iff (o : Odds) (positive : 0 < o.share) (half : o.share < 1 / 2) :
    (∀ (K : ℕ) (π : (problem o K).Policy) (n : ℕ),
        (problem o K).value π n Position.start ≤ 0) ↔
      o.share * (3 - 2 * o.tie) ≤ 1 - o.tie := by
  constructor
  · intro never
    by_contra above
    obtain ⟨n, pos⟩ := (patient_pos_iff_linear positive half).mpr (not_le.mp above)
    have capped := never (n + 1) (deterministic (problem o (n + 1)) (patient (n + 1))) (n + 2)
    have reached : (problem o (n + 1)).value
        (deterministic (problem o (n + 1)) (patient (n + 1))) (n + 2) Position.start =
        patientGain o.share o.tie n := patient_worth o (n + 1) n (le_refl _)
    linarith
  · intro safe K π n
    exact no_policy_gains o half safe K π n

end Dovetail.Consensus.Bitcoin.SelfishMining
