import Dovetail.Utility
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selfish mining: one cycle of the simplest withholding strategy.

A pool with share `α` of the hash power withholds the first block it finds. It
publishes that block when the honest miners find one, which leaves two branches
of equal length, or publishes two blocks when it finds a second. When two
branches of equal length compete, an honest discovery extends the pool's branch
with probability `γ`. The cycle ends after at most three discoveries.

The pool's utility is its excess over a proportional share: its blocks on the
main chain minus `α` times the length of the main chain. Honest mining has
expected excess zero. The expected excess of one cycle is
`α (1 - α) (α (2 - γ) - (1 - γ))`, which is positive exactly when
`α > (1 - γ) / (2 - γ)`.

This is one deviation, not the best one: the threshold is an upper bound on the
share at which honest mining stops being a best response. Discoveries are
independent, difficulty is fixed, there is one pool, rewards are one per block,
and `γ` is a parameter. Reading the excess as revenue per unit time relies on
difficulty adjustment, which is not modelled. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.SelfishMining
open scoped BigOperators ENNReal

/-- The draws of one cycle: whether the pool makes the first, second and third
discovery, and whether an honest miner breaking a tie extends the pool's branch.
The four are independent; draws after the cycle has ended are ignored. -/
abbrev Draws := Bool × Bool × Bool × Bool

/-- Probability of one draw: `true` with probability `q`. -/
def chance (q : ℝ) (b : Bool) : ℝ := bif b then q else 1 - q

/-- Probability of a combination of draws. -/
def weight (α γ : ℝ) : Draws → ℝ
  | (first, second, third, tie) =>
    chance α first * chance α second * chance α third * chance γ tie

/-- The pool's blocks on the main chain when the cycle ends. -/
def attackerBlocks : Draws → ℝ
  | (first, second, third, tie) =>
    bif first then (bif second then 2 else bif third then 2 else bif tie then 1 else 0) else 0

/-- The honest miners' blocks on the main chain when the cycle ends. -/
def honestBlocks : Draws → ℝ
  | (first, second, third, tie) =>
    bif first then (bif second then 0 else bif third then 0 else bif tie then 1 else 2) else 1

/-- Excess over a proportional share. -/
def excess (α : ℝ) (x : Draws) : ℝ :=
  attackerBlocks x - α * (attackerBlocks x + honestBlocks x)

/-- Expected number of the pool's blocks per cycle. -/
def attackerExpected (α γ : ℝ) : ℝ := α * (α * 2 + (1 - α) * (α * 2 + (1 - α) * γ))

/-- Expected number of honest blocks per cycle. -/
def honestExpected (α γ : ℝ) : ℝ := (1 - α) + α * (1 - α) * (1 - α) * (2 - γ)

/-- Expected excess of one cycle. -/
def gain (α γ : ℝ) : ℝ := α * (1 - α) * (α * (2 - γ) - (1 - γ))

/-- For a probability in the unit interval, both outcomes of a draw have nonnegative probability. -/
theorem chance_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ chance q b := by
  cases b
  · show 0 ≤ 1 - q
    linarith
  · exact h0

/-- For a share and a tie-breaking fraction in the unit interval, every combination of the four
draws of a cycle has nonnegative probability. -/
theorem weight_nonneg {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : Draws) : 0 ≤ weight α γ x := by
  obtain ⟨first, second, third, tie⟩ := x
  show 0 ≤ chance α first * chance α second * chance α third * chance γ tie
  exact mul_nonneg (mul_nonneg (mul_nonneg (chance_nonneg hα0 hα1 first)
    (chance_nonneg hα0 hα1 second)) (chance_nonneg hα0 hα1 third)) (chance_nonneg hγ0 hγ1 tie)

/-- For any share and tie-breaking fraction, the probabilities of the sixteen combinations of
draws sum to one. -/
theorem weight_sum (α γ : ℝ) : ∑ x, weight α γ x = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, Bool.cond_true,
    Bool.cond_false]
  ring

/-- The law of the four draws. -/
def law {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF Draws :=
  PMF.ofFintype (fun x => ENNReal.ofReal (weight α γ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nonneg hα0 hα1 hγ0 hγ1 x),
      weight_sum, ENNReal.ofReal_one])

/-- The probability that the law of one cycle gives a combination of draws is the weight of that
combination. -/
theorem law_toReal {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : Draws) : (law hα0 hα1 hγ0 hγ1 x).toReal = weight α γ x := by
  show (ENNReal.ofReal (weight α γ x)).toReal = weight α γ x
  exact ENNReal.toReal_ofReal (weight_nonneg hα0 hα1 hγ0 hγ1 x)

/-- The pool's blocks on the main chain, averaged over the draws of one cycle, equal the closed
form for its expected blocks. -/
theorem attacker_sum (α γ : ℝ) :
    ∑ x, weight α γ x * attackerBlocks x = attackerExpected α γ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, attackerBlocks,
    attackerExpected, Bool.cond_true, Bool.cond_false]
  ring

/-- The honest miners' blocks on the main chain, averaged over the draws of one cycle, equal the
closed form for their expected blocks. -/
theorem honest_sum (α γ : ℝ) :
    ∑ x, weight α γ x * honestBlocks x = honestExpected α γ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, honestBlocks,
    honestExpected, Bool.cond_true, Bool.cond_false]
  ring

/-- The expected excess of one cycle, summed over the sixteen combinations of draws. -/
theorem excess_sum (α γ : ℝ) : ∑ x, weight α γ x * excess α x = gain α γ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, excess, attackerBlocks,
    honestBlocks, gain, Bool.cond_true, Bool.cond_false]
  ring

/-- The same statement for the law of the draws. -/
theorem expected_excess {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    FiniteUtility.expected (law hα0 hα1 hγ0 hγ1) (excess α) = gain α γ := by
  show ∑ x, (law hα0 hα1 hγ0 hγ1 x).toReal * excess α x = gain α γ
  simp only [law_toReal]
  exact excess_sum α γ

/-- Honest mining: a block found is published at once, and its expected excess is zero. -/
theorem honest_excess (α : ℝ) : ∑ b, chance α b * (bif b then 1 - α else -α) = 0 := by
  simp only [Fintype.sum_bool, chance, Bool.cond_true, Bool.cond_false]
  ring

/-- The expected excess of one cycle is the pool's expected blocks less its share of the expected
length of the main chain. -/
theorem gain_eq (α γ : ℝ) :
    gain α γ = attackerExpected α γ - α * (attackerExpected α γ + honestExpected α γ) := by
  unfold gain attackerExpected honestExpected
  ring

/-- The deviation is profitable exactly when the share exceeds the threshold,
stated without division. -/
theorem gain_pos_iff_linear {α γ : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 < gain α γ ↔ 1 - γ < α * (2 - γ) := by
  have hpos : 0 < α * (1 - α) := mul_pos h0 (by linarith)
  show 0 < α * (1 - α) * (α * (2 - γ) - (1 - γ)) ↔ 1 - γ < α * (2 - γ)
  constructor
  · intro h
    by_contra hK
    have hK' : α * (2 - γ) - (1 - γ) ≤ 0 := by linarith [not_lt.mp hK]
    nlinarith [mul_nonneg hpos.le (neg_nonneg.mpr hK')]
  · intro h
    exact mul_pos hpos (by linarith)

/-- The threshold: withholding one block beats honest mining exactly when
`α > (1 - γ) / (2 - γ)`. -/
theorem gain_pos_iff {α γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hγ1 : γ ≤ 1) :
    0 < gain α γ ↔ (1 - γ) / (2 - γ) < α := by
  have h2 : 0 < 2 - γ := by linarith
  rw [gain_pos_iff_linear h0 h1, div_lt_iff₀ h2]

/-- At or below the threshold the deviation does not pay. -/
theorem gain_nonpos_iff {α γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hγ1 : γ ≤ 1) :
    gain α γ ≤ 0 ↔ α ≤ (1 - γ) / (2 - γ) := by
  rw [← not_lt, ← not_lt, gain_pos_iff h0 h1 hγ1]

/-- If every honest miner extends the pool's branch in a tie, any share profits. -/
theorem gain_pos_full_tie {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < gain α 1 := by
  refine (gain_pos_iff_linear h0 h1).mpr ?_
  linarith

/-- If no honest miner extends the pool's branch in a tie, the deviation needs a majority. -/
theorem gain_pos_iff_majority {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < gain α 0 ↔ 1 / 2 < α := by
  rw [gain_pos_iff_linear h0 h1]
  constructor <;> intro h <;> linarith

/-- The same threshold as a share: the pool's expected blocks are more than `α`
of the expected main chain exactly when the gain is positive. -/
theorem share_gt_iff {α γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    α < attackerExpected α γ / (attackerExpected α γ + honestExpected α γ) ↔ 0 < gain α γ := by
  have a1 : 0 < 1 - α := by linarith
  have inner : 0 ≤ (1 - α) * (α * 2 + (1 - α) * γ) :=
    mul_nonneg a1.le (add_nonneg (mul_nonneg h0.le (by norm_num)) (mul_nonneg a1.le hγ0))
  have hA : 0 ≤ attackerExpected α γ := by
    show 0 ≤ α * (α * 2 + (1 - α) * (α * 2 + (1 - α) * γ))
    exact mul_nonneg h0.le (add_nonneg (mul_nonneg h0.le (by norm_num)) inner)
  have tail : 0 ≤ α * (1 - α) * (1 - α) * (2 - γ) :=
    mul_nonneg (mul_nonneg (mul_nonneg h0.le a1.le) a1.le) (by linarith)
  have hH : 0 < honestExpected α γ := by
    show 0 < (1 - α) + α * (1 - α) * (1 - α) * (2 - γ)
    linarith
  have total : 0 < attackerExpected α γ + honestExpected α γ := by linarith
  rw [lt_div_iff₀ total, gain_eq]
  constructor <;> intro h <;> linarith

end Dovetail.Consensus.Bitcoin.SelfishMining
