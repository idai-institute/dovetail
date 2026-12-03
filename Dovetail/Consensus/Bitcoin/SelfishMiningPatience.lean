import Dovetail.Consensus.Bitcoin.SelfishMining
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selfish mining: a pool that goes on withholding once it is two blocks ahead.

`SelfishMining` has the pool publish as soon as it holds two blocks. Here it
goes on. While it is at least two blocks ahead every block the honest miners
find will be left off the main chain, and every block the pool finds will be on
it. When the honest miners find a block and the lead is two, the pool publishes
everything; when the lead is more than two it publishes one block and stays
ahead. The pool stops after at most `n` further discoveries and publishes what
it holds. With `n = 0` this is the cycle of `SelfishMining`.

This file is the arithmetic. `stay α n j` is the expected number of further
discoveries before the pool has published everything, starting `j + 2` blocks
ahead with `n` discoveries allowed. The expected excess of the cycle is

  `α (1 - α) (α (2 - γ) - (1 - γ) + α² · stay α n 0)`.

Results, for a share below one half:

* the expected wait grows with the number of discoveries allowed and stays
  below `1 / (1 - 2α)`, which it approaches at a geometric rate;
* so the gain grows with `n`, and some `n` gives a positive gain exactly when
  `α > (1 - γ) / (3 - 2γ)`.

That is the threshold of the strategy with no limit on the lead, reached here
as the limit of strategies whose cycles have bounded length. With `γ = 0` it
is one third, where the cycle of `SelfishMining` needs a majority.

`SelfishMiningDecision` ties these numbers to a decision problem: the gain is
the value of a policy there, and below the threshold no policy in that problem
has a positive value. The assumptions of `SelfishMining` stand: independent
discoveries, fixed difficulty, one pool, one reward per block, `γ` a parameter. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.SelfishMining

/-- Expected number of further discoveries before the pool has published
everything, when it is `j + 2` blocks ahead and stops after `n` discoveries at
the latest. A discovery by the pool raises the lead; one by the honest miners
lowers it, and at a lead of two ends the wait. -/
def stay (α : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, 0 => 1 + α * stay α n 1
  | n + 1, j + 1 => 1 + α * stay α n (j + 2) + (1 - α) * stay α n j

/-- With no further discovery allowed, the expected wait is zero at every lead. -/
theorem stay_zero (α : ℝ) (j : ℕ) : stay α 0 j = 0 := by
  cases j <;> rfl

/-- The recursion at a lead of two: one discovery, after which the wait goes on from a lead of
three if the pool made it and is over if the honest miners did. -/
theorem stay_base (α : ℝ) (n : ℕ) : stay α (n + 1) 0 = 1 + α * stay α n 1 := rfl

/-- The recursion at a lead above two: one discovery, after which the lead is one higher if the
pool made it and one lower if the honest miners did. -/
theorem stay_step (α : ℝ) (n j : ℕ) :
    stay α (n + 1) (j + 1) = 1 + α * stay α n (j + 2) + (1 - α) * stay α n j := rfl

/-- For a share in the unit interval, the expected wait is nonnegative at every limit on
discoveries and every lead. -/
theorem stay_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : ∀ n j, 0 ≤ stay α n j := by
  intro n
  induction n with
  | zero =>
    intro j
    exact le_of_eq (stay_zero α j).symm
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      have up := mul_nonneg h0 (ih 1)
      rw [stay_base α n]
      linarith
    | succ j =>
      have up := mul_nonneg h0 (ih (j + 2))
      have down := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith) (ih j)
      rw [stay_step α n j]
      linarith

/-- Allowing one more discovery never shortens the expected wait. -/
theorem stay_mono {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∀ n j, stay α n j ≤ stay α (n + 1) j := by
  intro n
  induction n with
  | zero =>
    intro j
    rw [stay_zero]
    exact stay_nonneg h0 h1 1 j
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      have up := mul_le_mul_of_nonneg_left (ih 1) h0
      rw [stay_base α n, stay_base α (n + 1)]
      linarith
    | succ j =>
      have up := mul_le_mul_of_nonneg_left (ih (j + 2)) h0
      have down := mul_le_mul_of_nonneg_left (ih j) (show (0 : ℝ) ≤ 1 - α by linarith)
      rw [stay_step α n j, stay_step α (n + 1) j]
      linarith

/-- With one further discovery allowed, the expected wait is one at every lead. -/
theorem stay_one (α : ℝ) (j : ℕ) : stay α 1 j = 1 := by
  cases j with
  | zero =>
    show 1 + α * stay α 0 1 = 1
    rw [stay_zero]
    ring
  | succ j =>
    show 1 + α * stay α 0 (j + 2) + (1 - α) * stay α 0 j = 1
    rw [stay_zero, stay_zero]
    ring

/-- From a lead of two with two further discoveries allowed, the expected wait is `1 + α`. -/
theorem stay_two (α : ℝ) : stay α 2 0 = 1 + α := by
  show 1 + α * stay α 1 1 = 1 + α
  rw [stay_one]
  ring

/-- From a lead of two with three further discoveries allowed, the expected wait is `1 + 2α`. -/
theorem stay_three (α : ℝ) : stay α 3 0 = 1 + 2 * α := by
  have mid : stay α 2 1 = 2 := by
    show 1 + α * stay α 1 2 + (1 - α) * stay α 1 0 = 2
    rw [stay_one, stay_one]
    ring
  show 1 + α * stay α 2 1 = 1 + 2 * α
  rw [mid]
  ring

/-- The expected wait with no limit on the number of discoveries, for a share
below one half: the lead less one, divided by `1 - 2α`. -/
def stayLimit (α : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * (1 - 2 * α)⁻¹

/-- For a share below one half, `1 - 2α` times its inverse is one. -/
theorem inverse_unit {α : ℝ} (half : α < 1 / 2) : (1 - 2 * α) * (1 - 2 * α)⁻¹ = 1 :=
  mul_inv_cancel₀ (show (0 : ℝ) < 1 - 2 * α by linarith).ne'

/-- For a share below one half, the inverse of `1 - 2α` is positive. -/
theorem inverse_pos {α : ℝ} (half : α < 1 / 2) : 0 < (1 - 2 * α)⁻¹ :=
  inv_pos.mpr (by linarith)

/-- With no limit on the number of discoveries, the expected wait from a lead of two is the
inverse of `1 - 2α`. -/
theorem stayLimit_zero (α : ℝ) : stayLimit α 0 = (1 - 2 * α)⁻¹ := by
  show (((0 : ℕ) : ℝ) + 1) * (1 - 2 * α)⁻¹ = (1 - 2 * α)⁻¹
  rw [Nat.cast_zero, zero_add, one_mul]

/-- For a share below one half, the expected wait with no limit on discoveries is nonnegative at
every lead. -/
theorem stayLimit_nonneg {α : ℝ} (half : α < 1 / 2) (j : ℕ) : 0 ≤ stayLimit α j :=
  mul_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) (inverse_pos half).le

/-- For a share below one half, the expected wait with no limit on discoveries satisfies the
recursion of `stay` at a lead of two. -/
theorem stayLimit_base {α : ℝ} (half : α < 1 / 2) :
    stayLimit α 0 = 1 + α * stayLimit α 1 := by
  have unit := inverse_unit half
  show (((0 : ℕ) : ℝ) + 1) * (1 - 2 * α)⁻¹ =
    1 + α * ((((1 : ℕ) : ℝ) + 1) * (1 - 2 * α)⁻¹)
  rw [Nat.cast_zero, Nat.cast_one]
  linarith

/-- For a share below one half, the expected wait with no limit on discoveries satisfies the
recursion of `stay` at every lead above two. -/
theorem stayLimit_step {α : ℝ} (half : α < 1 / 2) (j : ℕ) :
    stayLimit α (j + 1) = 1 + α * stayLimit α (j + 2) + (1 - α) * stayLimit α j := by
  have unit := inverse_unit half
  show (((j + 1 : ℕ) : ℝ) + 1) * (1 - 2 * α)⁻¹ =
    1 + α * ((((j + 2 : ℕ) : ℝ) + 1) * (1 - 2 * α)⁻¹) +
      (1 - α) * (((j : ℝ) + 1) * (1 - 2 * α)⁻¹)
  push_cast
  linarith

/-- The expected wait never exceeds the wait with no limit. -/
theorem stay_le {α : ℝ} (h0 : 0 ≤ α) (half : α < 1 / 2) :
    ∀ n j, stay α n j ≤ stayLimit α j := by
  intro n
  induction n with
  | zero =>
    intro j
    rw [stay_zero]
    exact stayLimit_nonneg half j
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      have up := mul_le_mul_of_nonneg_left (ih 1) h0
      rw [stay_base α n, stayLimit_base half]
      linarith
    | succ j =>
      have up := mul_le_mul_of_nonneg_left (ih (j + 2)) h0
      have down := mul_le_mul_of_nonneg_left (ih j) (show (0 : ℝ) ≤ 1 - α by linarith)
      rw [stay_step α n j, stayLimit_step half j]
      linarith

/-- A power grows at least linearly. -/
theorem linear_le_pow (a : ℝ) (large : 1 ≤ a) (j : ℕ) :
    1 + ((j : ℝ) + 1) * (a - 1) ≤ a ^ (j + 1) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, pow_one]
    linarith
  | succ j ih =>
    have nonneg : 0 ≤ a := by linarith
    have scaled := mul_le_mul_of_nonneg_right ih nonneg
    have square : 0 ≤ ((j : ℝ) + 1) * ((a - 1) * (a - 1)) :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) (mul_self_nonneg (a - 1))
    have expanded : a ^ (j + 1 + 1) = a ^ (j + 1) * a := pow_succ a (j + 1)
    rw [expanded]
    push_cast
    linarith

/-- The distance to the wait with no limit shrinks geometrically, given a
weight `l` on the lead and a rate `θ` that fit the walk. -/
theorem gap_bound {α l θ C : ℝ} (h0 : 0 ≤ α) (half : α < 1 / 2) (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (hl : 0 ≤ l) (rate : α * l * l + (1 - α) ≤ θ * l)
    (initial : ∀ j, stayLimit α j ≤ C * l ^ (j + 1)) :
    ∀ n j, stayLimit α j - stay α n j ≤ C * l ^ (j + 1) * θ ^ n := by
  have h1 : (0 : ℝ) ≤ 1 - α := by linarith
  intro n
  induction n with
  | zero =>
    intro j
    rw [stay_zero, sub_zero, pow_zero, mul_one]
    exact initial j
  | succ n ih =>
    intro j
    have scale : 0 ≤ C * θ ^ n := mul_nonneg hC (pow_nonneg hθ n)
    cases j with
    | zero =>
      have parts : stayLimit α 0 - stay α (n + 1) 0 = α * (stayLimit α 1 - stay α n 1) := by
        rw [stayLimit_base half, stay_base α n]
        ring
      have inner := mul_le_mul_of_nonneg_left (ih 1) h0
      have narrow : α * l * l ≤ θ * l := by linarith
      have outer := mul_le_mul_of_nonneg_left narrow scale
      have gather : α * (C * l ^ (1 + 1) * θ ^ n) = C * θ ^ n * (α * l * l) := by ring
      have finish : C * θ ^ n * (θ * l) = C * l ^ (0 + 1) * θ ^ (n + 1) := by ring
      rw [parts]
      linarith
    | succ j =>
      have parts : stayLimit α (j + 1) - stay α (n + 1) (j + 1) =
          α * (stayLimit α (j + 2) - stay α n (j + 2)) +
            (1 - α) * (stayLimit α j - stay α n j) := by
        rw [stayLimit_step half j, stay_step α n j]
        ring
      have up := mul_le_mul_of_nonneg_left (ih (j + 2)) h0
      have down := mul_le_mul_of_nonneg_left (ih j) h1
      have mass : 0 ≤ C * θ ^ n * l ^ (j + 1) := mul_nonneg scale (pow_nonneg hl (j + 1))
      have outer := mul_le_mul_of_nonneg_left rate mass
      have gather : α * (C * l ^ (j + 2 + 1) * θ ^ n) + (1 - α) * (C * l ^ (j + 1) * θ ^ n) =
          C * θ ^ n * l ^ (j + 1) * (α * l * l + (1 - α)) := by ring
      have finish : C * θ ^ n * l ^ (j + 1) * (θ * l) =
          C * l ^ (j + 1 + 1) * θ ^ (n + 1) := by ring
      rw [parts]
      linarith

/-- With enough discoveries allowed, the expected wait from a lead of two
exceeds any number below `1 / (1 - 2α)`. -/
theorem exists_stay_gt {α : ℝ} (h0 : 0 < α) (half : α < 1 / 2) (x : ℝ)
    (below : x < (1 - 2 * α)⁻¹) : ∃ n, x < stay α n 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - 2 * α)⁻¹ := ⟨_, rfl⟩
  obtain ⟨l, hlDef⟩ : ∃ l : ℝ, l = (2 * α)⁻¹ := ⟨_, rfl⟩
  have unit : (1 - 2 * α) * c = 1 := by
    rw [hc]
    exact inverse_unit half
  have cpos : 0 < c := by
    rw [hc]
    exact inverse_pos half
  have two : 2 * α * l = 1 := by
    rw [hlDef]
    exact mul_inv_cancel₀ (show (0 : ℝ) < 2 * α by linarith).ne'
  have lpos : 0 < l := by
    rw [hlDef]
    exact inv_pos.mpr (by linarith)
  have lbig : 1 ≤ l := by
    have grow := mul_le_mul_of_nonneg_right (show 2 * α ≤ 1 by linarith) lpos.le
    linarith
  have θ0 : (0 : ℝ) ≤ 1 / 2 + 2 * α * (1 - α) := by
    have product := mul_nonneg h0.le (show (0 : ℝ) ≤ 1 - α by linarith)
    linarith
  have θ1 : 1 / 2 + 2 * α * (1 - α) < 1 := by
    have square := mul_pos (show (0 : ℝ) < 1 - 2 * α by linarith)
      (show (0 : ℝ) < 1 - 2 * α by linarith)
    linarith
  have hC : 0 ≤ 2 * α * c * c :=
    mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 * α by linarith) cpos.le) cpos.le
  have rate : α * l * l + (1 - α) ≤ (1 / 2 + 2 * α * (1 - α)) * l := by
    have a1 : α * l = 1 / 2 := by linarith
    have a2 : α * l * l = 1 / 2 * l := by rw [a1]
    have a3 : 2 * α * (1 - α) * l = (1 - α) * (2 * α * l) := by ring
    rw [two, mul_one] at a3
    linarith
  have key : 2 * α * c * c * (l - 1) = c := by
    have e1 : 2 * α * c * c * (l - 1) = c * c * (2 * α * l) - 2 * α * c * c := by ring
    have e2 : c * c - 2 * α * c * c = c * ((1 - 2 * α) * c) := by ring
    rw [e1, two, mul_one, e2, unit, mul_one]
  have initial : ∀ j, stayLimit α j ≤ 2 * α * c * c * l ^ (j + 1) := by
    intro j
    have bernoulli := linear_le_pow l lbig j
    have scaled := mul_le_mul_of_nonneg_left bernoulli hC
    have same : stayLimit α j = 2 * α * c * c * (((j : ℝ) + 1) * (l - 1)) := by
      have regroup : 2 * α * c * c * (((j : ℝ) + 1) * (l - 1)) =
          ((j : ℝ) + 1) * (2 * α * c * c * (l - 1)) := by ring
      show ((j : ℝ) + 1) * (1 - 2 * α)⁻¹ = 2 * α * c * c * (((j : ℝ) + 1) * (l - 1))
      rw [regroup, key, hc]
    rw [same]
    linarith
  have gap := gap_bound h0.le half θ0 hC lpos.le rate initial
  have room : 0 < c - x := by
    rw [hc]
    linarith
  have denominator : 0 < 2 * α * c * c * l + 1 := by
    have product := mul_nonneg hC lpos.le
    linarith
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (div_pos room denominator) θ1
  rw [lt_div_iff₀ denominator] at small
  have at0 := gap n 0
  rw [stayLimit_zero, zero_add, pow_one, ← hc] at at0
  have power : 0 ≤ (1 / 2 + 2 * α * (1 - α)) ^ n := pow_nonneg θ0 n
  refine ⟨n, ?_⟩
  linarith

/-- Expected excess of a cycle in which the pool, once two blocks ahead, goes
on for at most `n` further discoveries. -/
def patientGain (α γ : ℝ) (n : ℕ) : ℝ :=
  α * (1 - α) * (α * (2 - γ) - (1 - γ) + α * α * stay α n 0)

/-- With no further discovery allowed this is the cycle of `SelfishMining`. -/
theorem patientGain_zero (α γ : ℝ) : patientGain α γ 0 = gain α γ := by
  show α * (1 - α) * (α * (2 - γ) - (1 - γ) + α * α * stay α 0 0) =
    α * (1 - α) * (α * (2 - γ) - (1 - γ))
  rw [stay_zero]
  ring

/-- Allowing one more discovery never lowers the gain. -/
theorem patientGain_mono {α : ℝ} (γ : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (n : ℕ) :
    patientGain α γ n ≤ patientGain α γ (n + 1) := by
  have grow := stay_mono h0 h1 n 0
  have front : 0 ≤ α * (1 - α) * (α * α) :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (mul_self_nonneg α)
  have scaled := mul_le_mul_of_nonneg_left grow front
  show α * (1 - α) * (α * (2 - γ) - (1 - γ) + α * α * stay α n 0) ≤
    α * (1 - α) * (α * (2 - γ) - (1 - γ) + α * α * stay α (n + 1) 0)
  linarith

/-- If a positive number times `x` is positive, then `x` is positive. -/
theorem pos_of_scaled {a x : ℝ} (ha : 0 < a) (h : 0 < a * x) : 0 < x := by
  by_contra neg
  have flip := mul_nonneg ha.le (neg_nonneg.mpr (not_lt.mp neg))
  linarith

/-- The algebra behind the threshold. With `c` the inverse of `1 - 2α`, the bracket of the
patient gain with the unlimited wait in place of the bounded one, multiplied by `1 - 2α`, equals
`(1 - α) (α (3 - 2γ) - (1 - γ))`. -/
theorem limit_identity {α γ c : ℝ} (unit : (1 - 2 * α) * c = 1) :
    (α * (2 - γ) - (1 - γ) + α * α * c) * (1 - 2 * α) =
      (1 - α) * (α * (3 - 2 * γ) - (1 - γ)) := by
  have scaled : α * α * c * (1 - 2 * α) = α * α := by
    have regroup : α * α * c * (1 - 2 * α) = α * α * ((1 - 2 * α) * c) := by ring
    rw [regroup, unit, mul_one]
  linarith

/-- The threshold of the patient pool, without division: for a share below one
half, some number of further discoveries gives a positive gain exactly when
`1 - γ < α (3 - 2γ)`. -/
theorem patient_pos_iff_linear {α γ : ℝ} (h0 : 0 < α) (half : α < 1 / 2) :
    (∃ n, 0 < patientGain α γ n) ↔ 1 - γ < α * (3 - 2 * γ) := by
  have unit := inverse_unit half
  have front : 0 < α * (1 - α) := mul_pos h0 (by linarith)
  have width : (0 : ℝ) < 1 - 2 * α := by linarith
  have identity := limit_identity (γ := γ) unit
  constructor
  · rintro ⟨n, pos⟩
    have unfolded : 0 < α * (1 - α) * (α * (2 - γ) - (1 - γ) + α * α * stay α n 0) := pos
    have inner := pos_of_scaled front unfolded
    have bound := stay_le h0.le half n 0
    rw [stayLimit_zero] at bound
    have lifted := mul_le_mul_of_nonneg_left bound (mul_self_nonneg α)
    have limit : 0 < α * (2 - γ) - (1 - γ) + α * α * (1 - 2 * α)⁻¹ := by linarith
    have product := mul_pos limit width
    rw [identity] at product
    have core := pos_of_scaled (show (0 : ℝ) < 1 - α by linarith) product
    linarith
  · intro above
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = α * (2 - γ) - (1 - γ) + α * α * (1 - 2 * α)⁻¹ := ⟨_, rfl⟩
    have product : 0 < (1 - α) * (α * (3 - 2 * γ) - (1 - γ)) :=
      mul_pos (by linarith) (by linarith)
    rw [← identity, ← hX, mul_comm X (1 - 2 * α)] at product
    have Xpos : 0 < X := pos_of_scaled width product
    obtain ⟨n, near⟩ := exists_stay_gt h0 half ((1 - 2 * α)⁻¹ - X) (by linarith)
    refine ⟨n, ?_⟩
    have square : 0 < α * α := mul_pos h0 h0
    have small : α * α ≤ 1 := by
      have shrink := mul_le_mul_of_nonneg_left (show α ≤ 1 by linarith) h0.le
      linarith
    have lifted := mul_lt_mul_of_pos_left near square
    have capped := mul_le_mul_of_nonneg_right small Xpos.le
    show 0 < α * (1 - α) * (α * (2 - γ) - (1 - γ) + α * α * stay α n 0)
    refine mul_pos front ?_
    linarith

/-- The threshold of the patient pool: for a share below one half, some number
of further discoveries gives a positive gain exactly when
`α > (1 - γ) / (3 - 2γ)`. -/
theorem patient_pos_iff {α γ : ℝ} (h0 : 0 < α) (half : α < 1 / 2) (hγ1 : γ ≤ 1) :
    (∃ n, 0 < patientGain α γ n) ↔ (1 - γ) / (3 - 2 * γ) < α := by
  have wide : 0 < 3 - 2 * γ := by linarith
  rw [patient_pos_iff_linear h0 half, div_lt_iff₀ wide]

/-- At or below the threshold no number of further discoveries pays. -/
theorem patient_never {α γ : ℝ} (h0 : 0 < α) (half : α < 1 / 2)
    (safe : α * (3 - 2 * γ) ≤ 1 - γ) (n : ℕ) : patientGain α γ n ≤ 0 := by
  by_contra pos
  have above := (patient_pos_iff_linear h0 half).mp ⟨n, not_le.mp pos⟩
  linarith

/-- If no honest miner extends the pool's branch in a tie, the patient pool
profits from one third of the hash power. -/
theorem patient_pos_iff_third {α : ℝ} (h0 : 0 < α) (half : α < 1 / 2) :
    (∃ n, 0 < patientGain α 0 n) ↔ 1 / 3 < α := by
  rw [patient_pos_iff_linear h0 half]
  constructor <;> intro h <;> linarith

/-- With a share of three tenths and a tie-breaking fraction of one half,
publishing at two blocks loses and allowing one further discovery gains. -/
theorem patient_instance :
    gain (3 / 10) (1 / 2) < 0 ∧ 0 < patientGain (3 / 10) (1 / 2) 1 := by
  refine ⟨?_, ?_⟩
  · show (3 / 10 : ℝ) * (1 - 3 / 10) * (3 / 10 * (2 - 1 / 2) - (1 - 1 / 2)) < 0
    norm_num
  · show (0 : ℝ) < 3 / 10 * (1 - 3 / 10) *
      (3 / 10 * (2 - 1 / 2) - (1 - 1 / 2) + 3 / 10 * (3 / 10) * stay (3 / 10) 1 0)
    rw [stay_one]
    norm_num

/-- With a share of twenty-seven hundredths and a tie-breaking fraction of one
half, one or two further discoveries still lose and three gain. -/
theorem patient_instance_three :
    patientGain (27 / 100) (1 / 2) 1 < 0 ∧ patientGain (27 / 100) (1 / 2) 2 < 0 ∧
      0 < patientGain (27 / 100) (1 / 2) 3 := by
  refine ⟨?_, ?_, ?_⟩
  · show (27 / 100 : ℝ) * (1 - 27 / 100) * (27 / 100 * (2 - 1 / 2) - (1 - 1 / 2) +
      27 / 100 * (27 / 100) * stay (27 / 100) 1 0) < 0
    rw [stay_one]
    norm_num
  · show (27 / 100 : ℝ) * (1 - 27 / 100) * (27 / 100 * (2 - 1 / 2) - (1 - 1 / 2) +
      27 / 100 * (27 / 100) * stay (27 / 100) 2 0) < 0
    rw [stay_two]
    norm_num
  · show (0 : ℝ) < 27 / 100 * (1 - 27 / 100) * (27 / 100 * (2 - 1 / 2) - (1 - 1 / 2) +
      27 / 100 * (27 / 100) * stay (27 / 100) 3 0)
    rw [stay_three]
    norm_num

end Dovetail.Consensus.Bitcoin.SelfishMining
