import Dovetail.Prelude
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A constant-product pool with a fee, over the rationals.

A swap of `a` units into a reserve `x` returns `r a y / (x + r a)` units from the
other reserve `y`, where `r` is one minus the fee. The whole input joins the
pool, so the fee stays in it. Liquidity is added and removed in the pool's
current ratio against shares.

This file is the algebra only: the product of the reserves never falls, a swap
returns less than the reserve and no more than the spot price allows, a round
trip returns no more than was put in, deposits and withdrawals keep every
share's claim, and reserves whose product has not fallen are worth at least as
much at the old price. The interface, accounts and incentive results are built
on it elsewhere. Arithmetic is exact; a pool that rounds is a separate matter. -/
namespace Dovetail.Finance.MarketMaker

variable {r x y a b : ℚ}

/-- Output of a swap of `a` into reserve `x` against reserve `y`. -/
def output (r x y a : ℚ) : ℚ := r * a * y / (x + r * a)

/-- With a nonnegative fee factor, a positive input reserve and a nonnegative input, the
denominator of a swap's output is positive. -/
theorem denominator_pos (hr : 0 ≤ r) (hx : 0 < x) (ha : 0 ≤ a) : 0 < x + r * a :=
  add_pos_of_pos_of_nonneg hx (mul_nonneg hr ha)

/-- For a nonzero rational `c`, `c` times `n / c` is `n`. -/
theorem mul_div_self {c : ℚ} (hc : c ≠ 0) (n : ℚ) : c * (n / c) = n := by
  rw [mul_comm, div_mul_cancel₀ _ hc]

/-- With a nonnegative fee factor, a positive input reserve, a nonnegative output reserve and a
nonnegative input, a swap's output is nonnegative. -/
theorem output_nonneg (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    0 ≤ output r x y a := by
  show 0 ≤ r * a * y / (x + r * a)
  exact div_nonneg (mul_nonneg (mul_nonneg hr ha) hy) (denominator_pos hr hx ha).le

/-- What remains in the output reserve after a swap. -/
theorem remaining (hr : 0 ≤ r) (hx : 0 < x) (ha : 0 ≤ a) :
    y - output r x y a = x * y / (x + r * a) := by
  have hd : x + r * a ≠ 0 := (denominator_pos hr hx ha).ne'
  show y - r * a * y / (x + r * a) = x * y / (x + r * a)
  rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

/-- A swap never empties the output reserve. -/
theorem output_lt (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) : output r x y a < y := by
  have left := remaining (y := y) hr hx ha
  have pos : 0 < x * y / (x + r * a) := div_pos (mul_pos hx hy) (denominator_pos hr hx ha)
  linarith

/-- The product of the reserves does not fall. -/
theorem product_le (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    x * y ≤ (x + a) * (y - output r x y a) := by
  have hd := denominator_pos hr0 hx ha
  rw [remaining hr0 hx ha, ← mul_div_assoc, le_div_iff₀ hd]
  nlinarith [mul_nonneg (mul_nonneg hx.le hy) (mul_nonneg ha (sub_nonneg.mpr hr1))]

/-- Without a fee the product is exactly conserved. -/
theorem product_eq (hx : 0 < x) (ha : 0 ≤ a) : (x + a) * (y - output 1 x y a) = x * y := by
  have hd : x + 1 * a ≠ 0 := (denominator_pos zero_le_one hx ha).ne'
  rw [remaining zero_le_one hx ha, ← mul_div_assoc, div_eq_iff hd]
  ring

/-- A swap never beats the spot price `y / x`. -/
theorem output_le_spot (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    output r x y a * x ≤ a * y := by
  have hd := denominator_pos hr0 hx ha
  show r * a * y / (x + r * a) * x ≤ a * y
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha hy) hx.le) (sub_nonneg.mpr hr1),
    mul_nonneg (mul_nonneg hr0 (mul_self_nonneg a)) hy]

/-- A larger input returns at least as much. -/
theorem output_mono (hr0 : 0 ≤ r) (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) :
    output r x y a ≤ output r x y b := by
  have hda := denominator_pos hr0 hx ha
  have hdb := denominator_pos hr0 hx (le_trans ha hab)
  show r * a * y / (x + r * a) ≤ r * b * y / (x + r * b)
  rw [div_le_div_iff₀ hda hdb]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hr0 hy) hx.le) (sub_nonneg.mpr hab)]

/-- Reserves whose product has not fallen are worth at least as much at the old
price `y / x`. Stated without division: multiply the value `p x' + y'` by `x`. -/
theorem aligned_value {x' y' : ℚ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (product : x * y ≤ x' * y') : 2 * (x * y) ≤ y * x' + x * y' := by
  by_contra h
  have below : y * x' + x * y' < 2 * (x * y) := not_le.mp h
  have xy : 0 < x * y := mul_pos hx hy
  have low : 0 < y * x' + x * y' := add_pos (mul_pos hy hx') (mul_pos hx hy')
  have gap : 0 < (2 * (x * y) - (y * x' + x * y')) * ((y * x' + x * y') + 2 * (x * y)) :=
    mul_pos (sub_pos.mpr below) (by linarith)
  have squares : (y * x' + x * y') * (y * x' + x * y') < 2 * (x * y) * (2 * (x * y)) := by
    nlinarith [gap]
  have means : 4 * ((x * y) * (x' * y')) ≤ (y * x' + x * y') * (y * x' + x * y') := by
    nlinarith [mul_self_nonneg (y * x' - x * y')]
  have scaled : (x * y) * (x * y) ≤ (x * y) * (x' * y') :=
    mul_le_mul_of_nonneg_left product xy.le
  nlinarith [squares, means, scaled]

/-- The pool: both reserves and the total of shares. -/
structure Pool where
  first : ℚ
  second : ℚ
  shares : ℚ

namespace Pool
variable {p : Pool} {d q : ℚ}

def Valid (p : Pool) : Prop := 0 < p.first ∧ 0 < p.second ∧ 0 < p.shares

/-- Swap `a` of the first token for the second. -/
def sellFirst (r : ℚ) (p : Pool) (a : ℚ) : Pool :=
  ⟨p.first + a, p.second - output r p.first p.second a, p.shares⟩

/-- Swap `b` of the second token for the first. -/
def sellSecond (r : ℚ) (p : Pool) (b : ℚ) : Pool :=
  ⟨p.first - output r p.second p.first b, p.second + b, p.shares⟩

/-- Deposit `d` of the first token and the matching amount of the second. -/
def deposit (p : Pool) (d : ℚ) : Pool :=
  ⟨p.first + d, p.second + d * p.second / p.first, p.shares + d * p.shares / p.first⟩

/-- Redeem `q` shares for a proportional part of both reserves. -/
def withdraw (p : Pool) (q : ℚ) : Pool :=
  ⟨p.first - q * p.first / p.shares, p.second - q * p.second / p.shares, p.shares - q⟩

/-- The product of the reserves per share squared. -/
def perShare (p : Pool) : ℚ := p.first * p.second / (p.shares * p.shares)

/-- With a nonnegative fee factor, selling a nonnegative amount of the first token into a valid
pool leaves a valid pool. -/
theorem sellFirst_valid (hr : 0 ≤ r) (valid : p.Valid) (ha : 0 ≤ a) : (p.sellFirst r a).Valid := by
  refine ⟨?_, ?_, valid.2.2⟩
  · show 0 < p.first + a
    linarith [valid.1]
  · show 0 < p.second - output r p.first p.second a
    linarith [output_lt hr valid.1 valid.2.1 ha]

/-- With a nonnegative fee factor, selling a nonnegative amount of the second token into a valid
pool leaves a valid pool. -/
theorem sellSecond_valid (hr : 0 ≤ r) (valid : p.Valid) (hb : 0 ≤ b) :
    (p.sellSecond r b).Valid := by
  refine ⟨?_, ?_, valid.2.2⟩
  · show 0 < p.first - output r p.second p.first b
    linarith [output_lt hr valid.2.1 valid.1 hb]
  · show 0 < p.second + b
    linarith [valid.2.1]

/-- With the fee factor in the unit interval, selling a nonnegative amount of the first token
into a valid pool does not lower the product of the reserves. -/
theorem sellFirst_product (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (valid : p.Valid) (ha : 0 ≤ a) :
    p.first * p.second ≤ (p.sellFirst r a).first * (p.sellFirst r a).second :=
  product_le hr0 hr1 valid.1 valid.2.1.le ha

/-- With the fee factor in the unit interval, selling a nonnegative amount of the second token
into a valid pool does not lower the product of the reserves. -/
theorem sellSecond_product (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (valid : p.Valid) (hb : 0 ≤ b) :
    p.first * p.second ≤ (p.sellSecond r b).first * (p.sellSecond r b).second := by
  have h := product_le hr0 hr1 valid.2.1 valid.1.le hb
  show p.first * p.second ≤ (p.first - output r p.second p.first b) * (p.second + b)
  calc p.first * p.second = p.second * p.first := mul_comm _ _
    _ ≤ (p.second + b) * (p.first - output r p.second p.first b) := h
    _ = (p.first - output r p.second p.first b) * (p.second + b) := mul_comm _ _

/-- A nonnegative deposit into a valid pool leaves a valid pool. -/
theorem deposit_valid (valid : p.Valid) (hd : 0 ≤ d) : (p.deposit d).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 < p.first + d
    linarith [valid.1]
  · show 0 < p.second + d * p.second / p.first
    linarith [valid.2.1, div_nonneg (mul_nonneg hd valid.2.1.le) valid.1.le]
  · show 0 < p.shares + d * p.shares / p.first
    linarith [valid.2.2, div_nonneg (mul_nonneg hd valid.2.2.le) valid.1.le]

/-- Redeeming fewer shares than a valid pool has issued leaves a valid pool. -/
theorem withdraw_valid (valid : p.Valid) (hq : q < p.shares) : (p.withdraw q).Valid := by
  have part : ∀ {z : ℚ}, 0 < z → q * z / p.shares < z := by
    intro z hz
    rw [div_lt_iff₀ valid.2.2]
    nlinarith [mul_pos hz (sub_pos.mpr hq)]
  refine ⟨?_, ?_, ?_⟩
  · show 0 < p.first - q * p.first / p.shares
    linarith [part valid.1]
  · show 0 < p.second - q * p.second / p.shares
    linarith [part valid.2.1]
  · show 0 < p.shares - q
    linarith

/-- A deposit keeps the ratio of the reserves. -/
theorem deposit_ratio (valid : p.Valid) (d : ℚ) :
    (p.deposit d).second * p.first = p.second * (p.deposit d).first := by
  show (p.second + d * p.second / p.first) * p.first = p.second * (p.first + d)
  rw [add_mul, div_mul_cancel₀ _ valid.1.ne']
  ring

/-- A withdrawal keeps the ratio of the reserves. -/
theorem withdraw_ratio (p : Pool) (q : ℚ) :
    (p.withdraw q).second * p.first = p.second * (p.withdraw q).first := by
  show (p.second - q * p.second / p.shares) * p.first =
    p.second * (p.first - q * p.first / p.shares)
  ring

/-- A deposit into a valid pool keeps each share's claim on the first reserve: the reserve and
the shares grow in the same proportion. -/
theorem deposit_first_claim (valid : p.Valid) (d : ℚ) :
    (p.deposit d).first * p.shares = p.first * (p.deposit d).shares := by
  show (p.first + d) * p.shares = p.first * (p.shares + d * p.shares / p.first)
  rw [mul_add, mul_div_self valid.1.ne']
  ring

/-- A deposit keeps each share's claim on the second reserve: the reserve and the shares grow in
the same proportion. -/
theorem deposit_second_claim (p : Pool) (d : ℚ) :
    (p.deposit d).second * p.shares = p.second * (p.deposit d).shares := by
  show (p.second + d * p.second / p.first) * p.shares =
    p.second * (p.shares + d * p.shares / p.first)
  ring

/-- Redeeming shares from a valid pool keeps each remaining share's claim on the first reserve:
the reserve and the shares shrink in the same proportion. -/
theorem withdraw_first_claim (valid : p.Valid) (q : ℚ) :
    (p.withdraw q).first * p.shares = p.first * (p.withdraw q).shares := by
  show (p.first - q * p.first / p.shares) * p.shares = p.first * (p.shares - q)
  rw [sub_mul, div_mul_cancel₀ _ valid.2.2.ne']
  ring

/-- Redeeming shares from a valid pool keeps each remaining share's claim on the second reserve:
the reserve and the shares shrink in the same proportion. -/
theorem withdraw_second_claim (valid : p.Valid) (q : ℚ) :
    (p.withdraw q).second * p.shares = p.second * (p.withdraw q).shares := by
  show (p.second - q * p.second / p.shares) * p.shares = p.second * (p.shares - q)
  rw [sub_mul, div_mul_cancel₀ _ valid.2.2.ne']
  ring

/-- Pools in which each share has the same claim on both reserves have the same
product per share squared. -/
theorem perShare_eq_of_claims {p' : Pool} (hp : 0 < p.shares) (hp' : 0 < p'.shares)
    (first : p'.first * p.shares = p.first * p'.shares)
    (second : p'.second * p.shares = p.second * p'.shares) : p'.perShare = p.perShare := by
  show p'.first * p'.second / (p'.shares * p'.shares) =
    p.first * p.second / (p.shares * p.shares)
  rw [div_eq_div_iff (mul_pos hp' hp').ne' (mul_pos hp hp).ne']
  calc p'.first * p'.second * (p.shares * p.shares)
      = (p'.first * p.shares) * (p'.second * p.shares) := by ring
    _ = (p.first * p'.shares) * (p.second * p'.shares) := by rw [first, second]
    _ = p.first * p.second * (p'.shares * p'.shares) := by ring

/-- A nonnegative deposit into a valid pool leaves the product of the reserves per share squared
unchanged. -/
theorem deposit_perShare (valid : p.Valid) (hd : 0 ≤ d) : (p.deposit d).perShare = p.perShare :=
  perShare_eq_of_claims valid.2.2 (deposit_valid valid hd).2.2 (deposit_first_claim valid d)
    (deposit_second_claim p d)

/-- Redeeming fewer shares than a valid pool has issued leaves the product of the reserves per
share squared unchanged. -/
theorem withdraw_perShare (valid : p.Valid) (hq : q < p.shares) :
    (p.withdraw q).perShare = p.perShare :=
  perShare_eq_of_claims valid.2.2 (withdraw_valid valid hq).2.2 (withdraw_first_claim valid q)
    (withdraw_second_claim valid q)

/-- With the fee factor in the unit interval, selling a nonnegative amount of the first token
into a valid pool does not lower the product of the reserves per share squared. -/
theorem sellFirst_perShare (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (valid : p.Valid) (ha : 0 ≤ a) :
    p.perShare ≤ (p.sellFirst r a).perShare := by
  show p.first * p.second / (p.shares * p.shares) ≤
    (p.sellFirst r a).first * (p.sellFirst r a).second / (p.shares * p.shares)
  exact (div_le_div_iff_of_pos_right (mul_pos valid.2.2 valid.2.2)).mpr
    (sellFirst_product hr0 hr1 valid ha)

/-- With the fee factor in the unit interval, selling a nonnegative amount of the second token
into a valid pool does not lower the product of the reserves per share squared. -/
theorem sellSecond_perShare (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (valid : p.Valid) (hb : 0 ≤ b) :
    p.perShare ≤ (p.sellSecond r b).perShare := by
  show p.first * p.second / (p.shares * p.shares) ≤
    (p.sellSecond r b).first * (p.sellSecond r b).second / (p.shares * p.shares)
  exact (div_le_div_iff_of_pos_right (mul_pos valid.2.2 valid.2.2)).mpr
    (sellSecond_product hr0 hr1 valid hb)

/-- A round trip returns no more than was put in: swap `a` of the first token,
then swap the proceeds straight back. -/
theorem round_trip (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (valid : p.Valid) (ha : 0 ≤ a) :
    output r (p.sellFirst r a).second (p.sellFirst r a).first (output r p.first p.second a) ≤
      a := by
  have there := sellFirst_valid hr0 valid ha
  have received := output_nonneg hr0 valid.1 valid.2.1.le ha
  have k1 := sellFirst_product hr0 hr1 valid ha
  have k2 := sellSecond_product hr0 hr1 there received
  have restored : ((p.sellFirst r a).sellSecond r (output r p.first p.second a)).second =
      p.second := by
    show p.second - output r p.first p.second a + output r p.first p.second a = p.second
    ring
  rw [restored] at k2
  have chain := le_trans k1 k2
  have final : p.first ≤
      ((p.sellFirst r a).sellSecond r (output r p.first p.second a)).first :=
    le_of_mul_le_mul_right chain valid.2.1
  have shape : ((p.sellFirst r a).sellSecond r (output r p.first p.second a)).first =
      p.first + a - output r (p.sellFirst r a).second (p.sellFirst r a).first
        (output r p.first p.second a) := rfl
  rw [shape] at final
  linarith

end Pool
end Dovetail.Finance.MarketMaker
