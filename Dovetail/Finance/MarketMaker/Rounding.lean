import Dovetail.Finance.MarketMaker.Aligned
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor

/-! A market maker that rounds.

The pool of the earlier files divides exactly. A deployed pool holds whole
units and has to round every division. This file gives a second handler for the
same interface and the same ledger. It accepts whole amounts only and rounds
every division against the caller: what a swap or a withdrawal pays out is
rounded down, the shares a deposit earns are rounded down, and the second
token a deposit must bring is rounded up.

The mathematics is one observation. A step that pays the caller no more than
the exact pool would, and takes no less, keeps the whole invariant: tokens are
conserved, the pool stays valid, no balance is negative, and the product per
share squared does not fall. Which way a division is rounded is all that
matters, not by how much.

* The rounding handler keeps the invariant after every client program, so the
  results proved from the invariant hold for it unchanged: no free extraction,
  and no gain at an aligned external price.
* Every amount in the ledger stays a whole number.
* A swap returns the exact output rounded down, which is the quotient
  `n a y / (d x + n a)` of whole numbers when the fee keeps `n / d`. It is never
  more than the exact pool pays in the same state, and less by under one unit.
* The other direction fails. With no fee, any payout above the exact output
  lowers the product, and rounding up lets a round trip take tokens out of the
  pool for nothing.
* A swap whose exact output is under one unit returns nothing and still takes
  the input. The stated minimum is the caller's protection.

The comparison with the exact pool is made state by state. After a swap the two
pools differ, so this is not a refinement of one service by the other. -/
noncomputable section
namespace Dovetail.Finance.MarketMaker
open scoped BigOperators
open Dovetail.Protocol

variable {k : ℕ} {r a b d e q u v o m T1 T2 L F : ℚ}

namespace Pool

/-- If no share's claim on either reserve has fallen, the product per share
squared has not fallen. -/
theorem perShare_le_of_claims {p p' : Pool} (valid : p.Valid) (valid' : p'.Valid)
    (first : p.first * p'.shares ≤ p'.first * p.shares)
    (second : p.second * p'.shares ≤ p'.second * p.shares) : p.perShare ≤ p'.perShare := by
  show p.first * p.second / (p.shares * p.shares) ≤
    p'.first * p'.second / (p'.shares * p'.shares)
  rw [div_le_div_iff₀ (mul_pos valid.2.2 valid.2.2) (mul_pos valid'.2.2 valid'.2.2)]
  have both : (p.first * p'.shares) * (p.second * p'.shares) ≤
      (p'.first * p.shares) * (p'.second * p.shares) :=
    mul_le_mul first second (mul_nonneg valid.2.1.le valid'.2.2.le)
      (mul_nonneg valid'.1.le valid.2.2.le)
  calc p.first * p.second * (p'.shares * p'.shares)
      = (p.first * p'.shares) * (p.second * p'.shares) := by ring
    _ ≤ (p'.first * p.shares) * (p'.second * p.shares) := both
    _ = p'.first * p'.second * (p.shares * p.shares) := by ring

end Pool

namespace Ledger
variable {s : Ledger k} {who : Fin k}

/-- Take `a` of the first token from an account and pay it `o` of the second. -/
def payFirst (s : Ledger k) (who : Fin k) (a o : ℚ) : Ledger k where
  pool := ⟨s.pool.first + a, s.pool.second - o, s.pool.shares⟩
  first := credit s.first who (-a)
  second := credit s.second who o
  stake := s.stake

/-- Take `b` of the second token from an account and pay it `o` of the first. -/
def paySecond (s : Ledger k) (who : Fin k) (b o : ℚ) : Ledger k where
  pool := ⟨s.pool.first - o, s.pool.second + b, s.pool.shares⟩
  first := credit s.first who o
  second := credit s.second who (-b)
  stake := s.stake

/-- Take `d` of the first token and `e` of the second from an account and issue
it `q` shares. -/
def addPaying (s : Ledger k) (who : Fin k) (d e q : ℚ) : Ledger k where
  pool := ⟨s.pool.first + d, s.pool.second + e, s.pool.shares + q⟩
  first := credit s.first who (-d)
  second := credit s.second who (-e)
  stake := credit s.stake who q

/-- Take `q` shares from an account and pay it `u` of the first token and `v` of
the second. -/
def removePaying (s : Ledger k) (who : Fin k) (q u v : ℚ) : Ledger k where
  pool := ⟨s.pool.first - u, s.pool.second - v, s.pool.shares - q⟩
  first := credit s.first who u
  second := credit s.second who v
  stake := credit s.stake who (-q)

/-- A swap that pays no more than the exact output keeps the invariant. -/
theorem payFirst_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) (ha : 0 ≤ a)
    (afford : a ≤ s.first who) (ho : 0 ≤ o)
    (within : o ≤ output r s.pool.first s.pool.second a) :
    Sound T1 T2 L F (s.payFirst who a o) := by
  have x0 := h.pool.1
  have y0 := h.pool.2.1
  have l0 := h.pool.2.2
  have below : output r s.pool.first s.pool.second a < s.pool.second := output_lt hr0 x0 y0 ha
  have kept : s.pool.first * s.pool.second ≤
      (s.pool.first + a) * (s.pool.second - output r s.pool.first s.pool.second a) :=
    product_le hr0 hr1 x0 y0.le ha
  have more : (s.pool.first + a) * (s.pool.second - output r s.pool.first s.pool.second a) ≤
      (s.pool.first + a) * (s.pool.second - o) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have level : s.pool.perShare ≤ (s.payFirst who a o).pool.perShare := by
    show s.pool.first * s.pool.second / (s.pool.shares * s.pool.shares) ≤
      (s.pool.first + a) * (s.pool.second - o) / (s.pool.shares * s.pool.shares)
    exact (div_le_div_iff_of_pos_right (mul_pos l0 l0)).mpr (le_trans kept more)
  have valid' : (s.payFirst who a o).pool.Valid := by
    refine ⟨?_, ?_, l0⟩
    · show 0 < s.pool.first + a
      linarith
    · show 0 < s.pool.second - o
      linarith
  refine ⟨valid', ?_, ?_, h.shares, le_trans h.product level, ?_⟩
  · show s.pool.first + a + ∑ i, credit s.first who (-a) i = T1
    rw [sum_credit]
    linarith [h.first]
  · show s.pool.second - o + ∑ i, credit s.second who o i = T2
    rw [sum_credit]
    linarith [h.second]
  · intro i
    refine ⟨?_, ?_, (h.holdings i).2.2⟩
    · show 0 ≤ credit s.first who (-a) i
      exact credit_nonneg (fun j => (h.holdings j).1) (by linarith) i
    · show 0 ≤ credit s.second who o i
      exact credit_nonneg (fun j => (h.holdings j).2.1)
        (by linarith [(h.holdings who).2.1]) i

/-- With the fee factor in the unit interval, taking a nonnegative amount of the second token
that the account can afford, and paying it a nonnegative amount of the first token no larger than
the exact output, preserves the ledger's invariant. -/
theorem paySecond_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) (hb : 0 ≤ b)
    (afford : b ≤ s.second who) (ho : 0 ≤ o)
    (within : o ≤ output r s.pool.second s.pool.first b) :
    Sound T1 T2 L F (s.paySecond who b o) := by
  have x0 := h.pool.1
  have y0 := h.pool.2.1
  have l0 := h.pool.2.2
  have below : output r s.pool.second s.pool.first b < s.pool.first := output_lt hr0 y0 x0 hb
  have kept : s.pool.second * s.pool.first ≤
      (s.pool.second + b) * (s.pool.first - output r s.pool.second s.pool.first b) :=
    product_le hr0 hr1 y0 x0.le hb
  have more : (s.pool.second + b) * (s.pool.first - output r s.pool.second s.pool.first b) ≤
      (s.pool.second + b) * (s.pool.first - o) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have chain : s.pool.first * s.pool.second ≤ (s.pool.first - o) * (s.pool.second + b) := by
    calc s.pool.first * s.pool.second = s.pool.second * s.pool.first := mul_comm _ _
      _ ≤ (s.pool.second + b) * (s.pool.first - o) := le_trans kept more
      _ = (s.pool.first - o) * (s.pool.second + b) := mul_comm _ _
  have level : s.pool.perShare ≤ (s.paySecond who b o).pool.perShare := by
    show s.pool.first * s.pool.second / (s.pool.shares * s.pool.shares) ≤
      (s.pool.first - o) * (s.pool.second + b) / (s.pool.shares * s.pool.shares)
    exact (div_le_div_iff_of_pos_right (mul_pos l0 l0)).mpr chain
  have valid' : (s.paySecond who b o).pool.Valid := by
    refine ⟨?_, ?_, l0⟩
    · show 0 < s.pool.first - o
      linarith
    · show 0 < s.pool.second + b
      linarith
  refine ⟨valid', ?_, ?_, h.shares, le_trans h.product level, ?_⟩
  · show s.pool.first - o + ∑ i, credit s.first who o i = T1
    rw [sum_credit]
    linarith [h.first]
  · show s.pool.second + b + ∑ i, credit s.second who (-b) i = T2
    rw [sum_credit]
    linarith [h.second]
  · intro i
    refine ⟨?_, ?_, (h.holdings i).2.2⟩
    · show 0 ≤ credit s.first who o i
      exact credit_nonneg (fun j => (h.holdings j).1) (by linarith [(h.holdings who).1]) i
    · show 0 ≤ credit s.second who (-b) i
      exact credit_nonneg (fun j => (h.holdings j).2.1) (by linarith) i

/-- A deposit that brings at least the matching amount of the second token and
earns no more than the exact number of shares keeps the invariant. -/
theorem addPaying_sound (h : Sound T1 T2 L F s) (hd : 0 ≤ d) (afford : d ≤ s.first who)
    (matching : d * s.pool.second / s.pool.first ≤ e) (funded : e ≤ s.second who)
    (hq : 0 ≤ q) (within : q ≤ d * s.pool.shares / s.pool.first) :
    Sound T1 T2 L F (s.addPaying who d e q) := by
  have x0 := h.pool.1
  have y0 := h.pool.2.1
  have l0 := h.pool.2.2
  have he : 0 ≤ e := le_trans (div_nonneg (mul_nonneg hd y0.le) x0.le) matching
  have paid : d * s.pool.second ≤ e * s.pool.first := (div_le_iff₀ x0).mp matching
  have issued : q * s.pool.first ≤ d * s.pool.shares := (le_div_iff₀ x0).mp within
  have valid' : (s.addPaying who d e q).pool.Valid := by
    refine ⟨?_, ?_, ?_⟩
    · show 0 < s.pool.first + d
      linarith
    · show 0 < s.pool.second + e
      linarith
    · show 0 < s.pool.shares + q
      linarith
  have firstClaim : s.pool.first * (s.pool.shares + q) ≤
      (s.pool.first + d) * s.pool.shares := by
    nlinarith [issued]
  have scaled : s.pool.second * q * s.pool.first ≤ e * s.pool.shares * s.pool.first := by
    nlinarith [mul_le_mul_of_nonneg_left issued y0.le, mul_le_mul_of_nonneg_right paid l0.le]
  have secondPart : s.pool.second * q ≤ e * s.pool.shares := le_of_mul_le_mul_right scaled x0
  have secondClaim : s.pool.second * (s.pool.shares + q) ≤
      (s.pool.second + e) * s.pool.shares := by
    nlinarith [secondPart]
  have level : s.pool.perShare ≤ (s.addPaying who d e q).pool.perShare :=
    Pool.perShare_le_of_claims h.pool valid' firstClaim secondClaim
  refine ⟨valid', ?_, ?_, ?_, le_trans h.product level, ?_⟩
  · show s.pool.first + d + ∑ i, credit s.first who (-d) i = T1
    rw [sum_credit]
    linarith [h.first]
  · show s.pool.second + e + ∑ i, credit s.second who (-e) i = T2
    rw [sum_credit]
    linarith [h.second]
  · show s.pool.shares + q - ∑ i, credit s.stake who q i = L
    rw [sum_credit]
    linarith [h.shares]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ credit s.first who (-d) i
      exact credit_nonneg (fun j => (h.holdings j).1) (by linarith) i
    · show 0 ≤ credit s.second who (-e) i
      exact credit_nonneg (fun j => (h.holdings j).2.1) (by linarith) i
    · show 0 ≤ credit s.stake who q i
      exact credit_nonneg (fun j => (h.holdings j).2.2)
        (by linarith [(h.holdings who).2.2]) i

/-- A withdrawal that pays no more than the proportional part of either reserve
keeps the invariant. -/
theorem removePaying_sound (h : Sound T1 T2 L F s) (hq : 0 ≤ q) (held : q ≤ s.stake who)
    (partial_ : q < s.pool.shares) (hu : 0 ≤ u)
    (firstWithin : u ≤ q * s.pool.first / s.pool.shares) (hv : 0 ≤ v)
    (secondWithin : v ≤ q * s.pool.second / s.pool.shares) :
    Sound T1 T2 L F (s.removePaying who q u v) := by
  have x0 := h.pool.1
  have y0 := h.pool.2.1
  have l0 := h.pool.2.2
  have firstPaid : u * s.pool.shares ≤ q * s.pool.first := (le_div_iff₀ l0).mp firstWithin
  have secondPaid : v * s.pool.shares ≤ q * s.pool.second := (le_div_iff₀ l0).mp secondWithin
  have firstStrict : q * s.pool.first < s.pool.shares * s.pool.first :=
    mul_lt_mul_of_pos_right partial_ x0
  have secondStrict : q * s.pool.second < s.pool.shares * s.pool.second :=
    mul_lt_mul_of_pos_right partial_ y0
  have firstScaled : u * s.pool.shares < s.pool.first * s.pool.shares := by
    nlinarith [firstPaid, firstStrict]
  have secondScaled : v * s.pool.shares < s.pool.second * s.pool.shares := by
    nlinarith [secondPaid, secondStrict]
  have firstLeft : u < s.pool.first := lt_of_mul_lt_mul_right firstScaled l0.le
  have secondLeft : v < s.pool.second := lt_of_mul_lt_mul_right secondScaled l0.le
  have valid' : (s.removePaying who q u v).pool.Valid := by
    refine ⟨?_, ?_, ?_⟩
    · show 0 < s.pool.first - u
      linarith
    · show 0 < s.pool.second - v
      linarith
    · show 0 < s.pool.shares - q
      linarith
  have firstClaim : s.pool.first * (s.pool.shares - q) ≤
      (s.pool.first - u) * s.pool.shares := by
    nlinarith [firstPaid]
  have secondClaim : s.pool.second * (s.pool.shares - q) ≤
      (s.pool.second - v) * s.pool.shares := by
    nlinarith [secondPaid]
  have level : s.pool.perShare ≤ (s.removePaying who q u v).pool.perShare :=
    Pool.perShare_le_of_claims h.pool valid' firstClaim secondClaim
  refine ⟨valid', ?_, ?_, ?_, le_trans h.product level, ?_⟩
  · show s.pool.first - u + ∑ i, credit s.first who u i = T1
    rw [sum_credit]
    linarith [h.first]
  · show s.pool.second - v + ∑ i, credit s.second who v i = T2
    rw [sum_credit]
    linarith [h.second]
  · show s.pool.shares - q - ∑ i, credit s.stake who (-q) i = L
    rw [sum_credit]
    linarith [h.shares]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ credit s.first who u i
      exact credit_nonneg (fun j => (h.holdings j).1) (by linarith [(h.holdings who).1]) i
    · show 0 ≤ credit s.second who v i
      exact credit_nonneg (fun j => (h.holdings j).2.1)
        (by linarith [(h.holdings who).2.1]) i
    · show 0 ≤ credit s.stake who (-q) i
      exact credit_nonneg (fun j => (h.holdings j).2.2) (by linarith) i

end Ledger

/-- A rational rounded down to a whole number. -/
def roundDown (x : ℚ) : ℚ := ((⌊x⌋₊ : ℕ) : ℚ)

/-- A rational rounded up to a whole number. -/
def roundUp (x : ℚ) : ℚ := ((⌈x⌉₊ : ℕ) : ℚ)

/-- Any rational rounded down is nonnegative. -/
theorem roundDown_nonneg (x : ℚ) : 0 ≤ roundDown x := by
  show (0 : ℚ) ≤ ((⌊x⌋₊ : ℕ) : ℚ)
  positivity

/-- Any rational rounded up is nonnegative. -/
theorem roundUp_nonneg (x : ℚ) : 0 ≤ roundUp x := by
  show (0 : ℚ) ≤ ((⌈x⌉₊ : ℕ) : ℚ)
  positivity

/-- A nonnegative rational rounded down is at most the rational. -/
theorem roundDown_le {x : ℚ} (hx : 0 ≤ x) : roundDown x ≤ x := Nat.floor_le hx

/-- Every rational is less than its rounding down plus one. -/
theorem lt_roundDown_add_one (x : ℚ) : x < roundDown x + 1 := Nat.lt_floor_add_one x

/-- Every rational is at most its rounding up. -/
theorem le_roundUp (x : ℚ) : x ≤ roundUp x := Nat.le_ceil x

/-- Rounding a nonnegative rational up adds less than one. -/
theorem roundUp_lt_add_one {x : ℚ} (hx : 0 ≤ x) : roundUp x < x + 1 :=
  Nat.ceil_lt_add_one hx

/-- A rational below one rounds down to zero. -/
theorem roundDown_eq_zero {x : ℚ} (small : x < 1) : roundDown x = 0 :=
  (congrArg (fun j : ℕ => (j : ℚ)) (Nat.floor_eq_zero.mpr small)).trans Nat.cast_zero

/-- An integer. -/
def IsInteger (x : ℚ) : Prop := ∃ z : ℤ, x = z

/-- Every natural number, as a rational, is an integer. -/
theorem isInteger_natCast (j : ℕ) : IsInteger (j : ℚ) :=
  Exists.intro (j : ℤ) (Int.cast_natCast j).symm

/-- Zero is an integer. -/
theorem isInteger_zero : IsInteger 0 := Exists.intro (0 : ℤ) Int.cast_zero.symm

/-- Any rational rounded down is an integer. -/
theorem isInteger_roundDown (x : ℚ) : IsInteger (roundDown x) := isInteger_natCast _

/-- Any rational rounded up is an integer. -/
theorem isInteger_roundUp (x : ℚ) : IsInteger (roundUp x) := isInteger_natCast _

/-- A rational that equals its own rounding down is an integer. -/
theorem isInteger_of_whole {x : ℚ} (whole : roundDown x = x) : IsInteger x := by
  obtain ⟨z, hz⟩ := isInteger_roundDown x
  exact Exists.intro z (whole.symm.trans hz)

/-- The sum of two integers is an integer. -/
theorem isInteger_add {x y : ℚ} (hx : IsInteger x) (hy : IsInteger y) : IsInteger (x + y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact Exists.intro (i + j) (Int.cast_add i j).symm

/-- The negation of an integer is an integer. -/
theorem isInteger_neg {x : ℚ} (hx : IsInteger x) : IsInteger (-x) := by
  obtain ⟨i, rfl⟩ := hx
  exact Exists.intro (-i) (Int.cast_neg i).symm

/-- The difference of two integers is an integer. -/
theorem isInteger_sub {x y : ℚ} (hx : IsInteger x) (hy : IsInteger y) : IsInteger (x - y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact Exists.intro (i - j) (Int.cast_sub i j).symm

/-- Crediting an integer amount to one account, in a table whose balances are all integers,
leaves every balance an integer. -/
theorem isInteger_credit {f : Fin k → ℚ} {who : Fin k} {δ : ℚ} (hf : ∀ i, IsInteger (f i))
    (hδ : IsInteger δ) (i : Fin k) : IsInteger (credit f who δ i) := by
  show IsInteger (f i + (if i = who then δ else 0))
  split_ifs with same
  · exact isInteger_add (hf i) hδ
  · exact isInteger_add (hf i) isInteger_zero

/-- Every amount in the ledger is an integer. With the invariant, which makes
every amount at least zero, every amount is a whole number. -/
def Whole (s : Ledger k) : Prop :=
  IsInteger s.pool.first ∧ IsInteger s.pool.second ∧ IsInteger s.pool.shares ∧
    ∀ i, IsInteger (s.first i) ∧ IsInteger (s.second i) ∧ IsInteger (s.stake i)

namespace Ledger
variable {s : Ledger k} {who : Fin k}

/-- Taking an integer amount of the first token from an account and paying it an integer amount
of the second keeps every amount in the ledger an integer. -/
theorem payFirst_whole (w : Whole s) (ha : IsInteger a) (ho : IsInteger o) :
    Whole (s.payFirst who a o) := by
  obtain ⟨x, y, l, each⟩ := w
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · exact isInteger_add x ha
  · exact isInteger_sub y ho
  · exact l
  · intro i
    exact And.intro (isInteger_credit (fun j => (each j).1) (isInteger_neg ha) i)
      (And.intro (isInteger_credit (fun j => (each j).2.1) ho i) (each i).2.2)

/-- Taking an integer amount of the second token from an account and paying it an integer amount
of the first keeps every amount in the ledger an integer. -/
theorem paySecond_whole (w : Whole s) (hb : IsInteger b) (ho : IsInteger o) :
    Whole (s.paySecond who b o) := by
  obtain ⟨x, y, l, each⟩ := w
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · exact isInteger_sub x ho
  · exact isInteger_add y hb
  · exact l
  · intro i
    exact And.intro (isInteger_credit (fun j => (each j).1) ho i)
      (And.intro (isInteger_credit (fun j => (each j).2.1) (isInteger_neg hb) i) (each i).2.2)

/-- Taking integer amounts of both tokens from an account and issuing it an integer number of
shares keeps every amount in the ledger an integer. -/
theorem addPaying_whole (w : Whole s) (hd : IsInteger d) (he : IsInteger e) (hq : IsInteger q) :
    Whole (s.addPaying who d e q) := by
  obtain ⟨x, y, l, each⟩ := w
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · exact isInteger_add x hd
  · exact isInteger_add y he
  · exact isInteger_add l hq
  · intro i
    exact And.intro (isInteger_credit (fun j => (each j).1) (isInteger_neg hd) i)
      (And.intro (isInteger_credit (fun j => (each j).2.1) (isInteger_neg he) i)
        (isInteger_credit (fun j => (each j).2.2) hq i))

/-- Taking an integer number of shares from an account and paying it integer amounts of both
tokens keeps every amount in the ledger an integer. -/
theorem removePaying_whole (w : Whole s) (hq : IsInteger q) (hu : IsInteger u)
    (hv : IsInteger v) : Whole (s.removePaying who q u v) := by
  obtain ⟨x, y, l, each⟩ := w
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · exact isInteger_sub x hu
  · exact isInteger_sub y hv
  · exact isInteger_sub l hq
  · intro i
    exact And.intro (isInteger_credit (fun j => (each j).1) hu i)
      (And.intro (isInteger_credit (fun j => (each j).2.1) hv i)
        (isInteger_credit (fun j => (each j).2.2) (isInteger_neg hq) i))

end Ledger

/-- The output of a swap, rounded down. -/
def floorOut (r x y a : ℚ) : ℚ := roundDown (output r x y a)

/-- The rounded output of a swap is nonnegative, for any fee factor, reserves and input. -/
theorem floorOut_nonneg (r x y a : ℚ) : 0 ≤ floorOut r x y a := roundDown_nonneg _

/-- The rounded output is never more than the exact one. -/
theorem floorOut_le {x y : ℚ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    floorOut r x y a ≤ output r x y a :=
  roundDown_le (output_nonneg hr hx hy ha)

/-- Rounding costs the caller less than one unit. -/
theorem output_lt_floorOut_add_one (r x y a : ℚ) : output r x y a < floorOut r x y a + 1 :=
  lt_roundDown_add_one _

/-- A swap whose exact output is under one unit returns nothing. -/
theorem floorOut_eq_zero {x y : ℚ} (small : output r x y a < 1) : floorOut r x y a = 0 :=
  roundDown_eq_zero small

/-- With whole reserves and a fee that keeps `n / d`, the rounded output is the
quotient of whole numbers that an integer pool computes. -/
theorem floor_output (n d x y a : ℕ) (hd : 0 < d) :
    ⌊output ((n : ℚ) / d) x y a⌋₊ = n * a * y / (d * x + n * a) := by
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have num : (d : ℚ) * ((n : ℚ) / d * a * y) = n * a * y := by
    calc (d : ℚ) * ((n : ℚ) / d * a * y) = (d * ((n : ℚ) / d)) * a * y := by ring
      _ = n * a * y := by rw [mul_div_self hd']
  have den : (d : ℚ) * (x + (n : ℚ) / d * a) = d * x + n * a := by
    calc (d : ℚ) * (x + (n : ℚ) / d * a) = d * x + (d * ((n : ℚ) / d)) * a := by ring
      _ = d * x + n * a := by rw [mul_div_self hd']
  have form : output ((n : ℚ) / d) x y a = ((n : ℚ) * a * y) / ((d : ℚ) * x + n * a) := by
    show (n : ℚ) / d * a * y / (x + (n : ℚ) / d * a) = ((n : ℚ) * a * y) / ((d : ℚ) * x + n * a)
    rw [← mul_div_mul_left ((n : ℚ) / d * a * y) (x + (n : ℚ) / d * a) hd', num, den]
  have castNum : ((n * a * y : ℕ) : ℚ) = (n : ℚ) * a * y := by
    push_cast
    rfl
  have castDen : ((d * x + n * a : ℕ) : ℚ) = (d : ℚ) * x + n * a := by
    push_cast
    rfl
  rw [form, ← castNum, ← castDen]
  exact Nat.floor_div_eq_div _ _

/-- When the fee keeps `n / d` with `d` positive, and the reserves and the input are whole
numbers, the rounded output is the natural-number quotient `n a y / (d x + n a)`. -/
theorem floorOut_formula (n d x y a : ℕ) (hd : 0 < d) :
    floorOut ((n : ℚ) / d) x y a = ((n * a * y / (d * x + n * a) : ℕ) : ℚ) :=
  congrArg (fun j : ℕ => (j : ℚ)) (floor_output n d x y a hd)

namespace Ledger
variable {s : Ledger k} {who : Fin k}

/-- A swap of a whole amount of the first token, paying the rounded output. -/
def tryRoundedFirst (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ) : Ledger k × ℚ :=
  if roundDown a = a ∧ a ≤ s.first who ∧ m ≤ floorOut r s.pool.first s.pool.second a then
    (s.payFirst who a (floorOut r s.pool.first s.pool.second a),
      floorOut r s.pool.first s.pool.second a)
  else (s, 0)

def tryRoundedSecond (r : ℚ) (s : Ledger k) (who : Fin k) (b m : ℚ) : Ledger k × ℚ :=
  if roundDown b = b ∧ b ≤ s.second who ∧ m ≤ floorOut r s.pool.second s.pool.first b then
    (s.paySecond who b (floorOut r s.pool.second s.pool.first b),
      floorOut r s.pool.second s.pool.first b)
  else (s, 0)

/-- A deposit of a whole amount of the first token. The second token it must
bring is rounded up and the shares it earns are rounded down. -/
def tryRoundedAdd (s : Ledger k) (who : Fin k) (d : ℚ) : Ledger k × ℚ :=
  if roundDown d = d ∧ d ≤ s.first who ∧
      roundUp (d * s.pool.second / s.pool.first) ≤ s.second who then
    (s.addPaying who d (roundUp (d * s.pool.second / s.pool.first))
        (roundDown (d * s.pool.shares / s.pool.first)),
      roundDown (d * s.pool.shares / s.pool.first))
  else (s, 0)

/-- A withdrawal of a whole number of shares. Both amounts paid are rounded down. -/
def tryRoundedRemove (s : Ledger k) (who : Fin k) (q : ℚ) : Ledger k × (ℚ × ℚ) :=
  if roundDown q = q ∧ q ≤ s.stake who ∧ q < s.pool.shares then
    (s.removePaying who q (roundDown (q * s.pool.first / s.pool.shares))
        (roundDown (q * s.pool.second / s.pool.shares)),
      (roundDown (q * s.pool.first / s.pool.shares),
        roundDown (q * s.pool.second / s.pool.shares)))
  else (s, (0, 0))

/-- With the fee factor in the unit interval, the rounding handler's swap of the first token
preserves the ledger's invariant, whether the swap is carried out or refused. -/
theorem tryRoundedFirst_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) :
    Sound T1 T2 L F (s.tryRoundedFirst r who a m).1 := by
  unfold tryRoundedFirst
  split_ifs with accept
  · have ha : 0 ≤ a := le_of_le_of_eq (roundDown_nonneg a) accept.1
    exact payFirst_sound hr0 hr1 h ha accept.2.1 (floorOut_nonneg _ _ _ _)
      (floorOut_le hr0 h.pool.1 h.pool.2.1.le ha)
  · exact h

/-- With the fee factor in the unit interval, the rounding handler's swap of the second token
preserves the ledger's invariant, whether the swap is carried out or refused. -/
theorem tryRoundedSecond_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) :
    Sound T1 T2 L F (s.tryRoundedSecond r who b m).1 := by
  unfold tryRoundedSecond
  split_ifs with accept
  · have hb : 0 ≤ b := le_of_le_of_eq (roundDown_nonneg b) accept.1
    exact paySecond_sound hr0 hr1 h hb accept.2.1 (floorOut_nonneg _ _ _ _)
      (floorOut_le hr0 h.pool.2.1 h.pool.1.le hb)
  · exact h

/-- The rounding handler's deposit preserves the ledger's invariant, whether the deposit is
carried out or refused. -/
theorem tryRoundedAdd_sound (h : Sound T1 T2 L F s) :
    Sound T1 T2 L F (s.tryRoundedAdd who d).1 := by
  unfold tryRoundedAdd
  split_ifs with accept
  · have hd : 0 ≤ d := le_of_le_of_eq (roundDown_nonneg d) accept.1
    exact addPaying_sound h hd accept.2.1 (le_roundUp _) accept.2.2 (roundDown_nonneg _)
      (roundDown_le (div_nonneg (mul_nonneg hd h.pool.2.2.le) h.pool.1.le))
  · exact h

/-- The rounding handler's withdrawal preserves the ledger's invariant, whether the withdrawal is
carried out or refused. -/
theorem tryRoundedRemove_sound (h : Sound T1 T2 L F s) :
    Sound T1 T2 L F (s.tryRoundedRemove who q).1 := by
  unfold tryRoundedRemove
  split_ifs with accept
  · have hq : 0 ≤ q := le_of_le_of_eq (roundDown_nonneg q) accept.1
    exact removePaying_sound h hq accept.2.1 accept.2.2 (roundDown_nonneg _)
      (roundDown_le (div_nonneg (mul_nonneg hq h.pool.1.le) h.pool.2.2.le))
      (roundDown_nonneg _)
      (roundDown_le (div_nonneg (mul_nonneg hq h.pool.2.1.le) h.pool.2.2.le))
  · exact h

/-- The rounding handler's swap of the first token keeps every amount in the ledger an integer. -/
theorem tryRoundedFirst_whole (w : Whole s) : Whole (s.tryRoundedFirst r who a m).1 := by
  unfold tryRoundedFirst
  split_ifs with accept
  · exact payFirst_whole w (isInteger_of_whole accept.1) (isInteger_roundDown _)
  · exact w

/-- The rounding handler's swap of the second token keeps every amount in the ledger an integer. -/
theorem tryRoundedSecond_whole (w : Whole s) : Whole (s.tryRoundedSecond r who b m).1 := by
  unfold tryRoundedSecond
  split_ifs with accept
  · exact paySecond_whole w (isInteger_of_whole accept.1) (isInteger_roundDown _)
  · exact w

/-- The rounding handler's deposit keeps every amount in the ledger an integer. -/
theorem tryRoundedAdd_whole (w : Whole s) : Whole (s.tryRoundedAdd who d).1 := by
  unfold tryRoundedAdd
  split_ifs with accept
  · exact addPaying_whole w (isInteger_of_whole accept.1) (isInteger_roundUp _)
      (isInteger_roundDown _)
  · exact w

/-- The rounding handler's withdrawal keeps every amount in the ledger an integer. -/
theorem tryRoundedRemove_whole (w : Whole s) : Whole (s.tryRoundedRemove who q).1 := by
  unfold tryRoundedRemove
  split_ifs with accept
  · exact removePaying_whole w (isInteger_of_whole accept.1) (isInteger_roundDown _)
      (isInteger_roundDown _)
  · exact w

/-- The stated minimum is honoured by the rounding swap in every state. -/
theorem tryRoundedFirst_minimum (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ) :
    m ≤ (s.tryRoundedFirst r who a m).2 ∨ (s.tryRoundedFirst r who a m).1 = s := by
  unfold tryRoundedFirst
  split_ifs with accept
  · exact Or.inl accept.2.2
  · exact Or.inr rfl

/-- A rounded swap of the second token either pays at least the stated minimum or leaves the
ledger unchanged. -/
theorem tryRoundedSecond_minimum (r : ℚ) (s : Ledger k) (who : Fin k) (b m : ℚ) :
    m ≤ (s.tryRoundedSecond r who b m).2 ∨ (s.tryRoundedSecond r who b m).1 = s := by
  unfold tryRoundedSecond
  split_ifs with accept
  · exact Or.inl accept.2.2
  · exact Or.inr rfl

/-- In the same state, the rounding swap never returns more than the exact one. -/
theorem tryRoundedFirst_le (hr : 0 ≤ r) (valid : s.pool.Valid) (who : Fin k) (a m : ℚ) :
    (s.tryRoundedFirst r who a m).2 ≤ (s.trySwapFirst r who a m).2 := by
  by_cases accept :
      roundDown a = a ∧ a ≤ s.first who ∧ m ≤ floorOut r s.pool.first s.pool.second a
  · have ha : 0 ≤ a := le_of_le_of_eq (roundDown_nonneg a) accept.1
    have rounded : floorOut r s.pool.first s.pool.second a ≤
        output r s.pool.first s.pool.second a :=
      floorOut_le hr valid.1 valid.2.1.le ha
    have exactly : 0 ≤ a ∧ a ≤ s.first who ∧ m ≤ output r s.pool.first s.pool.second a :=
      ⟨ha, accept.2.1, le_trans accept.2.2 rounded⟩
    have left : s.tryRoundedFirst r who a m =
        (s.payFirst who a (floorOut r s.pool.first s.pool.second a),
          floorOut r s.pool.first s.pool.second a) := ite_eq_left accept
    have right : s.trySwapFirst r who a m =
        (s.swapFirst r who a, output r s.pool.first s.pool.second a) := ite_eq_left exactly
    rw [left, right]
    exact rounded
  · have left : s.tryRoundedFirst r who a m = (s, 0) := ite_eq_right accept
    rw [left]
    unfold trySwapFirst
    split_ifs with other
    · exact output_nonneg hr valid.1 valid.2.1.le other.1
    · exact le_refl 0

/-- In a valid pool with a nonnegative fee factor, a rounded swap of the second token pays no
more than the exact pool pays for the same call in the same state. -/
theorem tryRoundedSecond_le (hr : 0 ≤ r) (valid : s.pool.Valid) (who : Fin k) (b m : ℚ) :
    (s.tryRoundedSecond r who b m).2 ≤ (s.trySwapSecond r who b m).2 := by
  by_cases accept :
      roundDown b = b ∧ b ≤ s.second who ∧ m ≤ floorOut r s.pool.second s.pool.first b
  · have hb : 0 ≤ b := le_of_le_of_eq (roundDown_nonneg b) accept.1
    have rounded : floorOut r s.pool.second s.pool.first b ≤
        output r s.pool.second s.pool.first b :=
      floorOut_le hr valid.2.1 valid.1.le hb
    have exactly : 0 ≤ b ∧ b ≤ s.second who ∧ m ≤ output r s.pool.second s.pool.first b :=
      ⟨hb, accept.2.1, le_trans accept.2.2 rounded⟩
    have left : s.tryRoundedSecond r who b m =
        (s.paySecond who b (floorOut r s.pool.second s.pool.first b),
          floorOut r s.pool.second s.pool.first b) := ite_eq_left accept
    have right : s.trySwapSecond r who b m =
        (s.swapSecond r who b, output r s.pool.second s.pool.first b) := ite_eq_left exactly
    rw [left, right]
    exact rounded
  · have left : s.tryRoundedSecond r who b m = (s, 0) := ite_eq_right accept
    rw [left]
    unfold trySwapSecond
    split_ifs with other
    · exact output_nonneg hr valid.2.1 valid.1.le other.1
    · exact le_refl 0

end Ledger

/-- The rounding handler, for the same calls as the exact one. -/
def handleRounded (r : ℚ) (c : Request k) (s : Ledger k) : Ledger k × (api k).Reply c :=
  match c with
  | .swapFirst who a m => s.tryRoundedFirst r who a m
  | .swapSecond who b m => s.tryRoundedSecond r who b m
  | .quoteFirst a => (s, floorOut r s.pool.first s.pool.second a)
  | .quoteSecond b => (s, floorOut r s.pool.second s.pool.first b)
  | .add who d => s.tryRoundedAdd who d
  | .remove who q => s.tryRoundedRemove who q
  | .reserves => (s, (s.pool.first, s.pool.second, s.pool.shares))

abbrev roundedService (r : ℚ) (initial : Ledger k) : Service (api k) :=
  Service.deterministic initial (handleRounded r)

/-- Every call of the rounding handler preserves the invariant. -/
theorem handleRounded_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : Request k) (s : Ledger k)
    (h : Sound T1 T2 L F s) : Sound T1 T2 L F (handleRounded r c s).1 := by
  cases c with
  | swapFirst who a m => exact Ledger.tryRoundedFirst_sound hr0 hr1 h
  | swapSecond who b m => exact Ledger.tryRoundedSecond_sound hr0 hr1 h
  | quoteFirst a => exact h
  | quoteSecond b => exact h
  | add who d => exact Ledger.tryRoundedAdd_sound h
  | remove who q => exact Ledger.tryRoundedRemove_sound h
  | reserves => exact h

/-- Every call of the rounding handler keeps every amount an integer. -/
theorem handleRounded_whole (r : ℚ) (c : Request k) (s : Ledger k) (w : Whole s) :
    Whole (handleRounded r c s).1 := by
  cases c with
  | swapFirst who a m => exact Ledger.tryRoundedFirst_whole w
  | swapSecond who b m => exact Ledger.tryRoundedSecond_whole w
  | quoteFirst a => exact w
  | quoteSecond b => exact w
  | add who d => exact Ledger.tryRoundedAdd_whole w
  | remove who q => exact Ledger.tryRoundedRemove_whole w
  | reserves => exact w

/-- A property that every call of the rounding handler preserves holds after
every client program. -/
theorem rounded_invariant (r : ℚ) (initial : Ledger k) (P : Ledger k → Prop) (h0 : P initial)
    (step : ∀ c s, P s → P (handleRounded r c s).1) {X : Type}
    (client : Program (api k) X) :
    ∀ out ∈ (client.run (roundedService r initial)).support, P out.1 := by
  refine Program.run_invariant (roundedService r initial) P ?_ ?_ client
  · intro s hs
    have eq : s = initial := (PMF.mem_support_pure_iff _ _).mp hs
    rw [eq]
    exact h0
  · intro c s hs out ho
    have eq : out = handleRounded r c s := (PMF.mem_support_pure_iff _ _).mp ho
    rw [eq]
    exact step c s hs

/-- The invariant holds after every client program of the rounding pool. -/
theorem every_client_rounded_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (initial : Ledger k)
    (h0 : Sound T1 T2 L F initial) {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (roundedService r initial)).support, Sound T1 T2 L F out.1 :=
  rounded_invariant r initial (Sound T1 T2 L F) h0
    (fun c s hs => handleRounded_sound hr0 hr1 c s hs) client

/-- Every amount is still an integer after every client program. -/
theorem every_client_rounded_whole (r : ℚ) (initial : Ledger k) (w0 : Whole initial)
    {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (roundedService r initial)).support, Whole out.1 :=
  rounded_invariant r initial Whole w0 (fun c s ws => handleRounded_whole r c s ws) client

/-- No free extraction from the rounding pool: after every client program, if
the number of shares is what it was, the pool has not lost one token without
gaining the other. -/
theorem every_client_rounded_no_free_extraction (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (initial : Ledger k) (valid : initial.pool.Valid)
    (holdings : ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i)
    {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (roundedService r initial)).support,
      out.1.pool.shares = initial.pool.shares →
      ¬ (out.1.pool.first ≤ initial.pool.first ∧ out.1.pool.second ≤ initial.pool.second ∧
        (out.1.pool.first < initial.pool.first ∨ out.1.pool.second < initial.pool.second)) :=
  fun out possible same =>
    no_free_extraction valid
      (every_client_rounded_sound hr0 hr1 initial (sound_initial initial valid holdings) client
        out possible) same

/-- No trade pays at an aligned price against the rounding pool either. -/
theorem every_client_rounded_wealth {price : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (initial : Ledger k) (valid : initial.pool.Valid)
    (holdings : ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i)
    (locked : ∑ i, initial.stake i ≤ initial.pool.shares)
    (aligned : price * initial.pool.first = initial.pool.second)
    {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (roundedService r initial)).support,
      out.1.wealth price ≤ initial.wealth price := by
  intro out possible
  have h0 := sound_initial initial valid holdings
  have h := every_client_rounded_sound hr0 hr1 initial h0 client out possible
  exact wealth_le h0 h aligned (by linarith)

/-- The other direction fails. With no fee, any payout above the exact output
lowers the product of the reserves. -/
theorem overpay_lowers_product {x y : ℚ} (hx : 0 < x) (ha : 0 ≤ a)
    (over : output 1 x y a < o) : (x + a) * (y - o) < x * y := by
  have strict : (x + a) * (y - o) < (x + a) * (y - output 1 x y a) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  exact lt_of_lt_of_eq strict (product_eq hx ha)

/-- Rounding up gives tokens away. From reserves of ten and three with no fee,
sell one unit of the first token and sell the proceeds back, each payout being
the exact output rounded up. The pool has its three units of the second token
again and only seven of the first. -/
theorem rounding_up_extracts :
    ∃ paid back : ℚ,
      output 1 10 3 1 ≤ paid ∧ paid < output 1 10 3 1 + 1 ∧
      output 1 (3 - paid) (10 + 1) paid ≤ back ∧
      back < output 1 (3 - paid) (10 + 1) paid + 1 ∧
      3 - paid + paid = 3 ∧ 10 + 1 - back = 7 := by
  refine ⟨1, 4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [output]

/-- A swap of one unit into reserves of a thousand and five hundred, with a fee
of three parts in a thousand, returns nothing after rounding. -/
theorem dust_swap : floorOut (997 / 1000) 1000 500 1 = 0 :=
  floorOut_eq_zero (by norm_num [output])

end Dovetail.Finance.MarketMaker
