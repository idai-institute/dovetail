import Dovetail.Consensus.CommitRevealConsumer
import Mathlib.Tactic.Abel

/-! Two ways the commit-and-reveal beacon gives a last revealer more.

The main model leaves a withheld value out of the sum and has one participant
in the last position. Its bound is a doubling. This file changes one thing at a
time.

**A default output.** If a withheld value replaces the output by a fixed
default, the last revealer chooses between the honest output and the default.

* It can force the default at every sum, so the default's probability goes from
  one in the size of the group to one. No multiple bounds it.
* It gains nothing on any set of outcomes that does not contain the default.
* The deposit that removes the incentive is the same as before: if no two
  outputs differ in value by more than the deposit, revealing is at least as
  good at every sum.

**Two participants who reveal last and act together.** Each may withhold, so
they choose among four outputs.

* For every pair of values, every joint rule and every set of outcomes, the
  number of favourable sums is at most four times the size of the set.
* If no two outputs differ in their joint value by more than the deposit, which
  each of them forfeits on withholding, revealing both is at least as good at
  every sum.
* Their stakes add. A prize that the pair values above the deposit makes
  withholding pay, even when each member alone values it below the deposit.

That four is attained is checked on an instance in the certificate. -/
noncomputable section
namespace Dovetail.Consensus.CommitReveal
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The output under the default rule: a withheld value replaces the output by `d`. -/
def outputDefault (d h x : G) (withhold : Bool) : G := bif withhold then d else h + x

/-- The sums at which the output lands in `W` under the default rule. -/
def hitsDefault (d x : G) (rule : G → Bool) (W : Finset G) : Finset G :=
  Finset.univ.filter (fun h => outputDefault d h x (rule h) ∈ W)

/-- Always withholding forces the default at every sum. -/
theorem default_forced (d x : G) : hitsDefault d x (fun _ => true) {d} = Finset.univ :=
  Finset.eq_univ_of_forall
    (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ h, Finset.mem_singleton.mpr rfl⟩)

/-- Under the default-output rule, a last revealer that always withholds reaches the default at
every sum, whatever its value. -/
theorem default_forced_card (d x : G) :
    (hitsDefault d x (fun _ => true) {d}).card = Fintype.card G := by
  rw [default_forced]
  exact Finset.card_univ

/-- Under the default-output rule, for a set that does not contain the default and any
withholding rule, the sums at which the output lands in the set lie in the set's shift by the
value, so withholding cannot favour such a set. -/
theorem hitsDefault_subset (d x : G) (rule : G → Bool) (W : Finset G) (outside : d ∉ W) :
    hitsDefault d x rule W ⊆ W.image (fun w => w - x) := by
  intro h member
  have landed : outputDefault d h x (rule h) ∈ W := (Finset.mem_filter.mp member).2
  cases decision : rule h with
  | true =>
    rw [decision] at landed
    have inside : d ∈ W := landed
    exact absurd inside outside
  | false =>
    rw [decision] at landed
    have inside : h + x ∈ W := landed
    exact Finset.mem_image.mpr ⟨h + x, inside, by simp⟩

/-- On a set of outcomes that does not contain the default, no rule gains anything. -/
theorem default_elsewhere_card_le (d x : G) (rule : G → Bool) (W : Finset G)
    (outside : d ∉ W) : (hitsDefault d x rule W).card ≤ W.card :=
  le_trans (Finset.card_le_card (hitsDefault_subset d x rule W outside)) Finset.card_image_le

/-- The last revealer's payoff at the sum `h` under the default rule. -/
def payoffDefault (u : G → ℝ) (D : ℝ) (d x : G) (rule : G → Bool) (h : G) : ℝ :=
  u (outputDefault d h x (rule h)) - (bif rule h then D else 0)

/-- Under the default rule too, if no two outputs differ in value by more than
the deposit, revealing is at least as good as any rule at every sum. -/
theorem default_reveal_dominates (u : G → ℝ) (D : ℝ) (bounded : ∀ g g', u g - u g' ≤ D)
    (d x : G) (rule : G → Bool) (h : G) :
    payoffDefault u D d x rule h ≤ payoffDefault u D d x (fun _ => false) h := by
  cases decision : rule h with
  | true =>
    have left : payoffDefault u D d x rule h = u d - D := by
      show u (outputDefault d h x (rule h)) - (bif rule h then D else 0) = u d - D
      rw [decision] <;> rfl
    have right : payoffDefault u D d x (fun _ => false) h = u (h + x) - 0 := rfl
    rw [left, right]
    linarith [bounded d (h + x)]
  | false =>
    have left : payoffDefault u D d x rule h = u (h + x) - 0 := by
      show u (outputDefault d h x (rule h)) - (bif rule h then D else 0) = u (h + x) - 0
      rw [decision] <;> rfl
    have right : payoffDefault u D d x (fun _ => false) h = u (h + x) - 0 := rfl
    exact le_of_eq (left.trans right.symm)

/-- With a prize for the default and a deposit below it, withholding is strictly
better at every sum where revealing would miss. -/
theorem default_withholding_pays (V D : ℝ) (d x h : G) (miss : h + x ≠ d) (cheap : D < V) :
    payoffDefault (prize V d) D d x (fun _ => false) h <
      payoffDefault (prize V d) D d x (fun _ => true) h := by
  have left : payoffDefault (prize V d) D d x (fun _ => false) h = 0 := by
    show (if h + x = d then V else 0) - 0 = 0
    rw [ite_eq_right miss, sub_zero]
  have right : payoffDefault (prize V d) D d x (fun _ => true) h = V - D := by
    show (if d = d then V else 0) - D = V - D
    rw [ite_eq_left (rfl : d = d)]
  rw [left, right]
  linarith

/-- The output when two participants reveal last: each value is added only if
it is revealed. The flags say which of the two values are withheld. -/
def outputPair (h x y : G) : Bool → Bool → G
  | false, false => h + x + y
  | true, false => h + y
  | false, true => h + x
  | true, true => h

/-- The sums at which the output lands in `W`, for two values and a joint rule. -/
def hitsPair (x y : G) (rule : G → Bool × Bool) (W : Finset G) : Finset G :=
  Finset.univ.filter (fun h => outputPair h x y (rule h).1 (rule h).2 ∈ W)

/-- With two last revealers that may each withhold, for any rule the sums at which the output
lands in a set lie in the set or in its shifts by the first value, by the second, or by both. -/
theorem hitsPair_subset (x y : G) (rule : G → Bool × Bool) (W : Finset G) :
    hitsPair x y rule W ⊆
      (W ∪ W.image (fun w => w - x)) ∪
        (W.image (fun w => w - y) ∪ W.image (fun w => w - (x + y))) := by
  intro h member
  have landed : outputPair h x y (rule h).1 (rule h).2 ∈ W := (Finset.mem_filter.mp member).2
  cases first : (rule h).1 with
  | false =>
    cases second : (rule h).2 with
    | false =>
      rw [first, second] at landed
      have inside : h + x + y ∈ W := landed
      have moved : h + x + y - (x + y) = h := by abel
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨h + x + y, inside, moved⟩))))
    | true =>
      rw [first, second] at landed
      have inside : h + x ∈ W := landed
      have moved : h + x - x = h := by abel
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨h + x, inside, moved⟩))))
  | true =>
    cases second : (rule h).2 with
    | false =>
      rw [first, second] at landed
      have inside : h + y ∈ W := landed
      have moved : h + y - y = h := by abel
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨h + y, inside, moved⟩))))
    | true =>
      rw [first, second] at landed
      have inside : h ∈ W := landed
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl inside)))

/-- Two withholding options give at most four times the number of favourable sums. -/
theorem hitsPair_card_le (x y : G) (rule : G → Bool × Bool) (W : Finset G) :
    (hitsPair x y rule W).card ≤ 4 * W.card := by
  have inner := Finset.card_le_card (hitsPair_subset x y rule W)
  have split := Finset.card_union_le (W ∪ W.image (fun w => w - x))
    (W.image (fun w => w - y) ∪ W.image (fun w => w - (x + y)))
  have left := Finset.card_union_le W (W.image (fun w => w - x))
  have right := Finset.card_union_le (W.image (fun w => w - y))
    (W.image (fun w => w - (x + y)))
  have one : (W.image (fun w => w - x)).card ≤ W.card := Finset.card_image_le
  have two : (W.image (fun w => w - y)).card ≤ W.card := Finset.card_image_le
  have three : (W.image (fun w => w - (x + y))).card ≤ W.card := Finset.card_image_le
  omega

/-- For one target: reveal both if that hits it, else withhold whichever one or
two values make the output hit it, else reveal both. -/
def greedyPair (t x y : G) : G → Bool × Bool := fun h =>
  if h + x + y = t then (false, false)
  else if h + x = t then (false, true)
  else if h + y = t then (true, false)
  else if h = t then (true, true)
  else (false, false)

/-- What the pair forfeits: one deposit for each value withheld. -/
def pairCost (D : ℝ) : Bool → Bool → ℝ
  | false, false => 0
  | true, false => D
  | false, true => D
  | true, true => 2 * D

/-- The pair's payoff at the sum `h`: the value they attach to the output
together, less a deposit for each value withheld. -/
def payoffPair (u : G → ℝ) (D : ℝ) (x y : G) (rule : G → Bool × Bool) (h : G) : ℝ :=
  u (outputPair h x y (rule h).1 (rule h).2) - pairCost D (rule h).1 (rule h).2

/-- If no two outputs differ in the pair's joint value by more than the deposit,
revealing both values is at least as good as any joint rule at every sum. -/
theorem pair_reveal_dominates (u : G → ℝ) (D : ℝ) (bounded : ∀ g g', u g - u g' ≤ D)
    (x y : G) (rule : G → Bool × Bool) (h : G) :
    payoffPair u D x y rule h ≤ payoffPair u D x y (fun _ => (false, false)) h := by
  have nonneg : 0 ≤ D := by
    have same := bounded h h
    linarith
  have right : payoffPair u D x y (fun _ => (false, false)) h = u (h + x + y) - 0 := rfl
  cases first : (rule h).1 with
  | false =>
    cases second : (rule h).2 with
    | false =>
      have left : payoffPair u D x y rule h = u (h + x + y) - 0 := by
        show u (outputPair h x y (rule h).1 (rule h).2) - pairCost D (rule h).1 (rule h).2 =
          u (h + x + y) - 0
        rw [first, second] <;> rfl
      exact le_of_eq (left.trans right.symm)
    | true =>
      have left : payoffPair u D x y rule h = u (h + x) - D := by
        show u (outputPair h x y (rule h).1 (rule h).2) - pairCost D (rule h).1 (rule h).2 =
          u (h + x) - D
        rw [first, second] <;> rfl
      rw [left, right]
      linarith [bounded (h + x) (h + x + y)]
  | true =>
    cases second : (rule h).2 with
    | false =>
      have left : payoffPair u D x y rule h = u (h + y) - D := by
        show u (outputPair h x y (rule h).1 (rule h).2) - pairCost D (rule h).1 (rule h).2 =
          u (h + y) - D
        rw [first, second] <;> rfl
      rw [left, right]
      linarith [bounded (h + y) (h + x + y)]
    | true =>
      have left : payoffPair u D x y rule h = u h - 2 * D := by
        show u (outputPair h x y (rule h).1 (rule h).2) - pairCost D (rule h).1 (rule h).2 =
          u h - 2 * D
        rw [first, second] <;> rfl
      rw [left, right]
      linarith [bounded h (h + x + y)]

/-- A pair in which only the second member ever withholds is one last revealer
facing the sum of all the other values. -/
theorem pair_as_single (u : G → ℝ) (D : ℝ) (x y : G) (r : G → Bool) (h : G) :
    payoffPair u D x y (fun g => (false, r (g + x))) h = payoff u D y r (h + x) := by
  show u (outputPair h x y false (r (h + x))) - pairCost D false (r (h + x)) =
    u (output (h + x) y (r (h + x))) - (bif r (h + x) then D else 0)
  cases r (h + x) <;> rfl

/-- Stakes add. If the pair values the target above the deposit, one of them
withholding exactly when that turns a miss into a hit is strictly better in
total, whatever each of them would do alone. -/
theorem pair_withholding_pays (V D : ℝ) (x : G) {y : G} (nonzero : y ≠ 0) (t : G)
    (cheap : D < V) :
    ∑ h, payoffPair (prize V t) D x y (fun _ => (false, false)) h <
      ∑ h, payoffPair (prize V t) D x y (fun g => (false, greedy t (g + x))) h := by
  have revealed : ∑ h, payoffPair (prize V t) D x y (fun _ => (false, false)) h =
      ∑ h, payoff (prize V t) D y (fun _ => false) (h + x) :=
    Finset.sum_congr rfl (fun h _ => pair_as_single (prize V t) D x y (fun _ => false) h)
  have withheld :
      ∑ h, payoffPair (prize V t) D x y (fun g => (false, greedy t (g + x))) h =
        ∑ h, payoff (prize V t) D y (greedy t) (h + x) :=
    Finset.sum_congr rfl (fun h _ => pair_as_single (prize V t) D x y (greedy t) h)
  rw [revealed, withheld, sum_translate x (payoff (prize V t) D y (fun _ => false)),
    sum_translate x (payoff (prize V t) D y (greedy t))]
  exact withholding_pays V D nonzero t cheap

end Dovetail.Consensus.CommitReveal
