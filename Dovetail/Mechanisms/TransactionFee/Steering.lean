import Dovetail.Mechanisms.TransactionFee.NoRule

/-! Two blocks: what a producer that looks ahead can do with the base fee.

The other files take the base fee as given and a producer that cares about one
block. Here the base fee moves from block to block, by an eighth of the
proportional distance between the size of the block just built and a target
size, and the producer may hold more than one block.

* The rule: a block on target leaves the base fee unchanged, a smaller block
  lowers it, a larger one raises it, and an empty block takes an eighth off.
* Against users who bid honestly at whatever base fee is in force, the producer
  gains nothing over any number of blocks, whatever blocks it builds and so
  whatever base fees it brings about. An honest bid never exceeds the base fee
  plus the producer's cost, so no base fee leaves a margin.
* In a contested slot the producer is paid. With one slot and two users who
  both value inclusion above the base fee plus the cost, every stable profile
  of bids gives the producer at least the lower value less that threshold: the
  user left out would otherwise outbid the other.
* So steering pays a producer that holds two blocks in a row. It leaves the
  first block empty, which costs it nothing, since honest play earns it nothing
  either. If both users then waiting value inclusion above the lowered base fee
  plus the cost, every stable profile in the second block pays it a positive
  margin. This is more than it gets from honest bidders over any number of
  blocks.

The last result is why the single-block results assume a producer that cares
about the current block only. It is an exhibited deviation and no more: one
slot, two users, the user of the first block still waiting in the second, and
bids in the second block that are stable in the sense of `NoRule`. How often a
producer holds two blocks in a row, users who wait for a lower base fee, where
the base fee settles over many blocks, and a target of half the capacity with
more than one slot are not covered. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators

variable {n : ℕ}

/-- The base fee for the next block: the current one moved by an eighth of the
proportional distance between the number of transactions in the block and the
target. -/
def nextBase (target : ℕ) (base : ℚ) (used : ℕ) : ℚ :=
  base * (1 + ((used : ℚ) - (target : ℚ)) / (8 * (target : ℚ)))

/-- A block on target leaves the base fee unchanged. -/
theorem nextBase_on_target (target : ℕ) (base : ℚ) : nextBase target base target = base := by
  show base * (1 + ((target : ℚ) - (target : ℚ)) / (8 * (target : ℚ))) = base
  rw [sub_self, zero_div, add_zero, mul_one]

/-- A positive base fee multiplied by one plus a negative adjustment falls. -/
theorem scaled_lt (base x : ℚ) (positive : 0 < base) (negative : x < 0) :
    base * (1 + x) < base := by
  have product := mul_neg_of_pos_of_neg positive negative
  linarith [mul_add base 1 x, mul_one base]

/-- A positive base fee multiplied by one plus a positive adjustment rises. -/
theorem scaled_gt (base x : ℚ) (positive : 0 < base) (above : 0 < x) :
    base < base * (1 + x) := by
  have product := mul_pos positive above
  linarith [mul_add base 1 x, mul_one base]

/-- A block below target lowers the base fee. -/
theorem nextBase_falls (target : ℕ) (base : ℚ) (used : ℕ) (positive : 0 < base)
    (below : used < target) : nextBase target base used < base := by
  have small : (used : ℚ) < (target : ℚ) := Nat.cast_lt.mpr below
  have room : (0 : ℚ) ≤ (used : ℚ) := Nat.cast_nonneg used
  have wide : (0 : ℚ) < 8 * (target : ℚ) := by linarith
  have ratio : ((used : ℚ) - (target : ℚ)) / (8 * (target : ℚ)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) wide
  exact scaled_lt base _ positive ratio

/-- A block above target raises the base fee. -/
theorem nextBase_rises (target : ℕ) (base : ℚ) (used : ℕ) (positive : 0 < base)
    (targeted : 0 < target) (above : target < used) : base < nextBase target base used := by
  have large : (target : ℚ) < (used : ℚ) := Nat.cast_lt.mpr above
  have positiveTarget : (0 : ℚ) < (target : ℚ) := Nat.cast_pos.mpr targeted
  have wide : (0 : ℚ) < 8 * (target : ℚ) := by linarith
  have ratio : 0 < ((used : ℚ) - (target : ℚ)) / (8 * (target : ℚ)) :=
    div_pos (by linarith) wide
  exact scaled_gt base _ positive ratio

/-- An empty block takes an eighth off the base fee. -/
theorem nextBase_empty (target : ℕ) (base : ℚ) (targeted : 0 < target) :
    nextBase target base 0 = base * (7 / 8) := by
  have positiveTarget : (0 : ℚ) < (target : ℚ) := Nat.cast_pos.mpr targeted
  have wide : (0 : ℚ) < 8 * (target : ℚ) := by linarith
  have ratio : (((0 : ℕ) : ℚ) - (target : ℚ)) / (8 * (target : ℚ)) = -(1 / 8) := by
    rw [div_eq_iff wide.ne']
    push_cast
    ring
  show base * (1 + (((0 : ℕ) : ℚ) - (target : ℚ)) / (8 * (target : ℚ))) = base * (7 / 8)
  rw [ratio]
  ring

/-- The base fee never becomes negative. -/
theorem nextBase_nonneg (target : ℕ) (base : ℚ) (used : ℕ) (nonneg : 0 ≤ base) :
    0 ≤ nextBase target base used := by
  by_cases degenerate : target = 0
  · have flat : nextBase target base used = base := by
      show base * (1 + ((used : ℚ) - (target : ℚ)) / (8 * (target : ℚ))) = base
      rw [degenerate]
      norm_num
    rw [flat]
    exact nonneg
  · have positiveTarget : (0 : ℚ) < (target : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero degenerate)
    have room : (0 : ℚ) ≤ (used : ℚ) := Nat.cast_nonneg used
    have wide : (0 : ℚ) < 8 * (target : ℚ) := by linarith
    have bounded : -(1 / 8 : ℚ) ≤ ((used : ℚ) - (target : ℚ)) / (8 * (target : ℚ)) := by
      rw [le_div_iff₀ wide]
      linarith
    show 0 ≤ base * (1 + ((used : ℚ) - (target : ℚ)) / (8 * (target : ℚ)))
    exact mul_nonneg nonneg (by linarith)

/-- The setting of the next block: the same capacity and cost, and the base fee
moved by the number of transactions in the block just built. -/
def Setting.next (s : Setting) (target used : ℕ) : Setting :=
  ⟨s.capacity, nextBase target s.base used, s.cost,
    nextBase_nonneg target s.base used s.base_nonneg, s.cost_nonneg⟩

/-- Honest bids leave the producer no margin, whatever block it builds. -/
theorem honest_bidders_no_margin (s : Setting) (values : Fin n → ℚ) (B : Block n) :
    producerUtility s (honestBids s values) B ≤ 0 :=
  (producer_best s (honestBids s values) B).trans
    (le_of_eq (honest_producer_utility s values))

/-- Against users who bid honestly at whatever base fee is in force, the
producer's total over any number of blocks is at most zero, whatever blocks it
builds and whatever base fees it brings about. -/
theorem honest_bidders_gain_nothing (T : ℕ) (settings : Fin T → Setting)
    (values : Fin T → Fin n → ℚ) (blocks : Fin T → Block n) :
    ∑ t, producerUtility (settings t) (honestBids (settings t) (values t)) (blocks t) ≤ 0 :=
  Finset.sum_nonpos
    (fun t _ => honest_bidders_no_margin (settings t) (values t) (blocks t))

/-- An empty block earns the producer nothing and costs it nothing. -/
theorem empty_utility (s : Setting) (bids : Fin n → ℚ) :
    producerUtility s bids ⟨∅, 0⟩ = 0 := by
  have nothing :
      ∑ k, (if k ∈ (∅ : Finset (Fin n)) then bids k - s.base - s.cost else 0) = 0 :=
    Finset.sum_eq_zero (fun k _ => ite_eq_right (Finset.notMem_empty k))
  show ∑ k, (if k ∈ (∅ : Finset (Fin n)) then bids k - s.base - s.cost else 0) -
    ((0 : ℕ) : ℚ) * (s.base + s.cost) = 0
  rw [nothing]
  norm_num

/-- With one slot and a steady profile, a user that is left out although it
values inclusion above the base fee plus the cost sets the price: the producer
earns at least that user's value less the threshold. -/
theorem left_out_sets_the_price (s : Setting) (slot : s.capacity = 1)
    (values bids : Fin n → ℚ) (k l : Fin n) (two : ∀ m, m = k ∨ m = l)
    (keen : s.base + s.cost < values k) (B : Block n) (best : Best s bids B)
    (steady : Steady s values bids B) (absent : k ∉ B.included) :
    values k - s.base - s.cost ≤ producerUtility s bids B := by
  have idle : userUtility values bids B k = 0 := ite_eq_right absent
  have lHigh : values k ≤ bids l := by
    refine value_le_of_no_gap (s.base + s.cost) (values k) (bids l) keen ?_
    intro b high above
    have top : ∀ m, m ≠ k → bids m < b := by
      intro m other
      rcases two m with same | same
      · exact absurd same other
      · rw [same]
        exact above
    have gain := steady_overbid s values bids B slot steady k b high top
    rw [idle] at gain
    exact gain
  have alone : (⟨{l}, 0⟩ : Block n).Feasible s bids :=
    single_feasible s bids l (by omega) (by linarith [s.cost_nonneg])
  have least := best.optimal ⟨{l}, 0⟩ alone
  have value := single_utility s bids l
  rw [value] at least
  linarith

/-- A contested slot pays the producer. With one slot and two users who both
value inclusion at `w` or more, above the base fee plus the cost, every stable
profile gives the producer at least `w` less that threshold. -/
theorem contested_margin (s : Setting) (slot : s.capacity = 1) (values bids : Fin n → ℚ)
    (i j : Fin n) (distinct : i ≠ j) (two : ∀ m, m = i ∨ m = j) (w : ℚ)
    (worth : s.base + s.cost < w) (least : ∀ m, w ≤ values m) (B : Block n)
    (best : Best s bids B) (steady : Steady s values bids B) :
    w - s.base - s.cost ≤ producerUtility s bids B := by
  by_cases member : i ∈ B.included
  · have absent : j ∉ B.included := by
      intro other
      have both : (∀ k ∈ B.included, s.base ≤ bids k) ∧
          B.included.card + B.fakes ≤ s.capacity := best.feasible
      have fits := both.2
      have small : B.included.card ≤ 1 := by omega
      exact distinct (Finset.card_le_one.mp small i member j other)
    have keen : s.base + s.cost < values j := by linarith [least j]
    have paid := left_out_sets_the_price s slot values bids j i (fun m => (two m).symm)
      keen B best steady absent
    linarith [least j]
  · have keen : s.base + s.cost < values i := by linarith [least i]
    have paid := left_out_sets_the_price s slot values bids i j two keen B best steady member
    linarith [least i]

/-- Steering pays. The producer leaves one block empty and builds the next at
the base fee that follows an empty block. With one slot, if the two users then
waiting both value inclusion at `w` or more, above the new base fee plus the
cost, then whatever was bid in the first block and for every stable profile in
the second, its total over the two blocks is at least `w` less that threshold. -/
theorem steering_pays (s : Setting) (target : ℕ) (slot : s.capacity = 1)
    (first values bids : Fin n → ℚ) (i j : Fin n) (distinct : i ≠ j)
    (two : ∀ m, m = i ∨ m = j) (w : ℚ) (worth : nextBase target s.base 0 + s.cost < w)
    (least : ∀ m, w ≤ values m) (B : Block n) (best : Best (s.next target 0) bids B)
    (steady : Steady (s.next target 0) values bids B) :
    w - nextBase target s.base 0 - s.cost ≤
      producerUtility s first ⟨∅, 0⟩ + producerUtility (s.next target 0) bids B := by
  have margin : w - nextBase target s.base 0 - s.cost ≤
      producerUtility (s.next target 0) bids B :=
    contested_margin (s.next target 0) slot values bids i j distinct two w worth least B
      best steady
  have nothing := empty_utility s first
  rw [nothing, zero_add]
  exact margin

/-- Steering beats honest bidders. Under the conditions of `steering_pays`, an
empty block followed by a contested one gives the producer strictly more than
it gets over any number of blocks from users who bid honestly, at whatever base
fees. -/
theorem steering_beats_honest_bidders (s : Setting) (target : ℕ) (slot : s.capacity = 1)
    (first values bids : Fin n → ℚ) (i j : Fin n) (distinct : i ≠ j)
    (two : ∀ m, m = i ∨ m = j) (w : ℚ) (worth : nextBase target s.base 0 + s.cost < w)
    (least : ∀ m, w ≤ values m) (B : Block n) (best : Best (s.next target 0) bids B)
    (steady : Steady (s.next target 0) values bids B) (T : ℕ) (settings : Fin T → Setting)
    (honestValues : Fin T → Fin n → ℚ) (blocks : Fin T → Block n) :
    ∑ t, producerUtility (settings t) (honestBids (settings t) (honestValues t))
        (blocks t) <
      producerUtility s first ⟨∅, 0⟩ + producerUtility (s.next target 0) bids B := by
  have honest := honest_bidders_gain_nothing T settings honestValues blocks
  have steered := steering_pays s target slot first values bids i j distinct two w worth
    least B best steady
  linarith

/-- The instance: one slot that is also the target, a base fee of eight and a
cost of one. -/
def steeringSetting : Setting := ⟨1, 8, 1, by norm_num, by norm_num⟩

/-- At a base fee of eight and a cost of one, a user that values inclusion at
ten is served by an honest producer, which earns nothing. If the producer
leaves that block empty the base fee falls to seven. With a second user that
values inclusion at nine, both now clear the threshold of eight for one slot:
both bidding nine is stable, and every stable profile pays the producer at
least one. -/
theorem steering_instance :
    nextBase 1 8 0 = 7 ∧
      Stable (steeringSetting.next 1 0) (twoValues 10 9) (twoValues 9 9) ∧
      ∀ (bids : Fin 2 → ℚ) (B : Block 2), Best (steeringSetting.next 1 0) bids B →
        Steady (steeringSetting.next 1 0) (twoValues 10 9) bids B →
        1 ≤ producerUtility (steeringSetting.next 1 0) bids B := by
  have fee : nextBase 1 8 0 = 7 := by
    show (8 : ℚ) * (1 + (((0 : ℕ) : ℚ) - ((1 : ℕ) : ℚ)) / (8 * ((1 : ℕ) : ℚ))) = 7
    norm_num
  have baseIs : (steeringSetting.next 1 0).base = 7 := fee
  have costIs : (steeringSetting.next 1 0).cost = 1 := rfl
  have worth : (steeringSetting.next 1 0).base + (steeringSetting.next 1 0).cost < 9 := by
    rw [baseIs, costIs]
    norm_num
  have two : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
  have distinct : (0 : Fin 2) ≠ 1 := by decide
  have higher : (9 : ℚ) ≤ twoValues 10 9 0 := by
    rw [twoValues_zero]
    norm_num
  have least : ∀ m, (9 : ℚ) ≤ twoValues 10 9 m := by
    intro m
    rcases two m with same | same
    · rw [same]
      exact higher
    · exact le_of_eq (by rw [same, twoValues_one])
  refine ⟨fee, ?_, ?_⟩
  · exact second_value_stable (steeringSetting.next 1 0) rfl (twoValues 10 9) (twoValues 9 9)
      0 1 distinct two 9 worth higher (twoValues_one _ _) (twoValues_zero _ _)
      (twoValues_one _ _)
  · intro bids B best steady
    have margin := contested_margin (steeringSetting.next 1 0) rfl (twoValues 10 9) bids 0 1
      distinct two 9 worth least B best steady
    rw [baseIs, costIs] at margin
    linarith

end Dovetail.Mechanisms.TransactionFee
