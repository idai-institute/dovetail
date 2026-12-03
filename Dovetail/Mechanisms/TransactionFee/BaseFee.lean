import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! A transaction fee mechanism with a burned base fee and tips, for one block.

There are `n` users, each with one transaction of the same size, and a block
holds a limited number of transactions. A user has a value for inclusion and
submits a bid. A bid is valid if it is at least the base fee. An included user
pays its bid: the base fee is burned and the rest, the tip, goes to the block
producer. The producer has a cost for each transaction it includes. After
seeing the bids it chooses which users' transactions to include and how many
transactions of its own to add. One of its own transactions earns it nothing
and costs it the burned base fee and its cost.

Honest play: a user bids the smaller of its value and the base fee plus the
producer's cost; the producer includes every transaction whose bid is at least
the base fee plus its cost, and adds none of its own.

Results, for every number of users, capacity, base fee and cost:

* no block and no number of added transactions gives the producer more than the
  honest block, whatever the bids are;
* whatever the bids are, a user that is included only when its bid covers the
  base fee and the cost gets no more than it gets from honest play;
* if the producer and any set of users deviate together while the other users
  bid honestly, the sum of their utilities is no more than under honest play,
  so no side payment among them makes a deviation worthwhile;
* under honest play the producer's utility is zero;
* the honest block fits in the block exactly when the users who value inclusion
  at the base fee plus the cost are no more than the capacity.

The first-price auction is the case of a base fee of zero. The last condition
then says that the users who value inclusion above the producer's cost fit in
the block.

This is one block with a given base fee. How the base fee changes from block to
block, a producer that looks ahead, transactions of different sizes and value
from the order of transactions are not covered. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators

/-- The block's capacity, the base fee, and the producer's cost per transaction. -/
structure Setting where
  capacity : ℕ
  base : ℚ
  cost : ℚ
  base_nonneg : 0 ≤ base
  cost_nonneg : 0 ≤ cost

/-- What the producer builds: the users whose transactions it includes, and the
number of transactions of its own. -/
structure Block (n : ℕ) where
  included : Finset (Fin n)
  fakes : ℕ

variable {n : ℕ}

/-- A block is feasible if every included bid is valid and it fits. -/
def Block.Feasible (s : Setting) (bids : Fin n → ℚ) (B : Block n) : Prop :=
  (∀ i ∈ B.included, s.base ≤ bids i) ∧ B.included.card + B.fakes ≤ s.capacity

/-- A user's utility: its value less its bid if included, nothing otherwise. -/
def userUtility (values bids : Fin n → ℚ) (B : Block n) (i : Fin n) : ℚ :=
  if i ∈ B.included then values i - bids i else 0

/-- The producer's utility: on each included transaction, the bid less the
burned base fee and its cost; on each transaction of its own, the base fee and
its cost are lost. -/
def producerUtility (s : Setting) (bids : Fin n → ℚ) (B : Block n) : ℚ :=
  ∑ i, (if i ∈ B.included then bids i - s.base - s.cost else 0) -
    (B.fakes : ℚ) * (s.base + s.cost)

/-- The sum of the utilities of the producer and a set of users. Payments among
them cancel, so this is what a side agreement can share out. -/
def coalitionUtility (s : Setting) (values bids : Fin n → ℚ) (C : Finset (Fin n))
    (B : Block n) : ℚ :=
  ∑ i, (if i ∈ C then userUtility values bids B i else 0) + producerUtility s bids B

/-- The honest bid: a tip equal to the producer's cost, capped by the value. -/
def honestBid (s : Setting) (v : ℚ) : ℚ := min (s.base + s.cost) v

def honestBids (s : Setting) (values : Fin n → ℚ) : Fin n → ℚ :=
  fun i => honestBid s (values i)

/-- The transactions worth including: those whose bid covers the base fee and
the producer's cost. -/
def eligible (s : Setting) (bids : Fin n → ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s.base + s.cost ≤ bids i)

/-- The honest block: every eligible transaction and none of the producer's own. -/
def honestBlock (s : Setting) (bids : Fin n → ℚ) : Block n := ⟨eligible s bids, 0⟩

/-- What a user gains from honest play. -/
def surplus (s : Setting) (v : ℚ) : ℚ := max (v - s.base - s.cost) 0

/-- The base fee is high enough: the users who value inclusion at the base fee
plus the producer's cost fit in the block. -/
def Uncongested (s : Setting) (values : Fin n → ℚ) : Prop :=
  (eligible s values).card ≤ s.capacity

/-- A transaction is worth including exactly when its bid covers the base fee plus the producer's
cost. -/
theorem mem_eligible {s : Setting} {bids : Fin n → ℚ} {i : Fin n} :
    i ∈ eligible s bids ↔ s.base + s.cost ≤ bids i :=
  Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

/-- A user's honest bid covers the base fee plus the producer's cost exactly when its value does. -/
theorem honest_eligible_iff {s : Setting} {v : ℚ} :
    s.base + s.cost ≤ honestBid s v ↔ s.base + s.cost ≤ v :=
  ⟨fun h => (le_min_iff.mp h).2, fun h => le_min (le_refl _) h⟩

/-- Under honest bids, the transactions worth including are exactly those whose values cover the
base fee plus the producer's cost. -/
theorem eligible_honest (s : Setting) (values : Fin n → ℚ) :
    eligible s (honestBids s values) = eligible s values := by
  ext i
  rw [mem_eligible, mem_eligible]
  exact honest_eligible_iff

/-- Under honest play a user gets its surplus. -/
theorem honest_user_utility (s : Setting) (values : Fin n → ℚ) (i : Fin n) :
    userUtility values (honestBids s values) (honestBlock s (honestBids s values)) i =
      surplus s (values i) := by
  by_cases worth : s.base + s.cost ≤ values i
  · have member : i ∈ (honestBlock s (honestBids s values)).included :=
      (mem_eligible (s := s) (bids := honestBids s values)).mpr (honest_eligible_iff.mpr worth)
    have bid : honestBids s values i = s.base + s.cost := min_eq_left worth
    have paid : userUtility values (honestBids s values)
        (honestBlock s (honestBids s values)) i = values i - honestBids s values i :=
      ite_eq_left member
    have gain : surplus s (values i) = values i - s.base - s.cost :=
      max_eq_left (by linarith)
    rw [paid, gain, bid]
    ring
  · have absent : i ∉ (honestBlock s (honestBids s values)).included := fun member =>
      worth (honest_eligible_iff.mp
        ((mem_eligible (s := s) (bids := honestBids s values)).mp member))
    have paid : userUtility values (honestBids s values)
        (honestBlock s (honestBids s values)) i = 0 := ite_eq_right absent
    have gain : surplus s (values i) = 0 :=
      max_eq_right (by linarith [not_le.mp worth])
    rw [paid, gain]

/-- Under honest play the producer's utility is zero: tips equal its cost. -/
theorem honest_producer_utility (s : Setting) (values : Fin n → ℚ) :
    producerUtility s (honestBids s values) (honestBlock s (honestBids s values)) = 0 := by
  have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if i ∈ (honestBlock s (honestBids s values)).included
        then honestBids s values i - s.base - s.cost else 0) = 0 := by
    intro i _
    by_cases member : i ∈ (honestBlock s (honestBids s values)).included
    · have worth : s.base + s.cost ≤ values i := honest_eligible_iff.mp
        ((mem_eligible (s := s) (bids := honestBids s values)).mp member)
      have bid : honestBids s values i = s.base + s.cost := min_eq_left worth
      have taken : (if i ∈ (honestBlock s (honestBids s values)).included
          then honestBids s values i - s.base - s.cost else 0) =
          honestBids s values i - s.base - s.cost := ite_eq_left member
      rw [taken, bid]
      ring
    · exact ite_eq_right member
  have total := Finset.sum_eq_zero each
  show ∑ i, (if i ∈ (honestBlock s (honestBids s values)).included
      then honestBids s values i - s.base - s.cost else 0) -
    ((0 : ℕ) : ℚ) * (s.base + s.cost) = 0
  rw [total]
  norm_num

/-- Dropping a transaction that loses money and adding one that does not can
only help. -/
theorem included_le_eligible (p q : Prop) [Decidable p] [Decidable q] (x : ℚ)
    (sign : q ↔ 0 ≤ x) : (if p then x else 0) ≤ (if q then x else 0) := by
  by_cases hq : q
  · have right : (if q then x else 0) = x := ite_eq_left hq
    have nonneg : 0 ≤ x := sign.mp hq
    by_cases hp : p
    · have left : (if p then x else 0) = x := ite_eq_left hp
      exact le_of_eq (left.trans right.symm)
    · have left : (if p then x else 0) = 0 := ite_eq_right hp
      exact (le_of_eq left).trans (nonneg.trans (le_of_eq right.symm))
  · have right : (if q then x else 0) = 0 := ite_eq_right hq
    have neg : x ≤ 0 := le_of_lt (not_le.mp (fun h => hq (sign.mpr h)))
    by_cases hp : p
    · have left : (if p then x else 0) = x := ite_eq_left hp
      exact (le_of_eq left).trans (neg.trans (le_of_eq right.symm))
    · have left : (if p then x else 0) = 0 := ite_eq_right hp
      exact le_of_eq (left.trans right.symm)

/-- Whatever the bids are, no block and no number of added transactions gives
the producer more than the honest block. -/
theorem producer_best (s : Setting) (bids : Fin n → ℚ) (B : Block n) :
    producerUtility s bids B ≤ producerUtility s bids (honestBlock s bids) := by
  have sign : ∀ i : Fin n,
      i ∈ (honestBlock s bids).included ↔ 0 ≤ bids i - s.base - s.cost := by
    intro i
    constructor
    · intro member
      have worth := (mem_eligible (s := s) (bids := bids) (i := i)).mp member
      linarith
    · intro nonneg
      exact (mem_eligible (s := s) (bids := bids) (i := i)).mpr (by linarith)
  have sums : ∑ i, (if i ∈ B.included then bids i - s.base - s.cost else 0) ≤
      ∑ i, (if i ∈ (honestBlock s bids).included then bids i - s.base - s.cost else 0) :=
    Finset.sum_le_sum (fun i _ => included_le_eligible _ _ _ (sign i))
  have fakes : 0 ≤ (B.fakes : ℚ) * (s.base + s.cost) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg s.base_nonneg s.cost_nonneg)
  have nothing : ((0 : ℕ) : ℚ) * (s.base + s.cost) = 0 := by norm_num
  show ∑ i, (if i ∈ B.included then bids i - s.base - s.cost else 0) -
      (B.fakes : ℚ) * (s.base + s.cost) ≤
    ∑ i, (if i ∈ (honestBlock s bids).included then bids i - s.base - s.cost else 0) -
      ((0 : ℕ) : ℚ) * (s.base + s.cost)
  linarith

/-- The honest block includes a transaction only if its bid covers the base fee
and the cost. -/
theorem honest_worthwhile (s : Setting) (bids : Fin n → ℚ) (i : Fin n)
    (member : i ∈ (honestBlock s bids).included) : s.base + s.cost ≤ bids i :=
  (mem_eligible (s := s) (bids := bids) (i := i)).mp member

/-- Whatever the bids are, a user that is included only when its bid covers the
base fee and the cost gets at most its surplus. -/
theorem user_bound (s : Setting) (values bids : Fin n → ℚ) (B : Block n) (i : Fin n)
    (worthwhile : i ∈ B.included → s.base + s.cost ≤ bids i) :
    userUtility values bids B i ≤ surplus s (values i) := by
  by_cases member : i ∈ B.included
  · have paid : userUtility values bids B i = values i - bids i := ite_eq_left member
    have worth := worthwhile member
    rw [paid]
    show values i - bids i ≤ max (values i - s.base - s.cost) 0
    linarith [le_max_left (values i - s.base - s.cost) 0]
  · have paid : userUtility values bids B i = 0 := ite_eq_right member
    rw [paid]
    exact le_max_right _ _

/-- No bid does better for a user than honest play, against a producer that
does not include transactions at a loss. -/
theorem honest_bid_best (s : Setting) (values bids : Fin n → ℚ) (B : Block n) (i : Fin n)
    (worthwhile : i ∈ B.included → s.base + s.cost ≤ bids i) :
    userUtility values bids B i ≤
      userUtility values (honestBids s values) (honestBlock s (honestBids s values)) i :=
  (user_bound s values bids B i worthwhile).trans
    (le_of_eq (honest_user_utility s values i).symm)

/-- One user's part of a coalition's total, with the producer's margin on its
transaction: at most the user's surplus if it is in the coalition, and at most
nothing if it is outside and bids no more than the base fee plus the cost. -/
theorem term_bound (inC inB : Prop) [Decidable inC] [Decidable inB] (v b r c : ℚ)
    (outside : ¬ inC → b ≤ r + c) :
    (if inC then (if inB then v - b else 0) else 0) + (if inB then b - r - c else 0) ≤
      (if inC then max (v - r - c) 0 else 0) := by
  by_cases hC : inC
  · by_cases hB : inB
    · rw [ite_eq_left hC, ite_eq_left hC, ite_eq_left hB, ite_eq_left hB] <;>
        linarith [le_max_left (v - r - c) 0]
    · rw [ite_eq_left hC, ite_eq_left hC, ite_eq_right hB, ite_eq_right hB] <;>
        linarith [le_max_right (v - r - c) 0]
  · by_cases hB : inB
    · rw [ite_eq_right hC, ite_eq_right hC, ite_eq_left hB] <;>
        linarith [outside hC]
    · rw [ite_eq_right hC, ite_eq_right hC, ite_eq_right hB] <;> linarith

/-- If the producer and a set of users deviate in any way while the other users
bid honestly, the sum of their utilities is at most the sum of the members'
surpluses. -/
theorem coalition_bound (s : Setting) (values bids : Fin n → ℚ) (C : Finset (Fin n))
    (B : Block n) (outside : ∀ i, i ∉ C → bids i = honestBid s (values i)) :
    coalitionUtility s values bids C B ≤ ∑ i, (if i ∈ C then surplus s (values i) else 0) := by
  have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if i ∈ C then userUtility values bids B i else 0) +
        (if i ∈ B.included then bids i - s.base - s.cost else 0) ≤
      (if i ∈ C then surplus s (values i) else 0) := by
    intro i _
    exact term_bound (i ∈ C) (i ∈ B.included) (values i) (bids i) s.base s.cost
      (fun h => (le_of_eq (outside i h)).trans (min_le_left _ _))
  have sums := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib] at sums
  have fakes : 0 ≤ (B.fakes : ℚ) * (s.base + s.cost) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg s.base_nonneg s.cost_nonneg)
  show ∑ i, (if i ∈ C then userUtility values bids B i else 0) +
      (∑ i, (if i ∈ B.included then bids i - s.base - s.cost else 0) -
        (B.fakes : ℚ) * (s.base + s.cost)) ≤
    ∑ i, (if i ∈ C then surplus s (values i) else 0)
  linarith

/-- Under honest play a coalition's total is the sum of its members' surpluses. -/
theorem honest_coalition (s : Setting) (values : Fin n → ℚ) (C : Finset (Fin n)) :
    coalitionUtility s values (honestBids s values) C (honestBlock s (honestBids s values)) =
      ∑ i, (if i ∈ C then surplus s (values i) else 0) := by
  show ∑ i, (if i ∈ C then userUtility values (honestBids s values)
        (honestBlock s (honestBids s values)) i else 0) +
      producerUtility s (honestBids s values) (honestBlock s (honestBids s values)) = _
  have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if i ∈ C then userUtility values (honestBids s values)
        (honestBlock s (honestBids s values)) i else 0) =
      (if i ∈ C then surplus s (values i) else 0) := by
    intro i _
    rw [honest_user_utility]
  rw [honest_producer_utility, add_zero]
  exact Finset.sum_congr rfl each

/-- No joint deviation by the producer and a set of users raises the sum of
their utilities above honest play, so no side payment makes one worthwhile. -/
theorem coalition_resists (s : Setting) (values bids : Fin n → ℚ) (C : Finset (Fin n))
    (B : Block n) (outside : ∀ i, i ∉ C → bids i = honestBid s (values i)) :
    coalitionUtility s values bids C B ≤
      coalitionUtility s values (honestBids s values) C
        (honestBlock s (honestBids s values)) :=
  (coalition_bound s values bids C B outside).trans
    (le_of_eq (honest_coalition s values C).symm)

/-- If the base fee is high enough, the honest block is feasible. -/
theorem honest_feasible (s : Setting) (values : Fin n → ℚ) (fits : Uncongested s values) :
    (honestBlock s (honestBids s values)).Feasible s (honestBids s values) := by
  show (∀ i ∈ (honestBlock s (honestBids s values)).included,
      s.base ≤ honestBids s values i) ∧
    (eligible s (honestBids s values)).card + 0 ≤ s.capacity
  refine ⟨?_, ?_⟩
  · intro i member
    have worth := (mem_eligible (s := s) (bids := honestBids s values) (i := i)).mp member
    linarith [s.cost_nonneg]
  · rw [eligible_honest, add_zero]
    exact fits

/-- The honest block is feasible only if the base fee is high enough. -/
theorem uncongested_of_feasible (s : Setting) (values : Fin n → ℚ)
    (feasible : (honestBlock s (honestBids s values)).Feasible s (honestBids s values)) :
    Uncongested s values := by
  have both : (∀ i ∈ (honestBlock s (honestBids s values)).included,
      s.base ≤ honestBids s values i) ∧
      (eligible s (honestBids s values)).card + 0 ≤ s.capacity := feasible
  have fits := both.2
  rw [eligible_honest, add_zero] at fits
  exact fits

/-- The first-price auction: no base fee, so nothing is burned. -/
def firstPrice (capacity : ℕ) (cost : ℚ) (cost_nonneg : 0 ≤ cost) : Setting :=
  ⟨capacity, 0, cost, le_refl 0, cost_nonneg⟩

/-- For the first-price auction the condition is that the users who value
inclusion at the producer's cost or more fit in the block. -/
theorem firstPrice_uncongested (capacity : ℕ) (cost : ℚ) (cost_nonneg : 0 ≤ cost)
    (values : Fin n → ℚ) :
    Uncongested (firstPrice capacity cost cost_nonneg) values ↔
      (Finset.univ.filter (fun i => cost ≤ values i)).card ≤ capacity := by
  have same : eligible (firstPrice capacity cost cost_nonneg) values =
      Finset.univ.filter (fun i => cost ≤ values i) := by
    ext i
    rw [mem_eligible, Finset.mem_filter]
    show (0 : ℚ) + cost ≤ values i ↔ i ∈ Finset.univ ∧ cost ≤ values i
    rw [zero_add]
    exact ⟨fun h => ⟨Finset.mem_univ i, h⟩, fun h => h.2⟩
  show (eligible (firstPrice capacity cost cost_nonneg) values).card ≤ capacity ↔ _
  rw [same]

end Dovetail.Mechanisms.TransactionFee
