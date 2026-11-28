import Dovetail.Mechanisms.TransactionFee.BaseFee

/-! The burned base fee with tips when every transaction fits in the block.

`BaseFee` compares deviations with the outcome in which everyone is honest.
This file gives the stronger forms in which the other users' bids are
arbitrary. They are the three properties of Chung and Shi, "Foundations of
Transaction Fee Mechanism Design", for the mechanism in which a user who
reports a value has the honest bid for that value placed for it:

* user incentive compatibility: with the producer building the honest block, a
  user's utility is greatest at its honest bid, whatever the others bid;
* miner incentive compatibility: whatever the bids are, the producer's utility
  is greatest at the honest block;
* side-contract-proofness for coalitions of every size: for the producer and
  any set of users, the sum of their utilities is greatest when those users bid
  honestly and the producer builds the honest block, whatever the others bid.

The inequalities hold for every capacity. What capacity decides is whether the
honest block is one the producer may build: it always is when the block has
room for every user. With a smaller block the honest block may not fit, and
`Boundaries` shows that honest bidding then stops being an equilibrium. That is
in line with their result that with a finite block no mechanism other than the
trivial one has the first and third properties together.

Their model has no cost for the producer. With a cost of zero the honest tip is
zero, and the producer's revenue is zero whatever values are reported, in line
with their result that the first and third properties together leave the
producer no revenue. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators

variable {n : ℕ}

/-- A user that bids honestly gets its surplus from the honest block, whatever
the others bid. -/
theorem honest_own_utility (s : Setting) (values bids : Fin n → ℚ) (i : Fin n)
    (own : bids i = honestBid s (values i)) :
    userUtility values bids (honestBlock s bids) i = surplus s (values i) := by
  by_cases worth : s.base + s.cost ≤ values i
  · have bid : bids i = s.base + s.cost := own.trans (min_eq_left worth)
    have member : i ∈ (honestBlock s bids).included :=
      (mem_eligible (s := s) (bids := bids) (i := i)).mpr (le_of_eq bid.symm)
    have paid : userUtility values bids (honestBlock s bids) i = values i - bids i :=
      ite_eq_left member
    have gain : surplus s (values i) = values i - s.base - s.cost :=
      max_eq_left (by linarith)
    rw [paid, gain, bid]
    ring
  · have small : bids i < s.base + s.cost := by
      rw [own]
      exact lt_of_le_of_lt (min_le_right _ _) (not_le.mp worth)
    have absent : i ∉ (honestBlock s bids).included := fun member =>
      absurd ((mem_eligible (s := s) (bids := bids) (i := i)).mp member) (not_le.mpr small)
    have paid : userUtility values bids (honestBlock s bids) i = 0 := ite_eq_right absent
    have gain : surplus s (values i) = 0 :=
      max_eq_right (by linarith [not_le.mp worth])
    rw [paid, gain]

/-- The producer makes nothing on the transaction of a user that bids honestly. -/
theorem honest_own_margin (s : Setting) (bids : Fin n → ℚ) (i : Fin n) (v : ℚ)
    (own : bids i = honestBid s v) :
    (if i ∈ (honestBlock s bids).included then bids i - s.base - s.cost else 0) = 0 := by
  by_cases member : i ∈ (honestBlock s bids).included
  · have worth := (mem_eligible (s := s) (bids := bids) (i := i)).mp member
    have cap : bids i ≤ s.base + s.cost := by
      rw [own]
      exact min_le_left _ _
    have taken : (if i ∈ (honestBlock s bids).included then bids i - s.base - s.cost else 0) =
        bids i - s.base - s.cost := ite_eq_left member
    rw [taken]
    linarith
  · exact ite_eq_right member

/-- User incentive compatibility. With the producer building the honest block,
a user does at least as well with its honest bid as with any other, whatever
the other users bid. The two bid profiles may differ in any way; only the
user's own bid matters to it. -/
theorem user_dominant (s : Setting) (values bids truthful : Fin n → ℚ) (i : Fin n)
    (own : truthful i = honestBid s (values i)) :
    userUtility values bids (honestBlock s bids) i ≤
      userUtility values truthful (honestBlock s truthful) i :=
  (user_bound s values bids (honestBlock s bids) i (honest_worthwhile s bids i)).trans
    (le_of_eq (honest_own_utility s values truthful i own).symm)

/-- The honest block is one the producer may build whenever its transactions fit. -/
theorem honestBlock_feasible (s : Setting) (bids : Fin n → ℚ)
    (fits : (eligible s bids).card ≤ s.capacity) : (honestBlock s bids).Feasible s bids := by
  show (∀ i ∈ (honestBlock s bids).included, s.base ≤ bids i) ∧
    (eligible s bids).card + 0 ≤ s.capacity
  refine ⟨?_, ?_⟩
  · intro i member
    have worth := (mem_eligible (s := s) (bids := bids) (i := i)).mp member
    linarith [s.cost_nonneg]
  · rw [add_zero]
    exact fits

/-- With room for every user, the honest block may always be built. -/
theorem honestBlock_feasible_of_room (s : Setting) (bids : Fin n → ℚ)
    (room : n ≤ s.capacity) : (honestBlock s bids).Feasible s bids := by
  have bound : (eligible s bids).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ (eligible s bids)
  rw [Fintype.card_fin] at bound
  exact honestBlock_feasible s bids (bound.trans room)

/-- Miner incentive compatibility. With room for every user, whatever the bids
are the honest block may be built and no block does better for the producer. -/
theorem producer_dominant (s : Setting) (bids : Fin n → ℚ) (room : n ≤ s.capacity) :
    (honestBlock s bids).Feasible s bids ∧
      ∀ B : Block n, producerUtility s bids B ≤ producerUtility s bids (honestBlock s bids) :=
  ⟨honestBlock_feasible_of_room s bids room, producer_best s bids⟩

/-- Side-contract-proofness for coalitions of every size. Take the producer and
any set of users. Whatever the other users bid, whatever the members bid and
whatever block the producer builds, the sum of their utilities is at most what
it is when the members bid honestly and the producer builds the honest block. -/
theorem coalition_dominant (s : Setting) (values bids truthful : Fin n → ℚ)
    (C : Finset (Fin n)) (B : Block n)
    (members : ∀ i, i ∈ C → truthful i = honestBid s (values i))
    (outsiders : ∀ i, i ∉ C → truthful i = bids i) :
    coalitionUtility s values bids C B ≤
      coalitionUtility s values truthful C (honestBlock s truthful) := by
  have each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if i ∈ C then userUtility values bids B i else 0) +
        (if i ∈ B.included then bids i - s.base - s.cost else 0) ≤
      (if i ∈ C then userUtility values truthful (honestBlock s truthful) i else 0) +
        (if i ∈ (honestBlock s truthful).included
          then truthful i - s.base - s.cost else 0) := by
    intro i _
    by_cases inC : i ∈ C
    · have own := members i inC
      have right : userUtility values truthful (honestBlock s truthful) i =
          surplus s (values i) := honest_own_utility s values truthful i own
      have margin : (if i ∈ (honestBlock s truthful).included
          then truthful i - s.base - s.cost else 0) = 0 :=
        honest_own_margin s truthful i (values i) own
      have left : userUtility values bids B i +
          (if i ∈ B.included then bids i - s.base - s.cost else 0) ≤
          surplus s (values i) := by
        by_cases inB : i ∈ B.included
        · have paid : userUtility values bids B i = values i - bids i := ite_eq_left inB
          have taken : (if i ∈ B.included then bids i - s.base - s.cost else 0) =
              bids i - s.base - s.cost := ite_eq_left inB
          rw [paid, taken]
          show values i - bids i + (bids i - s.base - s.cost) ≤
            max (values i - s.base - s.cost) 0
          linarith [le_max_left (values i - s.base - s.cost) 0]
        · have paid : userUtility values bids B i = 0 := ite_eq_right inB
          have taken : (if i ∈ B.included then bids i - s.base - s.cost else 0) = 0 :=
            ite_eq_right inB
          rw [paid, taken]
          show (0 : ℚ) + 0 ≤ max (values i - s.base - s.cost) 0
          linarith [le_max_right (values i - s.base - s.cost) 0]
      rw [ite_eq_left inC, ite_eq_left inC]
      linarith
    · have same := outsiders i inC
      have sign : i ∈ (honestBlock s truthful).included ↔
          0 ≤ bids i - s.base - s.cost := by
        constructor
        · intro member
          have worth := (mem_eligible (s := s) (bids := truthful) (i := i)).mp member
          rw [same] at worth
          linarith
        · intro nonneg
          refine (mem_eligible (s := s) (bids := truthful) (i := i)).mpr ?_
          rw [same]
          linarith
      have step : (if i ∈ B.included then bids i - s.base - s.cost else 0) ≤
          (if i ∈ (honestBlock s truthful).included then bids i - s.base - s.cost else 0) :=
        included_le_eligible _ _ _ sign
      rw [ite_eq_right inC, ite_eq_right inC, same]
      linarith
  have sums := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at sums
  have fakes : 0 ≤ (B.fakes : ℚ) * (s.base + s.cost) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg s.base_nonneg s.cost_nonneg)
  have nothing : ((0 : ℕ) : ℚ) * (s.base + s.cost) = 0 := by norm_num
  show ∑ i, (if i ∈ C then userUtility values bids B i else 0) +
      (∑ i, (if i ∈ B.included then bids i - s.base - s.cost else 0) -
        (B.fakes : ℚ) * (s.base + s.cost)) ≤
    ∑ i, (if i ∈ C then userUtility values truthful (honestBlock s truthful) i else 0) +
      (∑ i, (if i ∈ (honestBlock s truthful).included
          then truthful i - s.base - s.cost else 0) -
        ((0 : ℕ) : ℚ) * (s.base + s.cost))
  linarith

/-- The producer's utility is zero whatever values are reported, when every
user's bid is the honest bid for its report. With no cost this is its revenue. -/
theorem reported_zero_profit (s : Setting) (reports : Fin n → ℚ) :
    producerUtility s (honestBids s reports) (honestBlock s (honestBids s reports)) = 0 :=
  honest_producer_utility s reports

end Dovetail.Mechanisms.TransactionFee
