import Dovetail.Mechanisms.TransactionFee.BaseFee

/-! Where the incentive results for a transaction fee mechanism stop.

Each case below removes one condition of the burned base fee with tips and
loses one incentive property.

* **Congestion.** If more users value inclusion strictly above the base fee
  plus the producer's cost than fit in the block, honest bidding is not an
  equilibrium. Whatever feasible block the producer builds from honest bids,
  some such user is left out and gets nothing; if it raises its bid above the
  others, every block that is best for the producer includes it, and it gains.
  For the first-price auction, where the base fee is zero, this is the case
  whenever there is contention for the block.
* **Uniform price.** If every included transaction pays the lowest bid in the
  block, the producer does not want to follow the rule: in an exact instance it
  earns more by leaving out the lowest bid, or by putting a bid of its own in
  its place.
* **A burn that depends on the bid.** If a share of each bid is burned, a user
  and the producer do better together by lowering the on-chain bid and settling
  the difference between themselves. A burn that does not depend on the bid
  cannot be avoided this way.
* **A base fee the producer keeps.** If the producer receives part of the base
  fee, a user who values inclusion below the base fee, but above what is burned
  plus the producer's cost, cannot bid validly without a loss. The producer can
  include it at the base fee and refund part, and both gain. With the whole
  base fee burned no refund does this.

The last three are statements about one transaction or one instance; they are
not general theorems about all mechanisms of their kind. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators
set_option maxRecDepth 8192

variable {n : ℕ}

/-- If one bid is strictly above the base fee plus the cost and no other is,
every block that is best for the producer includes it. -/
theorem outbid_included (s : Setting) (bids : Fin n → ℚ) (i : Fin n) (room : 1 ≤ s.capacity)
    (high : s.base + s.cost < bids i) (others : ∀ j, j ≠ i → bids j ≤ s.base + s.cost)
    (B : Block n)
    (best : ∀ B' : Block n, B'.Feasible s bids →
      producerUtility s bids B' ≤ producerUtility s bids B) :
    i ∈ B.included := by
  by_contra absent
  have each : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ B.included then bids j - s.base - s.cost else 0) ≤ (0 : ℚ) := by
    intro j _
    by_cases member : j ∈ B.included
    · have other : j ≠ i := fun same => absent (by rw [← same]; exact member)
      have cap := others j other
      have taken : (if j ∈ B.included then bids j - s.base - s.cost else 0) =
          bids j - s.base - s.cost := ite_eq_left member
      rw [taken]
      linarith
    · exact le_of_eq (ite_eq_right member)
  have sums : ∑ j, (if j ∈ B.included then bids j - s.base - s.cost else 0) ≤
      ∑ _j : Fin n, (0 : ℚ) := Finset.sum_le_sum each
  rw [Finset.sum_const_zero] at sums
  have fakes : 0 ≤ (B.fakes : ℚ) * (s.base + s.cost) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg s.base_nonneg s.cost_nonneg)
  have low : producerUtility s bids B ≤ 0 := by
    show ∑ j, (if j ∈ B.included then bids j - s.base - s.cost else 0) -
      (B.fakes : ℚ) * (s.base + s.cost) ≤ 0
    linarith
  have feasibleAlone : (⟨{i}, 0⟩ : Block n).Feasible s bids := by
    show (∀ j ∈ ({i} : Finset (Fin n)), s.base ≤ bids j) ∧
      ({i} : Finset (Fin n)).card + 0 ≤ s.capacity
    refine ⟨?_, ?_⟩
    · intro j member
      have same : j = i := Finset.mem_singleton.mp member
      rw [same]
      linarith [s.cost_nonneg]
    · rw [Finset.card_singleton]
      omega
  have alone := best ⟨{i}, 0⟩ feasibleAlone
  have value : producerUtility s bids ⟨{i}, 0⟩ = bids i - s.base - s.cost := by
    have single : ∑ j, (if j ∈ ({i} : Finset (Fin n)) then bids j - s.base - s.cost else 0) =
        (if i ∈ ({i} : Finset (Fin n)) then bids i - s.base - s.cost else 0) := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j _ other
        exact ite_eq_right (fun member => other (Finset.mem_singleton.mp member))
      · intro missing
        exact absurd (Finset.mem_univ i) missing
    have own : (if i ∈ ({i} : Finset (Fin n)) then bids i - s.base - s.cost else 0) =
        bids i - s.base - s.cost := ite_eq_left (Finset.mem_singleton_self i)
    show ∑ j, (if j ∈ ({i} : Finset (Fin n)) then bids j - s.base - s.cost else 0) -
      ((0 : ℕ) : ℚ) * (s.base + s.cost) = bids i - s.base - s.cost
    rw [single, own]
    norm_num
  linarith

/-- Congestion breaks the users' incentive. If more users value inclusion
strictly above the base fee plus the cost than fit in the block, then whatever
feasible block the producer builds from honest bids, some user is left with
nothing and would gain by bidding halfway between that threshold and its value:
every block that is then best for the producer includes it. -/
theorem congested_deviation (s : Setting) (values : Fin n → ℚ) (room : 1 ≤ s.capacity)
    (crowded : s.capacity <
      (Finset.univ.filter (fun i => s.base + s.cost < values i)).card)
    (B : Block n) (feasible : B.Feasible s (honestBids s values)) :
    ∃ i, userUtility values (honestBids s values) B i = 0 ∧
      ∀ bids : Fin n → ℚ, bids i = (s.base + s.cost + values i) / 2 →
        (∀ j, j ≠ i → bids j = honestBids s values j) →
        ∀ B' : Block n,
          (∀ B'' : Block n, B''.Feasible s bids →
            producerUtility s bids B'' ≤ producerUtility s bids B') →
          0 < userUtility values bids B' i := by
  have both : (∀ i ∈ B.included, s.base ≤ honestBids s values i) ∧
      B.included.card + B.fakes ≤ s.capacity := feasible
  have fewer : B.included.card <
      (Finset.univ.filter (fun i => s.base + s.cost < values i)).card := by
    have fits := both.2
    omega
  obtain ⟨i, wants, absent⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  have keen : s.base + s.cost < values i := (Finset.mem_filter.mp wants).2
  refine ⟨i, ite_eq_right absent, ?_⟩
  intro bids own rest B' best
  have high : s.base + s.cost < bids i := by
    rw [own]
    linarith
  have others : ∀ j, j ≠ i → bids j ≤ s.base + s.cost := by
    intro j other
    rw [rest j other]
    exact min_le_left _ _
  have member := outbid_included s bids i room high others B' best
  have paid : userUtility values bids B' i = values i - bids i := ite_eq_left member
  rw [paid, own]
  linarith

/-- The lowest bid in a block. -/
def lowest : List ℚ → ℚ
  | [] => 0
  | b :: rest => rest.foldl min b

/-- Uniform price: every included transaction pays the lowest bid in the block.
The producer's revenue is that price on each of the users' transactions; what
its own transactions pay returns to it. There is no burn and no cost here. -/
def uniformRevenue (users own : List ℚ) : ℚ := (users.length : ℚ) * lowest (users ++ own)

/-- Under a uniform price the producer does not want to follow the rule. With
bids ten, eight and three and room for three, including all of them earns
nine; leaving out the lowest earns sixteen, and so does putting a bid of its
own of eight in its place. -/
theorem uniform_price_instance :
    uniformRevenue [10, 8, 3] [] = 9 ∧ uniformRevenue [10, 8] [] = 16 ∧
      uniformRevenue [10, 8] [8] = 16 := by
  decide +kernel

/-- First-price with a share `β` of each bid burned: what a user with value `v`
and the producer get together when the user is included with bid `b`. -/
def burnTotal (β cost v b : ℚ) : ℚ := (v - b) + (b - β * b - cost)

/-- First-price with a share of each bid burned: lowering an included user's bid raises what the
user and the producer get together by the burned share of the difference between the two bids. -/
theorem burn_saved (β cost v b b' : ℚ) :
    burnTotal β cost v b' = burnTotal β cost v b + β * (b - b') := by
  show (v - b') + (b' - β * b' - cost) = (v - b) + (b - β * b - cost) + β * (b - b')
  ring

/-- A burn that depends on the bid is avoided off-chain: with any share of the
bid burned, the user and the producer get strictly more together from a lower
on-chain bid. -/
theorem proportional_burn_avoided (β cost v b b' : ℚ) (burned : 0 < β) (lower : b' < b) :
    burnTotal β cost v b < burnTotal β cost v b' := by
  have gap : 0 < β * (b - b') := mul_pos burned (sub_pos.mpr lower)
  rw [burn_saved β cost v b b']
  linarith

/-- With a burned base fee `r`, what a user and the producer get together when
the user is included with bid `b`. -/
def fixedTotal (r cost v b : ℚ) : ℚ := (v - b) + (b - r - cost)

/-- A burn that does not depend on the bid cannot be avoided by changing the bid. -/
theorem fixed_burn_unavoidable (r cost v b : ℚ) : fixedTotal r cost v b = v - r - cost := by
  show (v - b) + (b - r - cost) = v - r - cost
  ring

/-- A base fee the producer keeps has no force. Suppose a share `β` of the base
fee `r` is burned and the rest goes to the producer, and a user values
inclusion below `r` but above the burned part plus the producer's cost. Every
valid bid loses the user money, so it stays out and both get nothing. If
instead it bids `r` and the producer includes it and pays back a refund, both
are strictly better off. -/
theorem retained_base_fee_deal (β r cost v : ℚ) (low : v < r) (worth : β * r + cost < v) :
    (∀ b : ℚ, r ≤ b → v - b < 0) ∧
      ∃ refund : ℚ, 0 < (v - r) + refund ∧ 0 < (r - β * r - cost) - refund := by
  refine ⟨fun b valid => by linarith, (r - v) + (v - β * r - cost) / 2, ?_, ?_⟩
  · linarith
  · linarith

/-- With the whole base fee burned no refund does this: a user who values
inclusion at no more than the base fee plus the cost cannot be included at the
base fee with both sides gaining. -/
theorem burned_base_fee_no_deal (r cost v : ℚ) (unworthy : v ≤ r + cost) :
    ¬ ∃ refund : ℚ, 0 < (v - r) + refund ∧ 0 < (r - r - cost) - refund := by
  rintro ⟨refund, user, producer⟩
  linarith

end Dovetail.Mechanisms.TransactionFee
