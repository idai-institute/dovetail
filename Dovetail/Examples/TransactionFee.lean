import Dovetail.Mechanisms.TransactionFee.Nash
import Dovetail.Mechanisms.TransactionFee.Boundaries
import Dovetail.Protocol.Verification
import Mathlib.Data.Fin.VecNotation

/-! Certificate for a transaction fee mechanism with a burned base fee and tips.

The certified model is the fee arena with three users and a block producer, a
block of two, a base fee of five, a cost of one per transaction and amounts up
to twenty. The requirements quantify over every number of players and every
setting.

For the burned base fee: honest play is a Nash profile of the arena's own game
whenever the honest block fits; whatever the bids are, no block beats the
honest block for the producer; a user's honest bid is best whatever the others
bid; no joint deviation by the producer and any set of users raises their
total, whatever the others bid; and the producer earns nothing under honest
play. The first-price auction is the case of a base fee of zero.

Boundaries: with more users who value inclusion than fit in the block, honest
bidding is not an equilibrium; under a uniform price the producer does not
follow the rule; a burn that depends on the bid is avoided off-chain; and a
base fee the producer keeps has no force.

One block with a given base fee, a producer that cares about this block only,
transactions of one size, and no value from their order. How the base fee
changes from block to block is not covered. -/
noncomputable section
namespace Dovetail.Examples.TransactionFee
open Mechanisms.TransactionFee
open scoped BigOperators
set_option maxRecDepth 8192

/-- The certified market: players zero to two are users and player three
produces the block; a block of two, a base fee of five, a cost of one, and
amounts up to twenty. -/
def typical : Market 4 := ⟨3, 2, 5, 1, 20⟩

/-- Values ten, three and eight for the users. Two of them value inclusion at
the base fee plus the cost, which is what the block holds. -/
def typicalValues : Fin 4 → Fin (typical.limit + 1) := ![10, 3, 8, 0]

theorem typical_fits : Fits typical typicalValues := by
  show (eligible typical.setting (honestAmounts typical typicalValues)).card ≤
    typical.capacity
  decide +kernel

abbrev model : Verification.Model 4 := ⟨arena typical, context typical, honest typical,
  "One block of a chain whose transaction fee mechanism has a burned base fee and tips. Each user has one transaction of the same size and a private value for its inclusion, and places a bid without seeing the others'. A bid is valid if it is at least the base fee. The block producer then sees the bids and submits a block: a set of valid transactions and a number of its own, within the capacity. A block that is not feasible is replaced by the empty block. An included user pays its bid; the base fee is burned and the rest goes to the producer, which bears a cost per included transaction. Amounts are whole numbers up to a limit. The base fee is given; bids are binding once seen; the burn is enforced; the producer's cost is common knowledge and it cares about this block only. The certified instance has three users, a block of two, a base fee of five, a cost of one and amounts up to twenty. Requirements that quantify over markets and settings hold for every number of players."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/honest-play-reaches-one-outcome",
    ∀ (m : ℕ) (M : Market m) (θ : (arena M).Types) (h : (arena M).Hist),
      h ∈ ((arena M).run θ (honest M) (environment M) 2).support →
      History.current h = honestTable M θ⟩,
  ⟨"semantics/honest-payoffs-are-the-surpluses-and-zero",
    ∀ (m : ℕ) (M : Market m) (θ : (arena M).Types), Fits M θ →
      (∀ j, j ≠ M.producer →
        ((context M).game θ (environment M) (environment_mem M)).payoff (honest M) j =
          (surplus M.setting (M.values θ j) : ℝ)) ∧
      ((context M).game θ (environment M) (environment_mem M)).payoff (honest M)
        M.producer = 0⟩,
  ⟨"incentive/honest-play-is-nash-when-the-honest-block-fits",
    ∀ (m : ℕ) (M : Market m) (θ : (arena M).Types), Fits M θ →
      ((context M).game θ (environment M) (environment_mem M)).Nash (honest M)⟩,
  ⟨"incentive/no-block-beats-the-honest-block-for-the-producer",
    ∀ (n : ℕ) (s : Setting) (bids : Fin n → ℚ) (B : Block n),
      producerUtility s bids B ≤ producerUtility s bids (honestBlock s bids)⟩,
  ⟨"incentive/honest-block-may-be-built-with-room-for-every-user",
    ∀ (n : ℕ) (s : Setting) (bids : Fin n → ℚ), n ≤ s.capacity →
      (honestBlock s bids).Feasible s bids⟩,
  ⟨"incentive/honest-bid-is-best-whatever-the-others-bid",
    ∀ (n : ℕ) (s : Setting) (values bids truthful : Fin n → ℚ) (i : Fin n),
      truthful i = honestBid s (values i) →
      userUtility values bids (honestBlock s bids) i ≤
        userUtility values truthful (honestBlock s truthful) i⟩,
  ⟨"incentive/no-side-contract-pays-for-any-coalition",
    ∀ (n : ℕ) (s : Setting) (values bids truthful : Fin n → ℚ) (C : Finset (Fin n))
      (B : Block n), (∀ i, i ∈ C → truthful i = honestBid s (values i)) →
      (∀ i, i ∉ C → truthful i = bids i) →
      coalitionUtility s values bids C B ≤
        coalitionUtility s values truthful C (honestBlock s truthful)⟩,
  ⟨"revenue/producer-earns-nothing-under-honest-play",
    ∀ (n : ℕ) (s : Setting) (reports : Fin n → ℚ),
      producerUtility s (honestBids s reports) (honestBlock s (honestBids s reports)) = 0⟩,
  ⟨"first-price/is-the-case-of-a-zero-base-fee",
    ∀ (n : ℕ) (capacity : ℕ) (cost : ℚ) (cost_nonneg : 0 ≤ cost) (values : Fin n → ℚ),
      Uncongested (firstPrice capacity cost cost_nonneg) values ↔
        (Finset.univ.filter (fun i => cost ≤ values i)).card ≤ capacity⟩,
  ⟨"boundary/congestion-breaks-the-users-incentive",
    ∀ (n : ℕ) (s : Setting) (values : Fin n → ℚ), 1 ≤ s.capacity →
      s.capacity < (Finset.univ.filter (fun i => s.base + s.cost < values i)).card →
      ∀ B : Block n, B.Feasible s (honestBids s values) →
        ∃ i, userUtility values (honestBids s values) B i = 0 ∧
          ∀ bids : Fin n → ℚ, bids i = (s.base + s.cost + values i) / 2 →
            (∀ j, j ≠ i → bids j = honestBids s values j) →
            ∀ B' : Block n,
              (∀ B'' : Block n, B''.Feasible s bids →
                producerUtility s bids B'' ≤ producerUtility s bids B') →
              0 < userUtility values bids B' i⟩,
  ⟨"boundary/uniform-price-producer-does-not-follow-the-rule",
    uniformRevenue [10, 8, 3] [] = 9 ∧ uniformRevenue [10, 8] [] = 16 ∧
      uniformRevenue [10, 8] [8] = 16⟩,
  ⟨"boundary/burn-that-depends-on-the-bid-is-avoided-off-chain",
    ∀ (β cost v b b' : ℚ), 0 < β → b' < b → burnTotal β cost v b < burnTotal β cost v b'⟩,
  ⟨"boundary/burn-that-does-not-depend-on-the-bid-cannot-be-avoided",
    ∀ (r cost v b : ℚ), fixedTotal r cost v b = v - r - cost⟩,
  ⟨"boundary/base-fee-kept-by-the-producer-has-no-force",
    ∀ (β r cost v : ℚ), v < r → β * r + cost < v →
      (∀ b : ℚ, r ≤ b → v - b < 0) ∧
        ∃ refund : ℚ, 0 < (v - r) + refund ∧ 0 < (r - β * r - cost) - refund⟩,
  ⟨"boundary/burned-base-fee-admits-no-such-deal",
    ∀ (r cost v : ℚ), v ≤ r + cost →
      ¬ ∃ refund : ℚ, 0 < (v - r) + refund ∧ 0 < (r - r - cost) - refund⟩,
  ⟨"instance/certified-market-honest-play-is-nash",
    ((context typical).game typicalValues (environment typical)
      (environment_mem typical)).Nash (honest typical)⟩]

abbrev bundle : Verification.Bundle 4 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact fun _ M θ h reached => honest_reaches M θ h reached
  · exact fun _ M θ fits => ⟨fun j user => honest_user_payoff M θ j user fits,
      honest_producer_payoff M θ fits⟩
  · exact fun _ M θ fits => honest_nash M θ fits
  · exact fun _ s bids B => producer_best s bids B
  · exact fun _ s bids room => honestBlock_feasible_of_room s bids room
  · exact fun _ s values bids truthful i own => user_dominant s values bids truthful i own
  · exact fun _ s values bids truthful C B members outsiders =>
      coalition_dominant s values bids truthful C B members outsiders
  · exact fun _ s reports => honest_producer_utility s reports
  · exact fun _ capacity cost cost_nonneg values =>
      firstPrice_uncongested capacity cost cost_nonneg values
  · exact fun _ s values room crowded B feasible =>
      congested_deviation s values room crowded B feasible
  · exact uniform_price_instance
  · exact fun β cost v b b' burned lower => proportional_burn_avoided β cost v b b' burned lower
  · exact fun r cost v b => fixed_burn_unavoidable r cost v b
  · exact fun β r cost v low worthIt => retained_base_fee_deal β r cost v low worthIt
  · exact fun r cost v unworthy => burned_base_fee_no_deal r cost v unworthy
  · exact honest_nash typical typicalValues typical_fits

end Dovetail.Examples.TransactionFee
