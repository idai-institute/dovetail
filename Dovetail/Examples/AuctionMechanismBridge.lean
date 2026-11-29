import Dovetail.Examples.AuctionMechanism
import Dovetail.Examples.AuctionReports

namespace Dovetail.Examples.Auction
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def naturalReports (r : Reports) : AuctionMechanism.Reports 4 := fun i => (r i).map Fin.val

/-- The executable fold implements the symbolic maximum/priority specification. -/
theorem winner_specification : ∀ (r : Reports) (i : Player), chooseWinner r = some i →
    ∃ b : Bid, r i = some b ∧ ∀ j c, r j = some c →
      c.val ≤ b.val ∧ (c.val = b.val → i ≤ j) := by decide +kernel

theorem empty_specification : ∀ r : Reports, chooseWinner r = none → ∀ i, r i = none := by
  decide +kernel

/-- The executed winner rule agrees with the general second-price auction specification on the
corresponding natural-number reports. -/
theorem winner_agreement (r : Reports) : chooseWinner r = AuctionMechanism.winner (naturalReports r) := by
  cases hw : chooseWinner r with
  | none =>
    apply Eq.symm
    apply (AuctionMechanism.no_sale_iff _).mpr
    intro i
    simp [naturalReports, empty_specification r hw i]
  | some i =>
    apply Eq.symm
    apply (AuctionMechanism.winner_eq_iff _ i).mpr
    obtain ⟨b, hb, maximal⟩ := winner_specification r i hw
    refine ⟨b.val, by simp [naturalReports, hb], ?_⟩
    intro j c hc
    cases hr : r j with
    | none => simp [naturalReports, hr] at hc
    | some d =>
      have eq : d.val = c := by simpa [naturalReports, hr] using hc
      simpa [eq] using maximal j d hr

theorem price_specification : ∀ (r : Reports) (i : Player), chooseWinner r = some i →
    price r = AuctionMechanism.threshold (naturalReports r) i := by decide +kernel

/-- The executed price agrees with the general second-price auction specification on the
corresponding natural-number reports. -/
theorem price_agreement (r : Reports) : price r = AuctionMechanism.price (naturalReports r) := by
  cases hw : chooseWinner r with
  | none =>
    have empty : r = fun _ => none := funext (empty_specification r hw)
    subst r
    rw [AuctionMechanism.price, ← winner_agreement]
    decide
  | some i =>
    rw [AuctionMechanism.price, ← winner_agreement, hw]
    exact price_specification r i hw

theorem highest_bid_allocation (r : Reports) (i : Player) (hw : chooseWinner r = some i) :
    ∃ b, naturalReports r i = some b ∧ ∀ j c, naturalReports r j = some c → c ≤ b :=
  AuctionMechanism.allocation_maximal (by rw [← winner_agreement]; exact hw)

theorem truthful_efficiency (values : Player → Bid) (i : Player)
    (hw : chooseWinner (fun j => some (values j)) = some i) : ∀ j, (values j).val ≤ (values i).val := by
  apply AuctionMechanism.efficient (fun j => (values j).val) i
  rw [winner_agreement] at hw
  exact hw

theorem exact_payment_balance (r : Reports) :
    ∑ i, (if chooseWinner r = some i then price r else 0) = price r := by
  simp_rw [winner_agreement, price_agreement]
  exact AuctionMechanism.exact_payment_balance (naturalReports r)
end Dovetail.Examples.Auction
