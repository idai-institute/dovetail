import Dovetail.Finance.MarketMaker.Component

/-! Incentives at an external price.

Fix an external price for the first token in units of the second, and value a
share by its claim on the pool at that price. If the pool's own price equals the
external price at the start, then after every client program the accounts are
together worth no more than they were. Not trading is a best response against
every program, not against a list of alternatives. The proof is the invariant:
the product per share squared never falls, so each share's claim at the starting
price never falls, and what the accounts gain the remaining shares would lose.

The same inequality, read the other way, is the loss of a liquidity provider to
arbitrage: once the pool has been moved to a new price without growing its
product, its reserves are worth no more at that price than the original ones.

The statement is about all accounts together, because one client program may
act for any of them. It says nothing about how value moves between accounts. -/
namespace Dovetail.Finance.MarketMaker
open scoped BigOperators
open Dovetail.Protocol

variable {k : ℕ} {r T1 T2 L F price : ℚ}

/-- The value of one share at an external price. -/
def Pool.claim (price : ℚ) (p : Pool) : ℚ := (price * p.first + p.second) / p.shares

/-- If the pool was aligned with the external price and its product per share
squared has not fallen, a share is worth at least as much as it was. -/
theorem Pool.aligned_claim {start now : Pool} (valid0 : start.Valid) (valid : now.Valid)
    (aligned : price * start.first = start.second) (level : start.perShare ≤ now.perShare) :
    start.claim price ≤ now.claim price := by
  have u0 : 0 < start.first / start.shares := div_pos valid0.1 valid0.2.2
  have v0 : 0 < start.second / start.shares := div_pos valid0.2.1 valid0.2.2
  have u1 : 0 < now.first / now.shares := div_pos valid.1 valid.2.2
  have v1 : 0 < now.second / now.shares := div_pos valid.2.1 valid.2.2
  have product : start.first / start.shares * (start.second / start.shares) ≤
      now.first / now.shares * (now.second / now.shares) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    exact level
  have key := aligned_value u0 v0 u1 v1 product
  have ratio : start.second / start.shares = price * (start.first / start.shares) := by
    rw [← aligned, mul_div_assoc]
  rw [ratio] at key
  have before : (price * start.first + start.second) / start.shares =
      2 * (price * (start.first / start.shares)) := by
    rw [add_div, mul_div_assoc, ratio]
    ring
  have after : (price * now.first + now.second) / now.shares =
      price * (now.first / now.shares) + now.second / now.shares := by
    rw [add_div, mul_div_assoc]
  show (price * start.first + start.second) / start.shares ≤
    (price * now.first + now.second) / now.shares
  rw [before, after]
  by_contra h
  have below := mul_lt_mul_of_pos_left (not_le.mp h) u0
  nlinarith [below, key]

/-- A liquidity provider's loss to arbitrage: reserves moved to a new price
without growing their product are worth no more at that price than the old ones. -/
theorem Pool.provider_loss {start now : Pool} (valid0 : start.Valid) (valid : now.Valid)
    (aligned : price * now.first = now.second)
    (product : now.first * now.second ≤ start.first * start.second) :
    price * now.first + now.second ≤ price * start.first + start.second := by
  have key := aligned_value valid.1 valid.2.1 valid0.1 valid0.2.1 product
  rw [← aligned] at key ⊢
  by_contra h
  have below := mul_lt_mul_of_pos_left (not_le.mp h) valid.1
  nlinarith [below, key]

/-- What the accounts are worth together at an external price: their balances,
and their shares at the pool's claim per share. -/
def Ledger.wealth (price : ℚ) (s : Ledger k) : ℚ :=
  ∑ i, (price * s.first i + s.second i) + (∑ i, s.stake i) * s.pool.claim price

/-- The accounts' wealth is the conserved total minus the claim of the shares
that no account holds. -/
theorem wealth_eq {s : Ledger k} (h : Sound T1 T2 L F s) (price : ℚ) :
    s.wealth price = price * T1 + T2 - L * s.pool.claim price := by
  have sums : ∑ i, (price * s.first i + s.second i) =
      price * ∑ i, s.first i + ∑ i, s.second i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have whole : s.pool.shares * s.pool.claim price = price * s.pool.first + s.pool.second :=
    mul_div_self h.pool.2.2.ne' _
  have stake : ∑ i, s.stake i = s.pool.shares - L := by linarith [h.shares]
  have firsts : ∑ i, s.first i = T1 - s.pool.first := by linarith [h.first]
  have seconds : ∑ i, s.second i = T2 - s.pool.second := by linarith [h.second]
  show ∑ i, (price * s.first i + s.second i) + (∑ i, s.stake i) * s.pool.claim price = _
  rw [sums, stake, sub_mul, whole, firsts, seconds]
  ring

/-- From a pool aligned with the external price, the accounts' wealth cannot rise. -/
theorem wealth_le {start s : Ledger k} (h0 : Sound T1 T2 L start.pool.perShare start)
    (h : Sound T1 T2 L start.pool.perShare s)
    (aligned : price * start.pool.first = start.pool.second) (locked : 0 ≤ L) :
    s.wealth price ≤ start.wealth price := by
  have claims := Pool.aligned_claim h0.pool h.pool aligned h.product
  have scaled := mul_le_mul_of_nonneg_left claims locked
  rw [wealth_eq h price, wealth_eq h0 price]
  linarith

/-- No trade pays at an aligned price: after every client program, however
adaptive or randomised and for whichever accounts it acts, the accounts are
together worth no more at the external price than at the start. -/
theorem every_client_wealth (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (initial : Ledger k)
    (valid : initial.pool.Valid)
    (holdings : ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i)
    (locked : ∑ i, initial.stake i ≤ initial.pool.shares)
    (aligned : price * initial.pool.first = initial.pool.second)
    {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (service r initial)).support,
      out.1.wealth price ≤ initial.wealth price := by
  intro out possible
  have h0 := sound_initial initial valid holdings
  have h := every_client_sound hr0 hr1 initial h0 client out possible
  exact wealth_le h0 h aligned (by linarith)

end Dovetail.Finance.MarketMaker
