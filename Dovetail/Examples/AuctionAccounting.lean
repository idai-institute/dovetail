import Dovetail.Examples.Auction

namespace Dovetail.Examples.Auction
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem derived_ledger_identity (s : State) : ledgerTotal s = 12 := by
  have finite : ∀ (r : Reports),
      (if (chooseWinner r).isSome then price r else 0) +
        (∑ i : Player, if chooseWinner r = some i then 3 - price r else 3) = 12 := by
    decide +kernel
  by_cases h : 3 ≤ s.clock
  · simpa [ledgerTotal, wallet, seller, h] using finite (reports s)
  · simp [ledgerTotal, wallet, seller, h, Fin.sum_univ_succ]

end Dovetail.Examples.Auction
