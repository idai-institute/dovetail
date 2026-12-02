import Dovetail.Mechanisms.Combinatorial.Protocol

set_option autoImplicit false

/-! Vocabulary of combinatorial auctions of any size, the mechanism lean2exec runs as `combinatorial`.

`n` bidders bid on `m` items with whole-number values from 0 to `bound`. A submission is Dovetail's
`Bid m bound` (a value for every bundle of items) or `none` to abstain. A mechanism's code maps the
submissions to Dovetail's `Result`: who gets each item and what each bidder pays (never negative and
never above `bound`, by the type). The client is bidder 0; the provider holds the other bids.

`reference` is Dovetail's VCG over every assignment (Clarke pivot, Dovetail's tie order): the
mechanism lean2exec runs when every assignment is allowed. -/
namespace Dovetail.Exchange.Combinatorial
open Dovetail.Mechanisms.Combinatorial
open scoped BigOperators

/-- Every bidder's submission: a bid, or `none` to abstain. -/
abbrev Profile (n m bound : ℕ) := Submitted n m bound

/-- Mechanism code: the only thing a candidate chooses. -/
abbrev Code (n m bound : ℕ) := Profile n m bound → Result n m bound

/-- The total value the submissions report for assignment `a`. -/
def welfare {n m bound : ℕ} (r : Profile n m bound) (a : Assignment n m) : ℚ := ∑ i, reported r i a

/-- Dovetail's VCG over every assignment of `m` items to `n` bidders. -/
def reference (n m bound : ℕ) : Code n m bound := settle (fullMenu n m (fun _ => true))

end Dovetail.Exchange.Combinatorial
