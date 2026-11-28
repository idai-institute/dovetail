import Dovetail.Mechanisms.Combinatorial.Allocation

/-! Vocabulary of the SATS combinatorial auction family (docs/design/negotiation-loop.md).

Four bidders and five goods. The client is bidder 0; the marketplace holds the other bids. A bid
gives a whole number to every bundle (a `Finset` of goods). A mechanism's code maps the full
profile of bids to a `Result`: who gets which good, and what each bidder pays. The result type is
deliberately plain (no nonnegativity or bound fields), so a wrong mechanism is expressible and the
requirements are what rule it out.

`vcg` is Dovetail's Clarke-pivot mechanism on the full menu, with Dovetail's tie order (the first
maximal assignment, `fullMenu` order). -/
namespace Dovetail.Exchange.Auction
open Dovetail.Mechanisms.Combinatorial Dovetail.Optimization
open scoped BigOperators

/-- Number of bidders, including the client. -/
abbrev bidders : ℕ := 4
/-- Number of goods. -/
abbrev goods : ℕ := 5

/-- The client is bidder 0. -/
def client : Fin bidders := 0

/-- A bid: a whole-number value for every bundle of goods. -/
abbrev Bid := Finset (Fin goods) → ℕ
/-- Every bidder's bid; the client's is entry `client`, the marketplace holds the others. -/
abbrev Profile := Fin bidders → Bid
/-- Each good's owner, if any. -/
abbrev Assignment := Dovetail.Mechanisms.Combinatorial.Assignment bidders goods

/-- What a mechanism outputs. -/
structure Result where
  assignment : Assignment
  payments : Fin bidders → ℚ

/-- Mechanism code: the only thing an auction candidate chooses. -/
abbrev Code := Profile → Result

/-- The bundle bidder `i` receives. -/
def won (out : Result) (i : Fin bidders) : Finset (Fin goods) := bundle out.assignment i

/-- Quasi-linear utility of bidder `i` with true bid `v`. -/
def utility (v : Bid) (i : Fin bidders) (out : Result) : ℚ := (v (won out i) : ℚ) - out.payments i

/-- Reported welfare of an assignment. -/
def welfare (p : Profile) (a : Assignment) : ℚ := ∑ i, (p i (bundle a i) : ℚ)

/-- The full menu of assignments, in Dovetail's tie order. -/
def menu : Menu Assignment := fullMenu bidders goods (fun _ => true)

/-- The bids as Dovetail valuations. -/
def valuations (p : Profile) : Fin bidders → Valuation goods := fun i s => (p i s : ℚ)

/-- The VCG mechanism (Clarke pivot), exactly as Dovetail computes it. -/
def vcg : Code := fun p =>
  { assignment := allocate menu (values (valuations p))
    payments := charge menu (values (valuations p)) }

end Dovetail.Exchange.Auction
