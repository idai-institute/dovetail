import Dovetail.Exchange.Combinatorial.Spec

set_option autoImplicit false

/-! Reference package of the combinatorial family: Dovetail's VCG over every assignment, with every
property proved by Dovetail's own theorems about `settle` (`Dovetail.Mechanisms.Combinatorial`):
`dominant`, `participation` and `efficient`, the theorems lean2exec cites for `combinatorial`. One
certificate covers every request of the family, at every size. -/
namespace Dovetail.Exchange.Combinatorial
open Dovetail.Mechanisms.Combinatorial Dovetail.Verification
variable {n m bound : ℕ}

/-- Bidding true values is a dominant strategy (Dovetail's `dominant`). -/
theorem truthful : Truthful (reference n m bound) := dominant (fullMenu n m (fun _ => true)) bound

/-- A truthful bidder never ends with negative utility (Dovetail's `participation`). -/
theorem individually_rational : IndividuallyRational (reference n m bound) :=
  participation (fullMenu n m (fun _ => true)) bound

/-- The assignment maximises the reported welfare (Dovetail's `efficient`). -/
theorem efficient_reference : Efficient (reference n m bound) := fun r a =>
  efficient (fullMenu n m (fun _ => true)) (reported r) a (fullMenu_complete _ a rfl)

/-- The reference is exactly Dovetail's VCG over every assignment. -/
theorem exact_vcg : ExactVCG (reference n m bound) := rfl

/-- The reference has every property of the family. -/
theorem holds (p : Property) : p.holds (reference n m bound) := by
  cases p
  · exact truthful
  · exact individually_rational
  · exact efficient_reference
  · exact exact_vcg

/-- The reference satisfies every request of the family, at its size. -/
theorem certificate (n m bound : ℕ) (names : List String) (nodup : (fixedName :: names).Nodup)
    (known : ∀ q ∈ names, (Property.ofName q).isSome) :
    Certificate ((request n m bound names nodup).bundle (model (reference n m bound))) :=
  certificate_of_all names nodup (reference n m bound) known holds

end Dovetail.Exchange.Combinatorial
