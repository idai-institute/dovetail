import Dovetail.Properties.Trace

namespace Dovetail.Library.MonotoneCounter

open Dovetail.Temporal

variable {S : Type*}

/-- A natural-number counter read from the state never decreases along a trace. -/
def MonotoneCounter (count : S → ℕ) : TraceProperty S :=
  fun ρ => ∀ t u, t ≤ u → count (ρ t) ≤ count (ρ u)

/-- A monotone counter never drops below its initial value: a state invariant. -/
theorem stateInvariant_of_monotone (count : S → ℕ) (ρ : Trace S) (h : MonotoneCounter count ρ) :
    Dovetail.Properties.StateInvariant (fun s => count (ρ 0) ≤ count s) ρ := by
  intro t
  exact h 0 t (Nat.zero_le t)

end Dovetail.Library.MonotoneCounter
