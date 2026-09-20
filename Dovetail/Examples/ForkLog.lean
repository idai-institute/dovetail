import Dovetail.Properties.Histories
import Mathlib.Data.Fin.VecNotation

namespace Dovetail.Examples.ForkLog

/-- Each authenticated operation commits to its entire preceding view, including
    its own ID. Signature unforgeability and collision resistance realize this contract. -/
def BoundLog {Id : Type} (binding : Id → List Id) (xs : List Id) : Prop :=
  ∀ p : Fin xs.length, xs.take (p.val + 1) = binding xs[p]

theorem no_join {Id Client : Type} (binding : Id → List Id) (views : Client → List Id)
    (valid : ∀ i, BoundLog binding (views i)) : Properties.NoJoin views := by
  intro i j p q same
  rw [valid i p, valid j q, same]

def binding : Fin 4 → List (Fin 4) := ![[0], [1], [0, 2], [1, 3]]
def views : Fin 2 → List (Fin 4) := ![[0, 2], [1, 3]]
theorem valid_divergent : ∀ i, BoundLog binding (views i) := by
  change ∀ (i : Fin 2) (p : Fin (views i).length), _
  decide

theorem concrete_no_join : Properties.NoJoin views := no_join binding views valid_divergent

theorem convergence_does_not_follow : views 0 ≠ views 1 := by decide

def unboundViews : Fin 2 → List (Fin 4) := ![[0], [1, 0]]
theorem unbound_silent_rejoin : ¬ Properties.NoJoin unboundViews := by
  intro h
  have hp := h 0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hn : (unboundViews 0).take 1 ≠ (unboundViews 1).take 2 := by decide
  exact hn hp
end Dovetail.Examples.ForkLog
