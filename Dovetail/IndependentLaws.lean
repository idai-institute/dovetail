import Dovetail.Core

namespace Dovetail
/-- Each sampled component is possible under that player's own local distribution. -/
theorem independent_support {n : ℕ} {A : Fin n → Type}
    (p : (i : Fin n) → PMF (A i)) (a : Joint A) (ha : a ∈ (independent p).support) :
    ∀ i, a i ∈ (p i).support := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨head, hh, tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
    obtain ⟨rest, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp tail
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hh
    · exact ih _ _ hr j
end Dovetail
