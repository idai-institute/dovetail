import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Dovetail.Consensus.ExperimentSelection

/-- Three signatures among three laboratories overlap beyond one faulty laboratory. -/
theorem quorum : 2 * 3 > 3 + 1 := by decide

/-- Unanimous experiment certificates agree if one signer never signs different roots. -/
theorem agreement : ∀ (issued : Fin 3 → String → Prop) (a b : String) (honest : Fin 3), (∀ x y, issued honest x → issued honest y → x = y) → (∀ n, issued n a) → (∀ n, issued n b) → a = b := by
  intro issued a b honest unique left right
  exact unique a b (left honest) (right honest)

end Dovetail.Consensus.ExperimentSelection
