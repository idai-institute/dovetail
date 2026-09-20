import Dovetail.Sampling
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Dovetail.Examples.Shamir
set_option maxRecDepth 16384
set_option maxHeartbeats 0
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def share (secret slope coordinate : ZMod 5) : ZMod 5 := secret + slope * coordinate

def coordinate (i : Fin 3) : ZMod 5 := (i.val + 1 : ℕ)

theorem one_share_fibres : ∀ (secret : ZMod 5) (i : Fin 3) (value : ZMod 5),
    Sampling.count (fun slope => share secret slope (coordinate i)) value = 1 := by decide +kernel

theorem one_share_privacy (secret other : ZMod 5) (i : Fin 3) :
    Sampling.law (fun slope => share secret slope (coordinate i)) =
    Sampling.law (fun slope => share other slope (coordinate i)) := by
  apply Sampling.laws_equal
  intro value
  rw [one_share_fibres, one_share_fibres]

def reconstruct (x y sx sy : ZMod 5) : ZMod 5 := (sx * y - sy * x) / (y - x)

theorem two_share_reconstruction : ∀ (secret slope : ZMod 5) (i j : Fin 3), i ≠ j →
    reconstruct (coordinate i) (coordinate j)
      (share secret slope (coordinate i)) (share secret slope (coordinate j)) = secret := by
  intro secret slope i j hij
  have distinct : coordinate j - coordinate i ≠ 0 := by
    have h : ∀ i j : Fin 3, i ≠ j → coordinate j - coordinate i ≠ 0 := by decide +kernel
    exact h i j hij
  apply (div_eq_iff distinct).2
  dsimp [share]
  ring

theorem unauthenticated_share_attack :
    reconstruct (coordinate 0) (coordinate 1) 0 1 ≠ (0 : ZMod 5) := by
  norm_num [reconstruct, coordinate]
end Dovetail.Examples.Shamir
