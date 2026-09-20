import Dovetail.Sampling

namespace Dovetail.Examples.OneTimePad
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def encrypt (message key : Fin 4) : Fin 4 :=
  ⟨(message.val ^^^ key.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem single_fibres : ∀ (message cipher : Fin 4),
    Sampling.count (encrypt message) cipher = 1 := by decide +kernel
noncomputable def law (message : Fin 4) : PMF (Fin 4) := Sampling.law (encrypt message)

theorem perfect_privacy : Properties.PerfectPrivacy law (fun _ _ => True) := by
  intro m n _
  apply Sampling.laws_equal
  intro y
  rw [single_fibres, single_fibres]

theorem alternative_opening : ∀ (message key alternative : Fin 4),
    encrypt alternative (encrypt (encrypt message key) alternative) = encrypt message key := by decide

def freshPair (messages keys : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (encrypt messages.1 keys.1, encrypt messages.2 keys.2)
theorem fresh_fibres : ∀ (messages cipher : Fin 4 × Fin 4),
    Sampling.count (freshPair messages) cipher = 1 := by decide +kernel

theorem fresh_pair_privacy (m n : Fin 4 × Fin 4) :
    Sampling.law (freshPair m) = Sampling.law (freshPair n) := by
  apply Sampling.laws_equal
  intro y
  rw [fresh_fibres, fresh_fibres]

def reused (messages : Fin 4 × Fin 4) (key : Fin 4) : Fin 4 × Fin 4 :=
  (encrypt messages.1 key, encrypt messages.2 key)

theorem reuse_disjoint : ∀ k l : Fin 4, reused (0, 0) k ≠ reused (0, 1) l := by decide

theorem reuse_leaks : Sampling.law (reused (0, 0)) ≠ Sampling.law (reused (0, 1)) := by
  intro h
  have he := congrArg (fun p : PMF (Fin 4 × Fin 4) => p (0, 0)) h
  change Sampling.law (reused (0, 0)) (0, 0) = Sampling.law (reused (0, 1)) (0, 0) at he
  rw [Sampling.law_apply, Sampling.law_apply] at he
  have h₀ : Sampling.count (reused (0, 0)) (0, 0) = 1 := by decide +kernel
  have h₁ : Sampling.count (reused (0, 1)) (0, 0) = 0 := by decide +kernel
  rw [h₀, h₁] at he
  norm_num at he
end Dovetail.Examples.OneTimePad
