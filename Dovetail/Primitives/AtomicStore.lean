import Dovetail.Prelude

namespace Dovetail.Primitives

/-- The namespace of this register is global to all clones sharing an identity.
    `value` is the state (or its authenticated digest) bound to the version. -/
structure Versioned (Value : Type) where
  version : ℕ
  value : Value
  deriving DecidableEq

def advance {Value : Type} (s : Versioned Value) (expected : ℕ) (value : Value) :
    Versioned Value × Bool :=
  if expected = s.version then (⟨s.version + 1, value⟩, true) else (s, false)

theorem advance_current {Value : Type} (s : Versioned Value) (value : Value) :
    advance s s.version value = (⟨s.version + 1, value⟩, true) := by simp [advance]

theorem advance_stale {Value : Type} (s : Versioned Value) (expected : ℕ) (value : Value)
    (h : expected < s.version) : advance s expected value = (s, false) := by
  simp [advance, Nat.ne_of_lt h]

theorem advance_monotone {Value : Type} (s : Versioned Value) (expected : ℕ) (value : Value) :
    s.version ≤ (advance s expected value).1.version := by
  unfold advance
  split <;> simp

/-- After one successful claim, a competing operation using that same version
    cannot release another authorized effect. -/
theorem duplicate_claim_rejected {Value : Type} (s : Versioned Value) (a b : Value) :
    (advance (advance s s.version a).1 s.version b).2 = false := by
  simp [advance]

/-- Atomicity is a semantic transition guarantee, not implied by a TEE seal. -/
def claimOnce (seen : Bool) : Bool × Bool := if seen then (true, false) else (true, true)

theorem claimOnce_no_second_effect (seen : Bool) :
    (claimOnce (claimOnce seen).1).2 = false := by cases seen <;> decide

end Dovetail.Primitives
