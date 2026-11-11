import Dovetail.Primitives.Interface
import Dovetail.Primitives.AtomicStore

namespace Dovetail.Primitives

/-- A globally scoped atomic register, bound to the full state (or a collision-
    resistant authenticated digest). Ordinary host interference can stall it but
    cannot roll its version backwards. It is stronger than authenticated sealing. -/
noncomputable abbrev versionStore {Value : Type} (initialValue : Value) : Primitive where
  State := Versioned Value
  Call := ℕ × Value
  Reply := Bool
  Attack := Unit
  Leakage := ℕ
  initial := PMF.pure ⟨0, initialValue⟩
  invoke s call :=
    let next := advance s call.1 call.2
    PMF.pure (next.1, next.2, next.1.version, 1)
  interfere s _ := PMF.pure (s, s.version, 0)

/-- Authenticated persistent snapshots, with a host-controlled restore interface.
    This models integrity of sealed state; it deliberately gives no freshness guarantee. -/
structure SealedState (Value : Type) where
  current : Value
  snapshots : List Value
  deriving DecidableEq

def persistSnapshot {Value : Type} (s : SealedState Value) (v : Value) : SealedState Value :=
  ⟨v, v :: s.snapshots⟩

def restore {Value : Type} [DecidableEq Value] (s : SealedState Value) (v : Value) : SealedState Value :=
  if v ∈ s.snapshots then {s with current := v} else s

theorem sealed_current {Value : Type} (s : SealedState Value) (v : Value) :
    (persistSnapshot s v).current ∈ (persistSnapshot s v).snapshots := by simp [persistSnapshot]

theorem restore_authentic {Value : Type} [DecidableEq Value] (s : SealedState Value)
    (h : s.current ∈ s.snapshots) (v : Value) :
    (restore s v).current ∈ (restore s v).snapshots := by
  unfold restore
  split <;> simp_all

theorem authentic_rollback :
    (restore (persistSnapshot (⟨0, [0]⟩ : SealedState ℕ) 1) 0).current = 0 := by decide

/-- Calls are issued by the protected application; adversarial restores remain
    explicit. Leakage is the snapshot count and restore success, not the secret value.
    No assertion about a physical SGX/SEV device is built into this definition. -/
noncomputable abbrev sealing {Value : Type} [DecidableEq Value] (initialValue : Value) : Primitive where
  State := SealedState Value
  Call := Value
  Reply := Unit
  Attack := Value
  Leakage := ℕ × Bool
  initial := PMF.pure ⟨initialValue, [initialValue]⟩
  invoke s value := PMF.pure (persistSnapshot s value, (), ((persistSnapshot s value).snapshots.length, true), 1)
  interfere s value := PMF.pure
    (restore s value, (s.snapshots.length, decide (value ∈ s.snapshots)), 1)
end Dovetail.Primitives
