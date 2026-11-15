import Dovetail.Core
import Dovetail.Primitives.Emulation

namespace Dovetail.Primitives

/-- Interactive primitives expose explicit legitimate and adversarial interfaces.
    Leakage and charged work are observable outputs, not hidden implementation facts.
    This is a discrete interface; `KernelArena` supplies continuous semantics. -/
structure Primitive where
  State : Type
  Call : Type
  Reply : Type
  Attack : Type
  Leakage : Type
  initial : PMF State
  invoke : State → Call → PMF (State × Reply × Leakage × ℕ)
  interfere : State → Attack → PMF (State × Leakage × ℕ)

/-- A contract states its assumptions on actual executions. Supplying a primitive
    is not a proof of the contract. Feasibility prevents an empty run domain. -/
structure Contract (History : Type) where
  admissible : History → Prop
  guarantee : History → Prop
  feasible : ∃ h, admissible h

def Realizes {History : Type} (runs : Set History) (C : Contract History) : Prop :=
  (∃ h ∈ runs, C.admissible h) ∧ ∀ h ∈ runs, C.admissible h → C.guarantee h

/-- Ideal signature verification checks provenance. Constructing a token-shaped
    pair does not establish authenticity. Replay is intentionally permitted. -/
structure SignatureState (Key Message : Type) where
  issued : Set (Key × Message)
  compromised : Set Key

def Verifies {Key Message : Type} (s : SignatureState Key Message)
    (key : Key) (message : Message) : Prop :=
  (key, message) ∈ s.issued ∨ key ∈ s.compromised

theorem uncompromised_verification {Key Message : Type}
    (s : SignatureState Key Message) (key : Key) (message : Message)
    (honest : key ∉ s.compromised) (accepted : Verifies s key message) :
    (key, message) ∈ s.issued := accepted.resolve_right honest

/-- Context wrapping preserves emulation only with an admissibility proof for the
    transformed context. This is the explicit closure obligation for composition. -/
abbrev Experiment.wrap {Context Outer : Type} (E : Experiment Context) (plug : Outer → Context) :
    Experiment Outer where
  Attack := E.Attack
  allowedAttack := E.allowedAttack
  run n a z := E.run n a (plug z)

def Emulation.wrap {Context Outer : Type} {R I : Experiment Context}
    {allowed : Context → Prop} {error : ℕ → ℝ} (h : Emulation R I allowed error)
    (plug : Outer → Context) (outerAllowed : Outer → Prop)
    (closed : ∀ z, outerAllowed z → allowed (plug z)) :
    Emulation (R.wrap plug) (I.wrap plug) outerAllowed error where
  simulate := h.simulate
  allowed := h.allowed
  nonnegative := h.nonnegative
  close n a z ha hz := h.close n a (plug z) ha (closed z hz)

end Dovetail.Primitives
