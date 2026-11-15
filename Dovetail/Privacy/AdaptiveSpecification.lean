import Dovetail.Privacy.Specification
import Dovetail.Protocol.AdaptiveThreat

/-! A reviewed release promise for the adaptive execution. Initial attacker
knowledge is fixed by equality of the actual initial observation laws. Later
corruptions remain inside the quantified experiment: they are not excused by
moving newly learned secrets into an attacker-selected equivalence relation. -/
noncomputable section
namespace Dovetail.Privacy
open Protocol.Adaptive

variable {n : ℕ} {M : Machine n}
def initialObservation (R : M.Request) (input : M.Input) : PMF M.Observation :=
  (M.initial input).map (M.observe R.initiallyCorrupt)

structure AdaptiveReleasePolicy (R : M.Request) where
  Public : ℕ → Type
  release : (time : ℕ) → M.Input → Public time
  Secret : Type
  secret : M.Input → Secret
  protects : ℕ → Prop
  advertised : ∃ time, protects time
  scope : ∀ time, protects time → time ≤ R.horizon
  alternatives : ∀ time, protects time → ∃ x ∈ R.inputs, ∃ y ∈ R.inputs,
    release time x = release time y ∧ initialObservation R x = initialObservation R y ∧
      secret x ≠ secret y

namespace AdaptiveReleasePolicy
variable {R : M.Request} (P : AdaptiveReleasePolicy R)

def Confidential : Prop := R.BoundedConfidentiality (fun time x y =>
  P.protects time ∧ P.release time x = P.release time y ∧
    initialObservation R x = initialObservation R y)

theorem meaningful : ∃ time x y, P.protects time ∧ time ≤ R.horizon ∧
    x ∈ R.inputs ∧ y ∈ R.inputs ∧ P.release time x = P.release time y ∧
    initialObservation R x = initialObservation R y ∧ P.secret x ≠ P.secret y := by
  obtain ⟨time, ht⟩ := P.advertised
  obtain ⟨x, hx, y, hy, hp, hi, hs⟩ := P.alternatives time ht
  exact ⟨time, x, y, ht, P.scope time ht, hx, hy, hp, hi, hs⟩

/-- This conclusion uses the runtime's complete observation, including all
recorded corruptions/rushing signals and retained private memory. -/
theorem full_observation (h : P.Confidential) (time : ℕ) (protects : P.protects time)
    (x y : M.Input) (hx : x ∈ R.inputs) (hy : y ∈ R.inputs)
    («public» : P.release time x = P.release time y)
    (initial : initialObservation R x = initialObservation R y)
    (Memory : Type) (attack : M.Policy Memory) (environment : M.Environment)
    (allowed : environment ∈ R.environments) :
    (M.run R.toContext attack environment x time).map M.observation =
      (M.run R.toContext attack environment y time).map M.observation :=
  h Memory attack environment allowed time (P.scope time protects) x hx y hy
    ⟨protects, «public», initial⟩
end AdaptiveReleasePolicy
end Dovetail.Privacy
