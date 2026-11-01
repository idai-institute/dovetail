import Dovetail.Resources
import Dovetail.Primitives.Emulation

noncomputable section
namespace Dovetail.Resources

def Adversary.budget {allowedOracle : Oracle → Prop} {inputBound : ℕ → ℕ}
    (A : Adversary allowedOracle inputBound) : PolynomialBudget := Classical.choose A.polynomial

theorem Adversary.finishes {allowedOracle : Oracle → Prop} {inputBound : ℕ → ℕ}
    (A : Adversary allowedOracle inputBound) (security : ℕ) (input : Bits)
    (hinput : input.length ≤ inputBound security) (oracle : Oracle) (horacle : allowedOracle oracle)
    (c : Config) (hc : c ∈ (execute A.code oracle (A.budget.bound security)
      (initialConfig input)).support) :
    c.result.isSome = true ∧ c.faulted = false ∧ c.work ≤ A.budget.bound security :=
  Classical.choose_spec A.polynomial security input hinput oracle horacle c hc

/-- Oracle calls are the machine's interactive interface. They can include a
    random-bit port and cryptographic/TEE functionality ports with separate contracts. -/
structure Context where
  oracle : ℕ → Oracle
  input : ℕ → Bits

def Context.Allowed (C : Context) (allowedOracle : Oracle → Prop) (inputBound : ℕ → ℕ) : Prop :=
  ∀ security, allowedOracle (C.oracle security) ∧ (C.input security).length ≤ inputBound security

/-- An executable instantiation of the emulation interface. The run uses finite
    adversary code and its proved polynomial budget. -/
abbrev experiment (allowedOracle : Oracle → Prop) (inputBound : ℕ → ℕ) : Primitives.Experiment Context where
  Attack := Adversary allowedOracle inputBound
  allowedAttack := fun _ => True
  run security adversary context :=
    (execute adversary.code (context.oracle security) (adversary.budget.bound security)
      (initialConfig (context.input security))).map (fun c => c.result.getD false)

/-- The computational adversary class is inhabited by a genuine program whose
    successful termination and charged work are proved, for all input lengths. -/
theorem halt_polynomial (answer : Bool) (allowedOracle : Oracle → Prop) (inputBound : ℕ → ℕ) :
    PolynomialTime [.halt answer] allowedOracle inputBound := by
  refine ⟨⟨1, 0⟩, ?_⟩
  intro security input _ oracle _ c hc
  have he : c = {initialConfig input with work := 1, result := some answer} := by
    simpa [PolynomialBudget.bound, execute, step, transition, stopped, initialConfig] using hc
  subst c
  simp [PolynomialBudget.bound, initialConfig]

def haltAdversary (answer : Bool) (allowedOracle : Oracle → Prop) (inputBound : ℕ → ℕ) :
    Adversary allowedOracle inputBound := ⟨[.halt answer], halt_polynomial answer allowedOracle inputBound⟩
end Dovetail.Resources
