import Duper
import Dovetail.Protocol.Verification

/- Duper reconstructs ordinary Lean proofs; automation introduces no solver axiom. -/
namespace DovetailAutomationTests
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (h₃ : P) : R := by duper [*]

theorem rejected_action_preserves (State : Type) (step : State → State)
    (safe rejected : State → Prop)
    (unchanged : ∀ s, rejected s → step s = s) :
    ∀ s, rejected s → safe s → safe (step s) := by duper [*]
end DovetailAutomationTests

#print axioms DovetailAutomationTests.rejected_action_preserves
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let (_, state) := ((Lean.CollectAxioms.collect `DovetailAutomationTests.rejected_action_preserves).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected automation axiom {ax}"
  logInfo "Duper proof reconstruction audit passed."
