import Dovetail.Protocol.Script

/-! Explicit intermediate states keep reference traces cheap to check. Every
edge is an equality against the actual transition function; the certificate
transports to the original DSL interpreter, without trusting an external trace. -/
namespace Dovetail.Protocol
inductive Steps {State Command : Type} (transition : State → Command → State) :
    State → List Command → State → Prop where
  | refl (state : State) : Steps transition state [] state
  | next {state middle final : State} {command : Command} {rest : List Command} :
      transition state command = middle → Steps transition middle rest final →
      Steps transition state (command :: rest) final

namespace Steps
variable {State Command : Type} {transition : State → Command → State}
  {initial final : State} {commands : List Command}

theorem fold_eq (trace : Steps transition initial commands final) :
    commands.foldl transition initial = final := by
  induction trace with
  | refl state => rfl
  | next edge tail ih => simpa only [List.foldl_cons, edge] using ih

theorem interpreter_eq (trace : Steps transition initial commands final) :
    Program.run (commandService initial transition) (script commands) = PMF.pure (final, ()) := by
  rw [run_script, trace.fold_eq]
end Steps
end Dovetail.Protocol
