import Dovetail.Protocol.Language

/-! Deterministic reference interpreters and finite command scripts. The program
is evaluated by the same interaction-tree interpreter as every other DSL client;
the fold equation is a proved bridge, not an alternative execution semantics. -/
noncomputable section
namespace Dovetail.Protocol

abbrev commandInterface (Command : Type) : Interface := ⟨Command, fun _ => Unit⟩
abbrev commandService {Command State : Type} (initial : State) (step : State → Command → State) :
    Service (commandInterface Command) where
  State := State
  initial := PMF.pure initial
  invoke command state := PMF.pure (step state command, ())

def script {Command : Type} : List Command → Program (commandInterface Command) Unit
  | [] => .pure ()
  | command :: rest => .call command (fun _ => script rest)

theorem eval_script {Command State : Type} (initial : State) (step : State → Command → State)
    (commands : List Command) (state : State) :
    Program.eval (commandService initial step) (script commands) state =
      PMF.pure (commands.foldl step state, ()) := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih =>
    simpa only [script, Program.eval, commandService, PMF.pure_bind, List.foldl_cons] using
      ih (step state command)

theorem run_script {Command State : Type} (initial : State) (step : State → Command → State)
    (commands : List Command) :
    Program.run (commandService initial step) (script commands) =
      PMF.pure (commands.foldl step initial, ()) := by
  simpa only [Program.run, commandService, PMF.pure_bind] using eval_script initial step commands initial
end Dovetail.Protocol
