import Dovetail.Protocol.RustSource
import Dovetail.Protocol.Process
import Dovetail.Protocol.ControllerRefinement

namespace Dovetail.Protocol.RustMachine

/- keep: An extracted honest machine is a controller, not a substrate restricting
malicious participants to honest transitions. Only its own memory is inspected.
The arena's interface determines what requests actually do. -/
/-- Dispatch on entry to waiting, never on each pending poll. -/
def action (before after : State) : Option Request :=
  match before.status with
  | .waiting _ _ _ => none
  | _ => match after.status with
    | .waiting request _ _ => some request
    | _ => none

noncomputable def process (code : List Instruction) (initial : Nat → State) :
    Process Nat Input (Option Request) State where
  initial input := PMF.pure (initial input)
  resume _ memory := .observe fun input =>
    let next := step code memory input
    .emit (action memory next) next

noncomputable def objectProcess (object : List ObjectInstruction) (initial : Nat → State) :
    Process Nat Input (Option Request) State where
  initial input := PMF.pure (initial input)
  resume _ memory := .observe fun input =>
    let next := objectStep object memory input
    .emit (action memory next) next

theorem process_correspondence {source : List Instruction} {object : List ObjectInstruction}
    (certificate : Certificate source object) (initial : Nat → State) :
    objectProcess object initial = process source initial := by
  simp only [objectProcess, process, step_correspondence certificate]

def sourceAction (before after : SourceState) : Option Request :=
  match before.status with
  | .waiting _ _ _ => none
  | _ => match after.status with
    | .waiting request _ _ => some request
    | _ => none

theorem action_erasure (labels : Nat → Control) (before after : State) :
    sourceAction (eraseState labels before) (eraseState labels after) = action before after := by
  cases h : before.status <;> cases h' : after.status <;>
    simp [sourceAction, action, eraseState, eraseStatus, h, h']

noncomputable def sourceProcess (initial : Nat → SourceState) :
    Process Nat Input (Option Request) SourceState where
  initial input := PMF.pure (initial input)
  resume _ memory := .observe fun input =>
    let next := sourceStep memory input
    .emit (sourceAction memory next) next

theorem source_process_resume {body entry code controls}
    (certificate : LoweringCertificate body entry code controls)
    (initial : Nat → State) (privateInput : Nat) (memory : State) (input : Input) :
    (((process code initial).resume privateInput memory).eval none input).map
        (fun out => (out.1, eraseState (controlAt controls) out.2)) =
      ((sourceProcess (fun p => eraseState (controlAt controls) (initial p))).resume privateInput
        (eraseState (controlAt controls) memory)).eval none input := by
  simp [process, sourceProcess, Local.eval, PMF.pure_map,
    ← lowering_step certificate, action_erasure]

/-- Input laws may be correlated and need not describe honest peers. -/
theorem lowering_trace_law {body entry code controls}
    (certificate : LoweringCertificate body entry code controls)
    (initial : State) (law : PMF (List Input)) :
    law.map (sourceTrace (eraseState (controlAt controls) initial)) = law.map (trace code initial) := by
  congr 1
  funext inputs
  exact lowering_trace certificate initial inputs

noncomputable def machineControllers {n : Nat} (A : Arena n)
    (code : Fin n → List Instruction) (initial : (i : Fin n) → A.PrivateType i → State)
    (input : (i : Fin n) → A.View i → Input) (output : (i : Fin n) → Option Request → A.Action i) :
    A.ControllerProfile (fun _ => State) := fun i => {
  initial := fun θ => PMF.pure (initial i θ)
  move := fun _ view memory =>
    let next := step (code i) memory (input i view)
    PMF.pure (output i (action memory next), next) }

noncomputable def sourceControllers {n : Nat} (A : Arena n)
    (initial : (i : Fin n) → A.PrivateType i → SourceState)
    (input : (i : Fin n) → A.View i → Input) (output : (i : Fin n) → Option Request → A.Action i) :
    A.ControllerProfile (fun _ => SourceState) := fun i => {
  initial := fun θ => PMF.pure (initial i θ)
  move := fun _ view memory =>
    let next := sourceStep memory (input i view)
    PMF.pure (output i (sourceAction memory next), next) }

/-- Certified lowering preserves complete global laws in any fixed Dovetail
substrate and information interface. This does not certify a native adapter. -/
theorem context_correspondence {n : Nat} (A : Arena n)
    (body : Fin n → Command) (entry : Fin n → Nat) (code : Fin n → List Instruction)
    (controls : Fin n → List Control)
    (certificates : ∀ i, LoweringCertificate (body i) (entry i) (code i) (controls i))
    (initial : (i : Fin n) → A.PrivateType i → State)
    (input : (i : Fin n) → A.View i → Input) (output : (i : Fin n) → Option Request → A.Action i)
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation) (time : Nat) :
    (A.runControllers θ (machineControllers A code initial input output) environment schedule time).map
        (mapPrivateMemory A (fun i => eraseState (controlAt (controls i)))) =
      A.runControllers θ
        (sourceControllers A (fun i p => eraseState (controlAt (controls i)) (initial i p)) input output)
        environment schedule time := by
  apply controller_run_map
  · intro i p
    simp [machineControllers, sourceControllers, PMF.pure_map]
  · intro i p view memory
    simp [machineControllers, sourceControllers, PMF.pure_map,
      ← lowering_step (certificates i), action_erasure]

/-- Compiling honest participants also preserves runs when any selected peers
use arbitrary controllers with their own memory. No honest-code restriction is
imposed on those peers. Physical realization of the arena remains separate. -/
theorem deviation_correspondence {n : Nat} (A : Arena n)
    (body : Fin n → Command) (entry : Fin n → Nat) (code : Fin n → List Instruction)
    (controls : Fin n → List Control)
    (certificates : ∀ i, LoweringCertificate (body i) (entry i) (code i) (controls i))
    (initial : (i : Fin n) → A.PrivateType i → State)
    (input : (i : Fin n) → A.View i → Input) (output : (i : Fin n) → Option Request → A.Action i)
    {D : Fin n → Type} (deviations : A.ControllerProfile D) (selected : Fin n → Bool)
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation) (time : Nat) :
    (A.runControllers θ (withDeviations A (machineControllers A code initial input output)
      deviations selected) environment schedule time).map
        (fun w => (w.1, fun i => (w.2 i).getRight?)) =
    (A.runControllers θ (withDeviations A
      (sourceControllers A (fun i p => eraseState (controlAt (controls i)) (initial i p)) input output)
      deviations selected) environment schedule time).map
        (fun w => (w.1, fun i => (w.2 i).getRight?)) := by
  apply deviation_observation_law (erase := fun i => eraseState (controlAt (controls i)))
  · intro i p
    simp [machineControllers, sourceControllers, PMF.pure_map]
  · intro i p view memory
    simp [machineControllers, sourceControllers, PMF.pure_map,
      ← lowering_step (certificates i), action_erasure]

/-- The same pooled, arbitrary-memory coalition can coordinate its actions on
both sides. Honest private program representation is its only erased component. -/
theorem coalition_correspondence {n : Nat} (A : Arena n)
    (body : Fin n → Command) (entry : Fin n → Nat) (code : Fin n → List Instruction)
    (controls : Fin n → List Control)
    (certificates : ∀ i, LoweringCertificate (body i) (entry i) (code i) (controls i))
    (initial : (i : Fin n) → A.PrivateType i → State)
    (input : (i : Fin n) → A.View i → Input) (output : (i : Fin n) → Option Request → A.Action i)
    {C : Set (Fin n)} {D : Type} (attack : A.CoalitionPolicy C D)
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation)
    (active : A.Hist → Bool) (time : Nat) :
    (runCoalitionControllers A θ (machineControllers A code initial input output)
      environment schedule attack active time).map (fun w => (w.1.1, w.2)) =
    (runCoalitionControllers A θ
      (sourceControllers A (fun i p => eraseState (controlAt (controls i)) (initial i p)) input output)
      environment schedule attack active time).map (fun w => (w.1.1, w.2)) := by
  apply coalition_controller_observation_law (erase := fun i => eraseState (controlAt (controls i)))
  · intro i p
    simp [machineControllers, sourceControllers, PMF.pure_map]
  · intro i p view memory
    simp [machineControllers, sourceControllers, PMF.pure_map,
      ← lowering_step (certificates i), action_erasure]

end Dovetail.Protocol.RustMachine
