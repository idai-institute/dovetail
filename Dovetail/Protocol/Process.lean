import Dovetail.ControllerGame
import Dovetail.Protocol.Language

/-! Resumable local programs. Each activation evaluates a terminating local tree,
emits at most one typed action, and saves private memory for the next activation.
Waiting emits the substrate's declared idle action. Inactive processes do not run.
The scheduler and the meaning of an action remain explicit arena parameters. -/
noncomputable section
namespace Dovetail.Protocol

inductive Local (View Action Memory : Type) where
  | emit (action : Action) (memory : Memory)
  | wait (memory : Memory)
  | observe (next : View → Local View Action Memory)
  | sample (law : PMF (Action × Memory)) (next : Action × Memory → Local View Action Memory)
  | random (count : ℕ) (law : PMF (Fin count)) (next : Fin count → Local View Action Memory)

namespace Local
variable {V A M : Type}

def eval (idle : A) (view : V) : Local V A M → PMF (A × M)
  | .emit action memory => PMF.pure (action, memory)
  | .wait memory => PMF.pure (idle, memory)
  | .observe next => eval idle view (next view)
  | .sample law next => law.bind (fun choice => eval idle view (next choice))
  | .random _ law next => law.bind (fun choice => eval idle view (next choice))

theorem wait_preserves (idle : A) (view : V) (memory : M) :
    eval idle view (.wait memory) = PMF.pure (idle, memory) := rfl
end Local

/-- The port determines request and reply types; an inbox preserves their dependency.
    An arena chooses which authenticated replies a participant can observe. -/
abbrev Inbox (I : Interface) := Option ((c : I.Call) × I.Reply c)
abbrev PortLocal (I : Interface) (Memory : Type) := Local (Inbox I) I.Call Memory

structure Process (Private View Action Memory : Type) where
  initial : Private → PMF Memory
  resume : Private → Memory → Local View Action Memory

namespace Process
variable {n : ℕ} {A : Arena n} {i : Fin n} {Memory : Type}

def compile (idle : A.Action i)
    (p : Process (A.PrivateType i) (A.View i) (A.Action i) Memory) : A.Controller i Memory :=
  ⟨p.initial, fun input view memory => (p.resume input memory).eval idle view⟩

/-- Reification covers every semantic controller, including randomized malicious
    code. This is not a claim that arbitrary kernels are executable machine code. -/
def ofController (c : A.Controller i Memory) :
    Process (A.PrivateType i) (A.View i) (A.Action i) Memory where
  initial := c.initial
  resume input memory := .observe fun view =>
    .sample (c.move input view memory) (fun out => .emit out.1 out.2)

theorem compile_ofController (idle : A.Action i) (c : A.Controller i Memory) :
    (ofController c).compile idle = c := by
  cases c
  simp [compile, ofController, Local.eval, PMF.bind_pure]

theorem compile_surjective (idle : A.Action i) :
    Function.Surjective (compile (A := A) (Memory := Memory) idle) :=
  fun c => ⟨ofController c, compile_ofController idle c⟩

end Process

namespace Processes
variable {n : ℕ} (A : Arena n) {Memory : Fin n → Type}

abbrev Profile (Memory : Fin n → Type) :=
  (i : Fin n) → Process (A.PrivateType i) (A.View i) (A.Action i) (Memory i)

def compile (schedule : A.Activation) (programs : Profile A Memory) : A.ControllerProfile Memory :=
  fun i => (programs i).compile (schedule.idle i)

/-- Source semantics: independently resume only activated programs, then execute
    the actual arena transition. The full history and all private memories survive. -/
def next (θ : A.Types) (programs : Profile A Memory) (η : A.Environment)
    (schedule : A.Activation) (w : A.ControllerWorld Memory) : PMF (A.ControllerWorld Memory) :=
  (η (A.envObserve w.1)).bind fun e =>
    (independent (fun i => if schedule.active w.1 i then
      ((programs i).resume (θ i) (w.2 i)).eval (schedule.idle i) (A.observe i w.1)
      else PMF.pure (schedule.idle i, w.2 i))).bind fun choices =>
    (A.step (History.current w.1) e (fun i => (choices i).1)).map fun out =>
      (History.advance w.1 e (fun i => (choices i).1) out, fun i => (choices i).2)

def run (θ : A.Types) (programs : Profile A Memory) (η : A.Environment)
    (schedule : A.Activation) : ℕ → PMF (A.ControllerWorld Memory)
  | 0 => (A.initial θ).bind fun s =>
      (independent (fun i => (programs i).initial (θ i))).map fun m => (History.start s, m)
  | t + 1 => (run θ programs η schedule t).bind (next A θ programs η schedule)

theorem execution_agreement (θ : A.Types) (programs : Profile A Memory) (η : A.Environment)
    (schedule : A.Activation) (time : ℕ) :
    run A θ programs η schedule time = A.runControllers θ (compile A schedule programs) η schedule time := by
  induction time with
  | zero => rfl
  | succ time ih => simp only [run, Arena.runControllers, ih]; rfl

theorem observations_agree (θ : A.Types) (programs : Profile A Memory) (η : A.Environment)
    (schedule : A.Activation) (time : ℕ) {View : Type} (observe : A.ControllerWorld Memory → View) :
    (run A θ programs η schedule time).map observe =
      (A.runControllers θ (compile A schedule programs) η schedule time).map observe := by
  rw [execution_agreement]

theorem compile_update (schedule : A.Activation) (programs : Profile A Memory)
    (i : Fin n) (deviation : Process (A.PrivateType i) (A.View i) (A.Action i) (Memory i)) :
    compile A schedule (Function.update programs i deviation) =
      Function.update (compile A schedule programs) i (deviation.compile (schedule.idle i)) := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp [compile]
  · simp [compile, h]

/-- Every permitted deviation is represented, uniformly in the private memory type. -/
theorem all_deviations (schedule : A.Activation) (i : Fin n) (attack : A.Controller i (Memory i)) :
    ∃ deviation : Process (A.PrivateType i) (A.View i) (A.Action i) (Memory i),
      deviation.compile (schedule.idle i) = attack :=
  Process.compile_surjective (schedule.idle i) attack

end Processes

namespace CoalitionProcess
variable {n : ℕ} (A : Arena n) {C : Set (Fin n)} {Memory : Type}

abbrev Code (C : Set (Fin n)) (Memory : Type) :=
  Process ((i : C) → A.PrivateType i.val) ((i : C) → A.View i.val)
    ((i : C) → A.Action i.val) Memory

def compile (idle : (i : C) → A.Action i.val) (p : Code A C Memory) : A.CoalitionPolicy C Memory :=
  ⟨p.initial, fun input view memory => (p.resume input memory).eval idle view⟩

def ofPolicy (attack : A.CoalitionPolicy C Memory) : Code A C Memory where
  initial := attack.initial
  resume input memory := .observe fun view =>
    .sample (attack.move input view memory) (fun out => .emit out.1 out.2)

theorem compile_ofPolicy (idle : (i : C) → A.Action i.val) (attack : A.CoalitionPolicy C Memory) :
    compile A idle (ofPolicy A attack) = attack := by
  cases attack
  simp [compile, ofPolicy, Local.eval, PMF.bind_pure]

/-- Coalition execution retains the original permitted information and memory.
    Honest participants and environment use the same arena execution interpreter. -/
def run (θ : A.Types) (honest : A.Profile) (η : A.Environment)
    (p : Code A C Memory) (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) (time : ℕ) :=
  A.runCoalition θ honest η (compile A idle p) active idle time

theorem all_attacks (θ : A.Types) (honest : A.Profile) (η : A.Environment)
    (attack : A.CoalitionPolicy C Memory) (active : A.Hist → Bool)
    (idle : (i : C) → A.Action i.val) (time : ℕ) :
    run A θ honest η (ofPolicy A attack) active idle time =
      A.runCoalition θ honest η attack active idle time := by
  simp [run, compile_ofPolicy]
end CoalitionProcess
end Dovetail.Protocol
