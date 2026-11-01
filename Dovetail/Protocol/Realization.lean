import Dovetail.Controllers

/-! Exact realization with the same participant, adversary, event and scheduling
interfaces. Concrete storage state is hidden by an explicit history projection.
Extra observable faults/ports require extending the interface before applying this
contract; equality does not justify silently hiding them. -/
noncomputable section
namespace Dovetail.Protocol
variable {n : ℕ}

structure Realization (A : Arena n) where
  State : Type
  project : State → A.State
  initial : A.Types → PMF State
  step : State → A.EnvAction → Joint A.Action → PMF (State × List A.Event)
  initial_eq : ∀ θ, (initial θ).map project = A.initial θ
  step_eq : ∀ s e a, (step s e a).map (fun out => (project out.1, out.2)) = A.step (project s) e a

namespace Realization
variable {A : Arena n} (R : Realization A)

def history (h : History R.State A.EnvAction (Joint A.Action) A.Event) : A.Hist :=
  (R.project h.1, h.2.map (fun round => (round.1, round.2.1, round.2.2.1, R.project round.2.2.2)))

theorem current_history (h : History R.State A.EnvAction (Joint A.Action) A.Event) :
    History.current (R.history h) = R.project (History.current h) := by
  cases h with
  | mk initial rounds => cases rounds <;> rfl

theorem advance_history (h : History R.State A.EnvAction (Joint A.Action) A.Event)
    (e : A.EnvAction) (a : Joint A.Action) (out : R.State × List A.Event) :
    R.history (History.advance h e a out) =
      History.advance (R.history h) e a (R.project out.1, out.2) := rfl

abbrev arena : Arena n where
  State := R.State
  Event := A.Event
  Action := A.Action
  EnvAction := A.EnvAction
  PrivateType := A.PrivateType
  View := A.View
  EnvView := A.EnvView
  initial := R.initial
  step := R.step
  observe i h := A.observe i (R.history h)
  envObserve h := A.envObserve (R.history h)

def world {Memory : Type} (w : R.arena.CoalitionWorld Memory) : A.CoalitionWorld Memory :=
  (R.history w.1, w.2)

/-- Pooled coalitions have exactly the same input/view/memory/action interface on
both sides. This covers all attack policies, not just a selected implementation. -/
def policy {C : Set (Fin n)} {Memory : Type} (attack : R.arena.CoalitionPolicy C Memory) :
    A.CoalitionPolicy C Memory := ⟨attack.initial, attack.move⟩

theorem policy_surjective (C : Set (Fin n)) (Memory : Type) :
    Function.Surjective (R.policy (C := C) (Memory := Memory)) := by
  intro attack
  exact ⟨⟨attack.initial, attack.move⟩, by cases attack; rfl⟩

theorem next_coalition {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (attack : R.arena.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val)
    (w : R.arena.CoalitionWorld Memory) :
    (R.arena.coalitionNext θ honest η attack (fun h => active (R.history h)) idle w).map R.world =
      A.coalitionNext θ honest η (R.policy attack) active idle (R.world w) := by
  classical
  simp only [Arena.coalitionNext, arena, PMF.map_bind, world, policy]
  congr 1
  funext e
  congr 1
  funext a
  congr 1
  funext b
  rw [PMF.map_comp]
  have eq := congrArg (fun law => law.map (fun out =>
    (History.advance (R.history w.1) e
      (fun i => if hi : i ∈ C then b.1 ⟨i, hi⟩ else a i) out, b.2)))
      (R.step_eq (History.current w.1) e (fun i => if hi : i ∈ C then b.1 ⟨i, hi⟩ else a i))
  simp only [PMF.map_comp, Function.comp_def, ← current_history] at eq ⊢
  exact eq

theorem run_coalition {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (attack : R.arena.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) (time : ℕ) :
    (R.arena.runCoalition θ honest η attack (fun h => active (R.history h)) idle time).map R.world =
      A.runCoalition θ honest η (R.policy attack) active idle time := by
  induction time with
  | zero =>
    simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.map_bind, PMF.map_comp, policy]
    have eq := congrArg (fun law : PMF A.State => law.bind (fun s =>
      (attack.initial (fun i => θ i.val)).map (fun m => ((History.start s : A.Hist), m)))) (R.initial_eq θ)
    simp only [PMF.bind_map, Function.comp_def] at eq ⊢
    exact eq
  | succ time ih =>
    simp only [Arena.runCoalition, PMF.map_bind]
    simp_rw [R.next_coalition]
    rw [← ih, PMF.bind_map]
    rfl

theorem coalition_views {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (attack : R.arena.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) (time : ℕ) :
    (R.arena.runCoalition θ honest η attack (fun h => active (R.history h)) idle time).map
        (R.arena.coalitionView (C := C) θ) =
      (A.runCoalition θ honest η (R.policy attack) active idle time).map (A.coalitionView θ) := by
  rw [← R.run_coalition θ honest η attack active idle time, PMF.map_comp]
  rfl

def controllerWorld {Memory : Fin n → Type} (w : R.arena.ControllerWorld Memory) : A.ControllerWorld Memory :=
  (R.history w.1, w.2)

def controllers {Memory : Fin n → Type} (code : R.arena.ControllerProfile Memory) : A.ControllerProfile Memory :=
  fun i => ⟨(code i).initial, (code i).move⟩

def activation (schedule : A.Activation) : R.arena.Activation :=
  ⟨fun h i => schedule.active (R.history h) i, schedule.idle⟩

theorem next_controllers {Memory : Fin n → Type} (θ : A.Types)
    (code : R.arena.ControllerProfile Memory) (η : A.Environment) (schedule : A.Activation)
    (w : R.arena.ControllerWorld Memory) :
    (R.arena.controllerNext θ code η (R.activation schedule) w).map R.controllerWorld =
      A.controllerNext θ (R.controllers code) η schedule (R.controllerWorld w) := by
  simp only [Arena.controllerNext, arena, PMF.map_bind, controllerWorld, controllers, activation]
  congr 1
  funext e
  congr 1
  funext choices
  rw [PMF.map_comp]
  have eq := congrArg (fun law => law.map (fun out =>
    (History.advance (R.history w.1) e (fun i => (choices i).1) out, fun i => (choices i).2)))
      (R.step_eq (History.current w.1) e (fun i => (choices i).1))
  simp only [PMF.map_comp, Function.comp_def, ← current_history] at eq ⊢
  exact eq

theorem run_controllers {Memory : Fin n → Type} (θ : A.Types)
    (code : R.arena.ControllerProfile Memory) (η : A.Environment) (schedule : A.Activation) (time : ℕ) :
    (R.arena.runControllers θ code η (R.activation schedule) time).map R.controllerWorld =
      A.runControllers θ (R.controllers code) η schedule time := by
  induction time with
  | zero =>
    simp only [Arena.runControllers, Arena.controllerInitial, arena, PMF.map_bind, PMF.map_comp, controllers]
    have eq := congrArg (fun law : PMF A.State => law.bind (fun s =>
      (independent (fun i => (code i).initial (θ i))).map
        (fun m => ((History.start s : A.Hist), m)))) (R.initial_eq θ)
    simp only [PMF.bind_map, Function.comp_def] at eq ⊢
    exact eq
  | succ time ih =>
    simp only [Arena.runControllers, PMF.map_bind]
    simp_rw [R.next_controllers]
    rw [← ih, PMF.bind_map]
    rfl

end Realization
end Dovetail.Protocol
