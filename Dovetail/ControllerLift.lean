import Dovetail.Controllers

/-! Retained honest memory represented in an ordinary Arena.Profile. The request
fixes the memory types and initialization law; the candidate supplies move code.
Only the owner's memory and activation are observable. The embedding preserves
scheduled controller executions. Arbitrary lifted profiles may also act while
inactive, so that attacker class is an over-approximation, not an equivalence. -/
noncomputable section
namespace Dovetail.Arena
variable {n : ℕ} (A : Arena n) (Memory : Fin n → Type)

abbrev controllerArena (seed : (i : Fin n) → A.PrivateType i → PMF (Memory i))
    (schedule : A.Activation) : Arena n where
  State := A.ControllerWorld Memory
  Event := A.Event
  Action i := A.Action i × Memory i
  EnvAction := A.EnvAction
  PrivateType := A.PrivateType
  View i := A.View i × Memory i × Bool
  EnvView := A.EnvView
  initial θ := (A.initial θ).bind fun s =>
    (independent (fun i => seed i (θ i))).map fun m => (History.start s, m)
  step w e choices :=
    let actions := fun i => (choices i).1
    (A.step (History.current w.1) e actions).map fun out =>
      ((History.advance w.1 e actions out, fun i => (choices i).2), out.2)
  observe i h := let w := History.current h
    (A.observe i w.1, w.2 i, schedule.active w.1 i)
  envObserve h := A.envObserve (History.current h).1

def controllerProfile (seed : (i : Fin n) → A.PrivateType i → PMF (Memory i))
    (schedule : A.Activation) (σ : A.ControllerProfile Memory) :
    (A.controllerArena Memory seed schedule).Profile :=
  fun i θ view => if view.2.2 then (σ i).move θ view.1 view.2.1
    else PMF.pure (schedule.idle i, view.2.1)

theorem controllerArena_observe (seed : (i : Fin n) → A.PrivateType i → PMF (Memory i))
    (schedule : A.Activation) (i : Fin n) (h : (A.controllerArena Memory seed schedule).Hist) :
    (A.controllerArena Memory seed schedule).observe i h =
      (A.observe i (History.current h).1, (History.current h).2 i,
        schedule.active (History.current h).1 i) := rfl

theorem controllerArena_next (seed : (i : Fin n) → A.PrivateType i → PMF (Memory i))
    (schedule : A.Activation) (σ : A.ControllerProfile Memory) (θ : A.Types)
    (η : A.Environment) (h : (A.controllerArena Memory seed schedule).Hist) :
    ((A.controllerArena Memory seed schedule).next θ
      (A.controllerProfile Memory seed schedule σ) η h).map History.current =
      A.controllerNext θ σ η schedule (History.current h) := by
  simp [next, controllerArena, controllerProfile, controllerNext,
    PMF.map_bind, PMF.map_comp, Function.comp_def, History.current, History.advance]

/-- Equality of complete original histories and retained memories, hence of any
observable or payoff that factors through them. Initialization is requester-fixed. -/
theorem controllerArena_run (seed : (i : Fin n) → A.PrivateType i → PMF (Memory i))
    (schedule : A.Activation) (σ : A.ControllerProfile Memory)
    (initial : ∀ i, (σ i).initial = seed i) (θ : A.Types) (η : A.Environment) (time : ℕ) :
    ((A.controllerArena Memory seed schedule).run θ
      (A.controllerProfile Memory seed schedule σ) η time).map History.current =
      A.runControllers θ σ η schedule time := by
  induction time with
  | zero =>
    simp [run, runControllers, controllerInitial, controllerArena, initial,
      PMF.map_bind, PMF.map_comp, Function.comp_def, History.current, History.start]
  | succ time ih =>
    simp only [run, runControllers, PMF.map_bind]
    simp_rw [controllerArena_next A Memory seed schedule σ θ η]
    simpa only [PMF.bind_map, Function.comp_def] using
      congrArg (fun law => law.bind (A.controllerNext θ σ η schedule)) ih

end Dovetail.Arena
