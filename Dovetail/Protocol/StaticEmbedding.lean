import Dovetail.Protocol.AdaptiveThreat
import Dovetail.Properties.Privacy

/-! Exact embedding of the existing always-enabled simultaneous coalition
semantics into the adaptive runtime. The machine is a family indexed by the
original private input; coalition code reads that input only through exposed
coalition-owned types. Arbitrary private memory and environment code are retained.
Activation schedules that reveal additional information need their own observer
proof and are deliberately not silently included in this embedding. -/
noncomputable section
namespace Dovetail.Protocol.Adaptive.StaticEmbedding
open Machine
variable {n : ℕ} (A : Arena n) (θ : A.Types) (honest : A.Profile)

abbrev machine : Machine n where
  Input := Unit
  State := A.Hist
  Action := A.Action
  LocalView := A.View
  Leak i := A.PrivateType i × A.View i
  Public := Unit
  EnvAction := A.EnvAction
  EnvView := A.EnvView
  RoundSignal := Unit
  initial _ := (A.initial θ).map History.start
  localView := A.observe
  honest i view := honest i (θ i) view
  publicView _ := ()
  expose i h := (θ i, A.observe i h)
  envObserve := A.envObserve
  signal _ _ := ()
  step h e actions := (A.step (History.current h) e actions).map (History.advance h e actions)

variable (C : Finset (Fin n)) (idle : (i : Fin n) → A.Action i)

def context (environment : A.Environment) : (machine A θ honest).Context where
  initiallyCorrupt := C
  budget := C.card
  initial_budget := le_rfl
  timing := .simultaneous
  active _ := true
  idle := idle
  environments := {environment}
  environments_nonempty := ⟨_, rfl⟩

variable (fallbackTypes : A.Types) (fallbackViews : (i : Fin n) → A.View i)

def ownTypes (observation : (machine A θ honest).Observation) (i : (↑C : Set (Fin n))) :
    A.PrivateType i.val := ((observation.2.2 i.val).getD
      (fallbackTypes i.val, fallbackViews i.val)).1

def ownViews (observation : (machine A θ honest).Observation) (i : (↑C : Set (Fin n))) :
    A.View i.val := ((observation.2.2 i.val).getD
      (fallbackTypes i.val, fallbackViews i.val)).2

variable {Memory : Type} (attack : A.CoalitionPolicy (↑C : Set (Fin n)) Memory)
def policy : (machine A θ honest).Policy Memory :=
  (machine A θ honest).staticPolicy
    (fun observation => attack.initial (ownTypes A θ honest C fallbackTypes fallbackViews observation))
    (fun observation _ memory =>
      (attack.move (ownTypes A θ honest C fallbackTypes fallbackViews observation)
        (ownViews A θ honest C fallbackTypes fallbackViews observation) memory).map fun choice =>
          (fun i => if member : i ∈ C then choice.1 ⟨i, member⟩ else idle i, choice.2))

def project (world : (machine A θ honest).World Memory) : A.CoalitionWorld Memory :=
  (world.state, world.memory)

theorem types_observe (h : A.Hist) :
    ownTypes A θ honest C fallbackTypes fallbackViews ((machine A θ honest).observe C h) =
      fun i : (↑C : Set (Fin n)) => θ i.val := by
  funext i
  simp [ownTypes, Machine.observe, i.property, machine]

theorem views_observe (h : A.Hist) :
    ownViews A θ honest C fallbackTypes fallbackViews ((machine A θ honest).observe C h) =
      fun i : (↑C : Set (Fin n)) => A.observe i.val h := by
  funext i
  simp [ownViews, Machine.observe, i.property, machine]

theorem initial (environment : A.Environment) :
    ((machine A θ honest).startWorld (context A θ honest C idle environment)
      (policy A θ honest C idle fallbackTypes fallbackViews attack) ()).map (project A θ honest) =
    A.coalitionInitial θ attack := by
  simp only [Machine.startWorld, policy, Machine.staticPolicy, context, types_observe]
  simp [machine, project, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, Arena.coalitionInitial]

theorem next (environment : A.Environment) (w : (machine A θ honest).World Memory)
    (corruption : w.corrupted = C) :
    ((machine A θ honest).next (context A θ honest C idle environment)
      (policy A θ honest C idle fallbackTypes fallbackViews attack) environment w).map
      (project A θ honest) =
    A.coalitionNext θ honest environment attack (fun _ => true) (fun i => idle i.val)
      (project A θ honest w) := by
  simp only [Machine.next, policy, Machine.staticPolicy, context, corruption,
    Machine.admit, Finset.union_empty, le_refl, ↓reduceIte, PMF.pure_bind,
    types_observe, views_observe]
  simp only [machine, PMF.map_bind, PMF.bind_map, Machine.finish, PMF.map_comp,
    Arena.coalitionNext, project, ↓reduceIte]
  congr 1
  funext e
  congr 1
  funext actions
  congr 1
  funext choice
  have joint : (fun i => if i ∈ C then (if member : i ∈ C then choice.1 ⟨i, member⟩ else idle i)
      else actions i) = (fun i => @dite (A.Action i) (i ∈ (↑C : Set (Fin n)))
        (Classical.propDecidable _) (fun member => choice.1 ⟨i, member⟩) (fun _ => actions i)) := by
    funext i
    by_cases hi : i ∈ C <;> simp [hi]
  simp only [Function.comp_def, joint, PMF.map_comp, project]

/-- Complete physical history and private memory have exactly the old law.
The adaptive runtime additionally records its declared observation audit log. -/
theorem run (environment : A.Environment) (time : ℕ) :
    ((machine A θ honest).run (context A θ honest C idle environment)
      (policy A θ honest C idle fallbackTypes fallbackViews attack) environment () time).map
      (project A θ honest) =
    A.runCoalition θ honest environment attack (fun _ => true) (fun i => idle i.val) time := by
  induction time with
  | zero => exact initial A θ honest C idle fallbackTypes fallbackViews attack environment
  | succ time ih =>
    simp only [Machine.run, Arena.runCoalition, PMF.map_bind]
    have compare := Properties.map_eq_of_support
      ((machine A θ honest).run (context A θ honest C idle environment)
        (policy A θ honest C idle fallbackTypes fallbackViews attack) environment () time)
      (fun w => ((machine A θ honest).next (context A θ honest C idle environment)
        (policy A θ honest C idle fallbackTypes fallbackViews attack) environment w).map
          (project A θ honest))
      (fun w => A.coalitionNext θ honest environment attack (fun _ => true)
        (fun i => idle i.val) (project A θ honest w)) (by
          intro w hw
          apply next A θ honest C idle fallbackTypes fallbackViews attack environment w
          exact (machine A θ honest).static_run _ _ _ _ _ _ w hw)
    have equal := congrArg (fun law => law.bind id) compare
    simp only [PMF.bind_map, Function.comp_def, id_eq] at equal
    rw [equal]
    have lifted := congrArg (fun law => law.bind
      (A.coalitionNext θ honest environment attack (fun _ => true) (fun i => idle i.val))) ih
    simpa only [PMF.bind_map, Function.comp_def] using lifted
end Dovetail.Protocol.Adaptive.StaticEmbedding
