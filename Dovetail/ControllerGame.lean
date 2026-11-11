import Dovetail.Controllers
import Dovetail.Bayesian
import Dovetail.StrategyUpdate

noncomputable section
namespace Dovetail.Arena
variable {n : ℕ} (A : Arena n)

theorem controllerInitial_invariant {Memory : Fin n → Type} (θ : A.Types)
    (σ : A.ControllerProfile Memory) {I : A.State → Prop} (inv : A.Invariant θ I) :
    ∀ w ∈ (A.controllerInitial θ σ).support, I (History.current w.1) := by
  intro w hw
  obtain ⟨s, hs, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨m, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact inv.initial s hs

theorem controllerNext_invariant {Memory : Fin n → Type} (θ : A.Types)
    (σ : A.ControllerProfile Memory) (η : A.Environment) (schedule : A.Activation)
    {I : A.State → Prop} (inv : A.Invariant θ I) {w : A.ControllerWorld Memory}
    (safe : I (History.current w.1)) :
    ∀ w' ∈ (A.controllerNext θ σ η schedule w).support, I (History.current w'.1) := by
  intro w' hw
  obtain ⟨e, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨a, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact inv.preserved _ _ safe ⟨e, fun i => (a i).1, out.2, ho⟩

theorem runControllers_invariant {Memory : Fin n → Type} (θ : A.Types)
    (σ : A.ControllerProfile Memory) (η : A.Environment) (schedule : A.Activation)
    {I : A.State → Prop} (inv : A.Invariant θ I) (time : ℕ) :
    ∀ w ∈ (A.runControllers θ σ η schedule time).support, I (History.current w.1) := by
  induction time with
  | zero => exact A.controllerInitial_invariant θ σ inv
  | succ time ih =>
    intro w hw
    obtain ⟨prev, hp, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    exact A.controllerNext_invariant θ σ η schedule inv (ih prev hp) w hw

theorem coalitionNext_invariant {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (σ : A.Profile) (η : A.Environment) (attack : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val)
    {I : A.State → Prop} (inv : A.Invariant θ I) {w : A.CoalitionWorld Memory}
    (safe : I (History.current w.1)) :
    ∀ w' ∈ (A.coalitionNext θ σ η attack active idle w).support, I (History.current w'.1) := by
  classical
  intro w' hw
  obtain ⟨e, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨a, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨b, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact inv.preserved _ _ safe ⟨e, _, out.2, ho⟩

theorem coalition_invariant_all_paths {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (σ : A.Profile) (η : A.Environment) (attack : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val)
    {I : A.State → Prop} (inv : A.Invariant θ I)
    {ρ : Trace (A.CoalitionWorld Memory)}
    (run : ρ ∈ A.CoalitionExecutions θ σ η attack active idle) :
    ∀ t, I (History.current (ρ t).1) := by
  change Temporal.Execution (fun w => w ∈ (A.coalitionInitial θ attack).support)
    (fun w w' => w' ∈ (A.coalitionNext θ σ η attack active idle w).support) ρ at run
  apply Temporal.invariant (I := fun w : A.CoalitionWorld Memory => I (History.current w.1)) _ _ run
  · intro w hw
    obtain ⟨s, hs, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨m, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact inv.initial s hs
  · intro w w' hw hw'
    exact A.coalitionNext_invariant θ σ η attack active idle inv hw w' hw'

/-- Finite extensive-form information state: private type, permitted observation,
    and retained private memory. No global state is an input to the player's choice. -/
abbrev Information (i : Fin n) (Memory : Type) := A.PrivateType i × A.View i × Memory

structure Behavior (i : Fin n) (Memory : Type) where
  initial : A.PrivateType i → PMF Memory
  choose : A.Information i Memory → PMF (A.Action i × Memory)

def Behavior.toController {i : Fin n} {Memory : Type} (b : A.Behavior i Memory) : A.Controller i Memory :=
  ⟨b.initial, fun t v m => b.choose (t, v, m)⟩

def behaviorEquiv (i : Fin n) (Memory : Type) : A.Behavior i Memory ≃ A.Controller i Memory where
  toFun := Behavior.toController A
  invFun c := ⟨c.initial, fun information => c.move information.1 information.2.1 information.2.2⟩
  left_inv b := by cases b; rfl
  right_inv c := by cases c; rfl

/-- Realization is defined on all behaviors, including off-equilibrium code. -/
def realize {Memory : Fin n → Type} (b : (i : Fin n) → A.Behavior i (Memory i)) :
    A.ControllerProfile Memory := fun i => A.behaviorEquiv i (Memory i) (b i)

/-- Every permitted controller has a behavior representation, including memory
    initialization. This theorem is uniform in the selected memory types. -/
theorem realize_surjective (Memory : Fin n → Type) : Function.Surjective (A.realize (Memory := Memory)) := by
  intro controllers
  refine ⟨fun i => (A.behaviorEquiv i (Memory i)).symm (controllers i), ?_⟩
  funext i
  exact (A.behaviorEquiv i (Memory i)).apply_symm_apply _

/-- Replacing a player's behavior realizes exactly the corresponding controller
    deviation. Thus honest-run agreement is not being substituted for deviation coverage. -/
theorem realize_update {Memory : Fin n → Type} (b : (i : Fin n) → A.Behavior i (Memory i))
    (i : Fin n) (d : A.Behavior i (Memory i)) :
    A.realize (Function.update b i d) =
      Function.update (A.realize b) i (A.behaviorEquiv i (Memory i) d) := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp [realize]
  · simp [realize, h]

/-- Execution-derived game over the full selected controller space. There is no
    arbitrary externally supplied payoff table and no discarded integrability premise. -/
abbrev controllerGame {Memory : Fin n → Type} (θ : A.Types) (η : A.Environment)
    (schedule : A.Activation) (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i)) :
    StrategicGame (Fin n) where
  Strategy i := A.Controller i (Memory i)
  payoff σ i := Probability.expectation (A.runControllers θ σ η schedule horizon)
    (fun w => utility w.1 i) (integrable σ i)

/-- Pulling back the actual controller game along the information-state bijection. -/
abbrev behaviorGame {Memory : Fin n → Type} (G : StrategicGame (Fin n))
    (types : ∀ i, G.Strategy i = A.Controller i (Memory i)) : StrategicGame (Fin n) where
  Strategy i := A.Behavior i (Memory i)
  payoff b i := G.payoff (fun j => cast (types j).symm (A.realize b j)) i
/-- The pulled-back game's payoff is the controller game's payoff of the realized profile. -/
theorem behaviorGame_controllerGame_payoff {Memory : Fin n → Type} (θ : A.Types)
    (η : A.Environment) (schedule : A.Activation) (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i))
    (b : (i : Fin n) → A.Behavior i (Memory i)) (i : Fin n) :
    (A.behaviorGame (A.controllerGame θ η schedule horizon utility integrable) (fun _ => rfl)).payoff
        b i =
      (A.controllerGame θ η schedule horizon utility integrable).payoff (A.realize b) i := rfl

/-- Equilibria agree under the information-state/controller bijection, since each
    unilateral deviation is represented and payoffs use the same execution law. -/
theorem behavior_nash_iff {Memory : Fin n → Type} (θ : A.Types) (η : A.Environment)
    (schedule : A.Activation) (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i))
    (b : (i : Fin n) → A.Behavior i (Memory i)) :
    (A.behaviorGame (A.controllerGame θ η schedule horizon utility integrable) (fun _ => rfl)).Nash b ↔
    (A.controllerGame θ η schedule horizon utility integrable).Nash (A.realize b) := by
  constructor
  · intro equilibrium i deviation
    have h := equilibrium i ((A.behaviorEquiv i (Memory i)).symm deviation)
    rw [behaviorGame_controllerGame_payoff, behaviorGame_controllerGame_payoff,
      StrategicGame.change_eq_update, A.realize_update, Equiv.apply_symm_apply] at h
    rw [StrategicGame.change_eq_update]
    exact h
  · intro equilibrium i deviation
    rw [behaviorGame_controllerGame_payoff, behaviorGame_controllerGame_payoff,
      StrategicGame.change_eq_update, A.realize_update]
    have h := equilibrium i (A.behaviorEquiv i (Memory i) deviation)
    rw [StrategicGame.change_eq_update] at h
    exact h
end Dovetail.Arena
