import Dovetail.Properties.Protocol
import Dovetail.InfiniteBridge

noncomputable section
namespace Dovetail.Arena
variable {n : ℕ} (A : Arena n)

/-- Private memory belongs to the controller; it need not follow honest code. -/
structure Controller (i : Fin n) (Memory : Type) where
  initial : A.PrivateType i → PMF Memory
  move : A.PrivateType i → A.View i → Memory → PMF (A.Action i × Memory)

/-- Activation is a physical local opportunity, not every hidden global step.
    Inactive controllers retain memory and submit the declared no-effect action.
    The substrate must implement the corresponding activation/idle semantics. -/
structure Activation where
  active : A.Hist → Fin n → Bool
  idle : (i : Fin n) → A.Action i

abbrev ControllerProfile (Memory : Fin n → Type) := (i : Fin n) → A.Controller i (Memory i)
abbrev ControllerWorld (Memory : Fin n → Type) := A.Hist × ((i : Fin n) → Memory i)

def controllerInitial {Memory : Fin n → Type} (θ : A.Types) (σ : A.ControllerProfile Memory) :
    PMF (A.ControllerWorld Memory) :=
  (A.initial θ).bind fun s =>
    (independent (fun i => (σ i).initial (θ i))).map fun m => (History.start s, m)

def controllerNext {Memory : Fin n → Type} (θ : A.Types) (σ : A.ControllerProfile Memory)
    (η : A.Environment) (schedule : A.Activation) (w : A.ControllerWorld Memory) :
    PMF (A.ControllerWorld Memory) :=
  (η (A.envObserve w.1)).bind fun e =>
    (independent (fun i => if schedule.active w.1 i then
      (σ i).move (θ i) (A.observe i w.1) (w.2 i)
      else PMF.pure (schedule.idle i, w.2 i))).bind fun choices =>
        (A.step (History.current w.1) e (fun i => (choices i).1)).map fun out =>
          (History.advance w.1 e (fun i => (choices i).1) out, fun i => (choices i).2)

def runControllers {Memory : Fin n → Type} (θ : A.Types) (σ : A.ControllerProfile Memory)
    (η : A.Environment) (schedule : A.Activation) : ℕ → PMF (A.ControllerWorld Memory)
  | 0 => A.controllerInitial θ σ
  | t + 1 => (runControllers θ σ η schedule t).bind (A.controllerNext θ σ η schedule)

/-- Pooling types/views and arbitrary private memory explicitly strengthens the
    coalition. `active` must represent actual coalition interaction opportunities. -/
structure CoalitionPolicy (C : Set (Fin n)) (Memory : Type) where
  initial : ((i : C) → A.PrivateType i.val) → PMF Memory
  move : ((i : C) → A.PrivateType i.val) → ((i : C) → A.View i.val) → Memory →
    PMF (((i : C) → A.Action i.val) × Memory)

abbrev CoalitionWorld (Memory : Type) := A.Hist × Memory

def coalitionInitial {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (τ : A.CoalitionPolicy C Memory) : PMF (A.CoalitionWorld Memory) :=
  (A.initial θ).bind fun s => (τ.initial (fun i => θ i.val)).map fun m => (History.start s, m)

def coalitionNext {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (τ : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val)
    (w : A.CoalitionWorld Memory) : PMF (A.CoalitionWorld Memory) := by
  classical
  exact (η (A.envObserve w.1)).bind fun e =>
    (independent (fun i => honest i (θ i) (A.observe i w.1))).bind fun a =>
    (if active w.1 then τ.move (fun i => θ i.val) (fun i => A.observe i.val w.1) w.2
      else PMF.pure (idle, w.2)).bind fun b =>
    let joint := fun i => if hi : i ∈ C then b.1 ⟨i, hi⟩ else a i
    (A.step (History.current w.1) e joint).map fun out => (History.advance w.1 e joint out, b.2)

def runCoalition {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (τ : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) :
    ℕ → PMF (A.CoalitionWorld Memory)
  | 0 => A.coalitionInitial θ τ
  | t + 1 => (runCoalition θ honest η τ active idle t).bind
      (A.coalitionNext θ honest η τ active idle)

/-- The observer receives its declared coalition views, own inputs and all retained
    controller memory. History-valued views can include the entire permitted transcript. -/
def coalitionView {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (w : A.CoalitionWorld Memory) :=
  ((fun i : C => θ i.val), (fun i : C => A.observe i.val w.1), w.2)

/-- Active-attacker privacy compares the same code, initialization and environment.
    Own inputs are fixed; admissibility is nonempty. Arbitrary memory types are allowed.
    The view is the current one; memory changes only on `active` rounds, so with
    inactive rounds correlations between views at different times are not compared.
    `ThreatContext.BoundedConfidentiality` compares the complete transcript. -/
def ActiveConfidentiality (honest : A.Profile) (environments : Set A.Environment)
    (C : Set (Fin n)) (samePublic : A.Types → A.Types → Prop)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) : Prop :=
  environments.Nonempty ∧ ∀ (Memory : Type) (τ : A.CoalitionPolicy C Memory),
    ∀ η ∈ environments, ∀ t θ θ', samePublic θ θ' →
    (∀ i : C, θ i.val = θ' i.val) →
    (A.runCoalition θ honest η τ active idle t).map (A.coalitionView (C := C) θ) =
    (A.runCoalition θ' honest η τ active idle t).map (A.coalitionView (C := C) θ')

/-- Support-compatible infinite executions include the adversary's private memory.
    As with `Arena.Executions`, this is universal-path semantics, not almost-sure semantics. -/
def CoalitionExecutions {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (τ : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) :
    Set (Trace (A.CoalitionWorld Memory)) :=
  {ρ | ρ 0 ∈ (A.coalitionInitial θ τ).support ∧
    ∀ t, ρ (t + 1) ∈ (A.coalitionNext θ honest η τ active idle (ρ t)).support}

/-- Byzantine correctness against pooled, randomized, arbitrary-memory fault code.
    The honest profile and the physical activation/idle interface are fixed. -/
def StatefulByzantineCorrect (honest : A.Profile) (environments : Set A.Environment)
    (k : ℕ) (active : A.Hist → Bool) (idle : (i : Fin n) → A.Action i)
    (correct : Finset (Fin n) → Trace A.Hist → Prop) : Prop :=
  environments.Nonempty ∧ ∀ θ η, η ∈ environments →
    ∀ C : Finset (Fin n), C.card ≤ k → ∀ (Memory : Type)
      (τ : A.CoalitionPolicy (↑C : Set (Fin n)) Memory),
      ∀ ρ ∈ A.CoalitionExecutions θ honest η τ active (fun i => idle i.val),
        correct C (fun t => (ρ t).1)

/-- Payoffs for joint attacks are expectations of their execution law. -/
def coalitionPayoff {C : Set (Fin n)} {Memory : Type} (θ : A.Types)
    (honest : A.Profile) (η : A.Environment) (τ : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val) (t : ℕ)
    (utility : A.Hist → ℝ)
    (integrable : Summable (fun w => (A.runCoalition θ honest η τ active idle t w).toReal * utility w.1)) : ℝ :=
  Probability.expectation (A.runCoalition θ honest η τ active idle t) (fun w => utility w.1) integrable
end Dovetail.Arena
