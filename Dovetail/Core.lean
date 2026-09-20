import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Dovetail.Prelude

/-! Protocols are observation-based controllers for a probabilistic arena.
    Histories retain the initial state and rounds in reverse chronological order.
    PMF normalization is supplied by the type, not an additional axiom. -/
noncomputable section
namespace Dovetail

abbrev Joint {n : ℕ} (Action : Fin n → Type) := (i : Fin n) → Action i

/-- Independent, simultaneous sampling of a dependent finite action profile. -/
def independent : {n : ℕ} → {A : Fin n → Type} →
    ((i : Fin n) → PMF (A i)) → PMF (Joint A)
  | 0, _, _ => PMF.pure (fun i => Fin.elim0 i)
  | _ + 1, _, p => (p 0).bind fun a =>
      (independent (fun i => p i.succ)).map (Fin.cons a)

theorem independent_pure {n : ℕ} {A : Fin n → Type} (a : Joint A) :
    independent (fun i => PMF.pure (a i)) = PMF.pure a := by
  induction n with
  | zero =>
      have h : ((fun i => Fin.elim0 i) : Joint A) = a := by funext i; exact Fin.elim0 i
      simp only [independent, h]
  | succ n ih =>
      simp only [independent, PMF.pure_bind]
      rw [ih, PMF.pure_map]
      exact congrArg PMF.pure (Fin.cons_self_tail a)

abbrev Round (S EA JA E : Type) := EA × JA × List E × S
abbrev History (S EA JA E : Type) := S × List (Round S EA JA E)

namespace History
variable {S EA JA E : Type}
def start (s : S) : History S EA JA E := (s, [])
def current (h : History S EA JA E) : S :=
  match h.2 with
  | [] => h.1
  | r :: _ => r.2.2.2
def advance (h : History S EA JA E) (e : EA) (a : JA) (out : S × List E) :
    History S EA JA E := (h.1, (e, a, out.2, out.1) :: h.2)
def events (h : History S EA JA E) : List E :=
  h.2.reverse.flatMap (fun r => r.2.2.1)
@[simp] theorem current_start (s : S) : current (start (EA := EA) (JA := JA) (E := E) s) = s := rfl
@[simp] theorem current_advance (h : History S EA JA E) (e : EA) (a : JA)
    (out : S × List E) : current (advance h e a out) = out.1 := rfl
end History

/-- The transition law describes physically permitted actions, including deviations.
    Invalid messages must be rejected by `step`; honest behavior is specified separately. -/
structure Arena (n : ℕ) where
  State : Type
  Event : Type
  Action : Fin n → Type
  EnvAction : Type
  PrivateType : Fin n → Type
  View : Fin n → Type
  EnvView : Type
  initial : ((i : Fin n) → PrivateType i) → PMF State
  step : State → EnvAction → Joint Action → PMF (State × List Event)
  observe : (i : Fin n) → History State EnvAction (Joint Action) Event → View i
  envObserve : History State EnvAction (Joint Action) Event → EnvView

namespace Arena
variable {n : ℕ} (A : Arena n)
abbrev Types := (i : Fin n) → A.PrivateType i
abbrev Hist := History A.State A.EnvAction (Joint A.Action) A.Event
abbrev Strategy (i : Fin n) := A.PrivateType i → A.View i → PMF (A.Action i)
abbrev Profile := (i : Fin n) → A.Strategy i
abbrev Environment := A.EnvView → PMF A.EnvAction

/-- One round: the environment and players sample independently given their views.
    Correlation requires a signal in the state/views, or an explicit coalition kernel. -/
def next (θ : A.Types) (σ : A.Profile) (η : A.Environment) (h : A.Hist) : PMF A.Hist :=
  (η (A.envObserve h)).bind fun e =>
  (independent (fun i => σ i (θ i) (A.observe i h))).bind fun a =>
  (A.step (History.current h) e a).map (History.advance h e a)

/-- A pooled-information coalition controller. It sees exactly the coalition's
    private types and views and can sample a correlated tuple of member actions. -/
abbrev CoalitionController (C : Set (Fin n)) :=
  ((i : C) → A.PrivateType i.val) → ((i : C) → A.View i.val) →
    PMF ((i : C) → A.Action i.val)

def nextCoalition (θ : A.Types) (σ : A.Profile) (η : A.Environment)
    (C : Set (Fin n)) (τ : A.CoalitionController C) (h : A.Hist) : PMF A.Hist := by
  classical
  exact (η (A.envObserve h)).bind fun e =>
    (independent (fun i => σ i (θ i) (A.observe i h))).bind fun a =>
    (τ (fun i => θ i.val) (fun i => A.observe i.val h)).bind fun b =>
    let joint : Joint A.Action := fun i => if hi : i ∈ C then b ⟨i, hi⟩ else a i
    (A.step (History.current h) e joint).map (History.advance h e joint)

/-- Canonical finite execution law, including all actions and emitted events. -/
def run (θ : A.Types) (σ : A.Profile) (η : A.Environment) : ℕ → PMF A.Hist
  | 0 => (A.initial θ).map History.start
  | t + 1 => (run θ σ η t).bind (A.next θ σ η)

theorem strategy_uniform {i : Fin n} (σ : A.Strategy i) {θ θ' : A.PrivateType i}
    {h h' : A.Hist} (ht : θ = θ') (hv : A.observe i h = A.observe i h') :
    σ θ (A.observe i h) = σ θ' (A.observe i h') := by rw [ht, hv]

/-- Demonic transition relation: every outcome with nonzero probability is possible. -/
def PossibleStep (s s' : A.State) : Prop :=
  ∃ e a events, (s', events) ∈ (A.step s e a).support

structure Invariant (θ : A.Types) (I : A.State → Prop) : Prop where
  initial : ∀ s ∈ (A.initial θ).support, I s
  preserved : ∀ s s', I s → A.PossibleStep s s' → I s'

theorem next_preserves {θ : A.Types} {I : A.State → Prop}
    (inv : A.Invariant θ I) (σ : A.Profile) (η : A.Environment)
    {h h' : A.Hist} (hi : I (History.current h))
    (hh' : h' ∈ (A.next θ σ η h).support) : I (History.current h') := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh'
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact inv.preserved _ _ hi ⟨e, a, out.2, ho⟩

/-- An inductive invariant covers every finite run, for arbitrary player and scheduler strategies. -/
theorem run_invariant {θ : A.Types} {I : A.State → Prop} (inv : A.Invariant θ I)
    (σ : A.Profile) (η : A.Environment) (t : ℕ) :
    ∀ h ∈ (A.run θ σ η t).support, I (History.current h) := by
  induction t with
  | zero =>
      intro h hh
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
      exact inv.initial s hs
  | succ t ih =>
      intro h hh
      obtain ⟨h₀, h₀mem, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
      exact A.next_preserves inv σ η (ih h₀ h₀mem) hstep

/-- A recommended profile, separate from the substrate's permissions. -/
structure Protocol where
  honest : A.Profile

end Arena
end Dovetail
