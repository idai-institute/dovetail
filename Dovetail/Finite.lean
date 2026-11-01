import Dovetail.Core
import Dovetail.Temporal
import Mathlib.Data.List.Chain

namespace Dovetail

/-- A finite protocol IR. The scheduler selects an edge target; inadmissible
    targets stutter. States include all participant and channel memory. -/
structure FiniteMachine where
  size : ℕ
  initial : Fin size
  successors : Fin size → List (Fin size)

namespace FiniteMachine
variable (M : FiniteMachine)
abbrev State := Fin M.size

def Step (s t : M.State) : Prop := s = t ∨ t ∈ M.successors s
instance (s t : M.State) : Decidable (M.Step s t) := inferInstanceAs
  (Decidable (s = t ∨ t ∈ M.successors s))

def choose (s target : M.State) : M.State :=
  if target ∈ M.successors s then target else s

theorem choose_step (s target : M.State) : M.Step s (M.choose s target) := by
  unfold choose Step
  split
  · exact Or.inr ‹_›
  · exact Or.inl rfl

/-- The executable IR is embedded into the existing stochastic arena. All
    nondeterminism is assigned to an observing scheduler; this embedding is
    for universal trace properties, not an assertion about strategic utilities. -/
noncomputable abbrev arena : Arena 0 where
  State := M.State
  Event := Unit
  Action := fun _ => Unit
  EnvAction := M.State
  PrivateType := fun _ => Unit
  View := fun _ => Unit
  EnvView := M.State
  initial := fun _ => PMF.pure M.initial
  step := fun s target _ => PMF.pure (M.choose s target, [])
  observe := fun _ _ => ()
  envObserve := History.current

def Certificate (safe : M.State → Prop) (states : Finset M.State) : Prop :=
  M.initial ∈ states ∧
  (∀ s ∈ states, ∀ t ∈ M.successors s, t ∈ states) ∧
  ∀ s ∈ states, safe s

instance (safe : M.State → Prop) [DecidablePred safe] (states : Finset M.State) :
    Decidable (M.Certificate safe states) := inferInstanceAs
      (Decidable (M.initial ∈ states ∧
        (∀ s ∈ states, ∀ t ∈ M.successors s, t ∈ states) ∧ ∀ s ∈ states, safe s))

theorem certificate_invariant {safe : M.State → Prop} {states : Finset M.State}
    (cert : M.Certificate safe states) {s t : M.State}
    (hs : s ∈ states) (hst : M.Step s t) : t ∈ states := by
  rcases hst with h | h
  · simpa [← h] using hs
  · exact cert.2.1 s hs t h

theorem certificate_sound {safe : M.State → Prop} {states : Finset M.State}
    (cert : M.Certificate safe states) {ρ : Trace M.State}
    (hρ : Temporal.Execution (· = M.initial) M.Step ρ) : Temporal.Always safe ρ := by
  have hi : Temporal.Always (· ∈ states) ρ := Temporal.invariant
    (fun s hs => hs ▸ cert.1)
    (fun _ _ hs ht => M.certificate_invariant cert hs ht) hρ
  exact fun t => cert.2.2 _ (hi t)

theorem certificate_arena_invariant {safe : M.State → Prop} {states : Finset M.State}
    (cert : M.Certificate safe states) (θ : M.arena.Types) :
    M.arena.Invariant θ (· ∈ states) := by
  constructor
  · intro s hs
    have : s = M.initial := (PMF.mem_support_pure_iff _ _).mp hs
    subst this
    exact cert.1
  · intro s t hs ht
    obtain ⟨target, actions, events, he⟩ := ht
    have hp : (t, events) = (M.choose s target, ([] : List Unit)) :=
      (PMF.mem_support_pure_iff _ _).mp he
    have hstate : t = M.choose s target := congrArg Prod.fst hp
    rw [hstate]
    exact M.certificate_invariant cert hs (M.choose_step s target)

theorem certificate_run {safe : M.State → Prop} {states : Finset M.State}
    (cert : M.Certificate safe states) (θ : M.arena.Types)
    (σ : M.arena.Profile) (η : M.arena.Environment) (time : ℕ) :
    ∀ h ∈ (M.arena.run θ σ η time).support, safe (History.current h) := by
  intro h hh
  exact cert.2.2 _ (M.arena.run_invariant (M.certificate_arena_invariant cert θ) σ η time h hh)

/-- A finite bad prefix is a counterexample even when the protocol subsequently
    recovers. Reflexive closure supplies an infinite continuation. -/
def BadPrefix (safe : M.State → Prop) (path : List M.State) : Prop :=
  path.head? = some M.initial ∧ List.IsChain M.Step path ∧
  ∃ s ∈ path, ¬ safe s

end FiniteMachine
end Dovetail
