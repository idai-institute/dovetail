import Dovetail.Finite

namespace Dovetail

/-- Explicit transitions over a possibly infinite state type. A finite certificate
    is checked against this transition function, not against a precomputed safety flag. -/
structure ExplicitMachine (S : Type) where
  initial : S
  successors : S → List S

namespace ExplicitMachine
variable {S : Type} [DecidableEq S] (M : ExplicitMachine S)

def Step (s t : S) : Prop := s = t ∨ t ∈ M.successors s
instance (s t : S) : Decidable (M.Step s t) := inferInstanceAs
  (Decidable (s = t ∨ t ∈ M.successors s))

def check (states : List S) (safe : S → Bool) : Bool :=
  states.contains M.initial &&
  states.all (fun s => (M.successors s).all states.contains) && states.all safe

theorem check_spec {states : List S} {safe : S → Bool} (h : M.check states safe = true) :
    M.initial ∈ states ∧
    (∀ s ∈ states, ∀ t ∈ M.successors s, t ∈ states) ∧
    ∀ s ∈ states, safe s = true := by
  simpa only [check, Bool.and_eq_true, List.contains_iff, List.all_eq_true, and_assoc] using h

theorem safety_of_check {states : List S} {safe : S → Bool} (h : M.check states safe = true)
    {ρ : Trace S} (hρ : Temporal.Execution (· = M.initial) M.Step ρ) :
    Temporal.Always (fun s => safe s = true) ρ := by
  obtain ⟨hi, hc, hs⟩ := M.check_spec h
  have inv : Temporal.Always (· ∈ states) ρ := Temporal.invariant
    (fun s h => h ▸ hi) (fun s t hst hstep => by
      rcases hstep with rfl | he
      · exact hst
      · exact hc s hst t he) hρ
  exact fun t => hs _ (inv t)

def choose (s target : S) : S := if target ∈ M.successors s then target else s

noncomputable abbrev arena : Arena 0 where
  State := S
  Event := Unit
  Action := fun _ => Unit
  EnvAction := S
  PrivateType := fun _ => Unit
  View := fun _ => Unit
  EnvView := S
  initial := fun _ => PMF.pure M.initial
  step := fun s target _ => PMF.pure (M.choose s target, [])
  observe := fun _ _ => ()
  envObserve := History.current

theorem arena_safe {states : List S} {safe : S → Bool} (h : M.check states safe = true)
    (θ : M.arena.Types) (σ : M.arena.Profile) (η : M.arena.Environment) (time : ℕ) :
    ∀ history ∈ (M.arena.run θ σ η time).support, safe (History.current history) = true := by
  obtain ⟨hi, hc, hs⟩ := M.check_spec h
  have inv : M.arena.Invariant θ (· ∈ states) := by
    constructor
    · intro s hh
      have he : s = M.initial := by simpa [arena] using hh
      simpa [he] using hi
    · intro s t hmem hstep
      obtain ⟨target, actions, events, he⟩ := hstep
      have hp : (t, events) = (M.choose s target, ([] : List Unit)) := by simpa [arena] using he
      have ht : t = M.choose s target := congrArg Prod.fst hp
      rw [ht]
      unfold choose
      split
      · exact hc s hmem target ‹_›
      · exact hmem
  exact fun history hh => hs _ (M.arena.run_invariant inv σ η time history hh)

def BadPrefix (safe : S → Bool) (path : List S) : Prop :=
  path.head? = some M.initial ∧ path.IsChain M.Step ∧ ∃ s ∈ path, safe s = false

instance (safe : S → Bool) (path : List S) : Decidable (M.BadPrefix safe path) :=
  inferInstanceAs (Decidable
    (path.head? = some M.initial ∧ path.IsChain M.Step ∧ ∃ s ∈ path, safe s = false))

end ExplicitMachine
end Dovetail
