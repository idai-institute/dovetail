import Dovetail.Controllers

/-! Operational adaptive corruption and rushing. Requests to corrupt identities
are raw messages: the runtime enforces a cumulative permanent-corruption budget.
Corruption reveals the current declared local contents, so erasure has semantics.
A rushing attacker receives the round's declared signal before choosing actions.
No attacker callback receives the global state or unexposed honest local views. -/
noncomputable section
namespace Dovetail.Protocol.Adaptive

inductive Timing where
  | simultaneous
  | rushing
  deriving DecidableEq, Repr

structure Machine (n : ℕ) where
  Input : Type
  State : Type
  Action : Fin n → Type
  LocalView : Fin n → Type
  Leak : Fin n → Type
  Public : Type
  EnvAction : Type
  EnvView : Type
  RoundSignal : Type
  initial : Input → PMF State
  localView : (i : Fin n) → State → LocalView i
  honest : (i : Fin n) → LocalView i → PMF (Action i)
  publicView : State → Public
  expose : (i : Fin n) → State → Leak i
  envObserve : State → EnvView
  signal : EnvAction → Joint Action → RoundSignal
  step : State → EnvAction → Joint Action → PMF State

namespace Machine
variable {n : ℕ} (M : Machine n)
abbrev Environment := M.EnvView → PMF M.EnvAction
abbrev Observation := M.Public × Finset (Fin n) × ((i : Fin n) → Option (M.Leak i))

def observe (corrupt : Finset (Fin n)) (s : M.State) : M.Observation :=
  (M.publicView s, corrupt, fun i => if i ∈ corrupt then some (M.expose i s) else none)

structure Context where
  initiallyCorrupt : Finset (Fin n)
  budget : ℕ
  initial_budget : initiallyCorrupt.card ≤ budget
  timing : Timing
  active : M.Public → Bool
  idle : (i : Fin n) → M.Action i
  environments : Set M.Environment
  environments_nonempty : environments.Nonempty

structure Policy (Memory : Type) where
  initial : M.Observation → PMF Memory
  corrupt : M.Observation → Memory → PMF (Finset (Fin n) × Memory)
  move : M.Observation → Option M.RoundSignal → Memory → PMF (Joint M.Action × Memory)

structure World (Memory : Type) where
  state : M.State
  corrupted : Finset (Fin n)
  memory : Memory
  transcript : List (M.Observation × Option M.RoundSignal)

def admit (T : M.Context) (old requested : Finset (Fin n)) : Finset (Fin n) :=
  if (old ∪ requested).card ≤ T.budget then old ∪ requested else old

theorem admit_monotone (T : M.Context) (old requested : Finset (Fin n)) :
    old ⊆ M.admit T old requested := by
  unfold admit
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem admit_budget (T : M.Context) (old requested : Finset (Fin n))
    (valid : old.card ≤ T.budget) : (M.admit T old requested).card ≤ T.budget := by
  unfold admit
  split <;> assumption

def roundSignal (timing : Timing) (e : M.EnvAction) (a : Joint M.Action) : Option M.RoundSignal :=
  match timing with
  | .simultaneous => none
  | .rushing => some (M.signal e a)

def startWorld {Memory : Type} (T : M.Context) (attack : M.Policy Memory) (input : M.Input) :
    PMF (M.World Memory) :=
  (M.initial input).bind fun s =>
    (attack.initial (M.observe T.initiallyCorrupt s)).map fun memory =>
      ⟨s, T.initiallyCorrupt, memory, [(M.observe T.initiallyCorrupt s, none)]⟩

def finish {Memory : Type} (w : M.World Memory) (corrupt : Finset (Fin n))
    (memory : Memory) (log : List (M.Observation × Option M.RoundSignal))
    (e : M.EnvAction) (actions : Joint M.Action) : PMF (M.World Memory) :=
  (M.step w.state e actions).map fun s => ⟨s, corrupt, memory, w.transcript ++ log⟩

def next {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (w : M.World Memory) : PMF (M.World Memory) :=
  (environment (M.envObserve w.state)).bind fun e =>
  if T.active (M.publicView w.state) then
    (attack.corrupt (M.observe w.corrupted w.state) w.memory).bind fun request =>
    let corrupted := M.admit T w.corrupted request.1
    (independent (fun i => M.honest i (M.localView i w.state))).bind fun honest =>
    let signal := M.roundSignal T.timing e honest
    (attack.move (M.observe corrupted w.state) signal request.2).bind fun choice =>
    M.finish w corrupted choice.2
      [(M.observe w.corrupted w.state, none), (M.observe corrupted w.state, signal)] e
      (fun i => if i ∈ corrupted then choice.1 i else honest i)
  else
    (independent (fun i => M.honest i (M.localView i w.state))).bind fun honest =>
    M.finish w w.corrupted w.memory [(M.observe w.corrupted w.state, none)] e
      (fun i => if i ∈ w.corrupted then T.idle i else honest i)

def run {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (input : M.Input) : ℕ → PMF (M.World Memory)
  | 0 => M.startWorld T attack input
  | t + 1 => (run T attack environment input t).bind (M.next T attack environment)

/-- Latest exposed contents, all earlier observations/signals, and retained memory.
Erasing local state does not erase secrets already copied by the attacker. -/
def observation {Memory : Type} (w : M.World Memory) :=
  (M.observe w.corrupted w.state, w.transcript, w.memory)

theorem next_corruption {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (w : M.World Memory) (valid : w.corrupted.card ≤ T.budget)
    (w' : M.World Memory) (supported : w' ∈ (M.next T attack environment w).support) :
    w.corrupted ⊆ w'.corrupted ∧ w'.corrupted.card ≤ T.budget := by
  obtain ⟨e, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
  unfold next at supported
  split at hs
  · obtain ⟨request, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨honest, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨choice, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨M.admit_monotone T _ _, M.admit_budget T _ _ valid⟩
  · obtain ⟨honest, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨Finset.Subset.refl _, valid⟩

theorem run_budget {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (input : M.Input) (t : ℕ) :
    ∀ w ∈ (M.run T attack environment input t).support, w.corrupted.card ≤ T.budget := by
  induction t with
  | zero =>
    intro w hw
    obtain ⟨s, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨memory, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact T.initial_budget
  | succ t ih =>
    intro w hw
    obtain ⟨previous, hp, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    exact (M.next_corruption T attack environment previous (ih _ hp) w hw).2

/-- A static policy is embedded by requesting no additional identities. -/
def staticPolicy {Memory : Type} (init : M.Observation → PMF Memory)
    (move : M.Observation → Option M.RoundSignal → Memory → PMF (Joint M.Action × Memory)) :
    M.Policy Memory :=
  ⟨init, fun _ memory => PMF.pure (∅, memory), move⟩

theorem static_next {Memory : Type} (T : M.Context) (init : M.Observation → PMF Memory)
    (move : M.Observation → Option M.RoundSignal → Memory → PMF (Joint M.Action × Memory))
    (environment : M.Environment) (w : M.World Memory) (w' : M.World Memory)
    (hw : w' ∈ (M.next T (M.staticPolicy init move) environment w).support) :
    w'.corrupted = w.corrupted := by
  obtain ⟨e, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  split at hs
  · simp only [staticPolicy, PMF.pure_bind] at hs
    obtain ⟨honest, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨choice, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    simp [admit]
  · obtain ⟨honest, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    rfl
/-- Even a round without an attacker action retains its observation. Otherwise
transient public output could disappear from the purported complete transcript. -/
theorem next_records_observation {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (w w' : M.World Memory)
    (supported : w' ∈ (M.next T attack environment w).support) :
    ∃ tail, w'.transcript = w.transcript ++ (M.observe w.corrupted w.state, none) :: tail := by
  obtain ⟨e, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
  split at hs
  · obtain ⟨request, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨honest, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨choice, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨_, rfl⟩
  · obtain ⟨honest, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨[], rfl⟩

/-- The same fixed input/environment scope is used by every property of an
adaptive experiment. Utilities consume the actual world, not an unrelated game. -/
structure Request extends M.Context where
  inputs : Set M.Input
  inputs_nonempty : inputs.Nonempty
  horizon : ℕ

namespace Request
variable {M} (R : M.Request)

def StateInvariant (invariant : M.State → Prop) : Prop :=
  ∀ input ∈ R.inputs, ∀ environment ∈ R.environments,
    ∀ (Memory : Type) (attack : M.Policy Memory), ∀ time,
      ∀ w ∈ (M.run R.toContext attack environment input time).support, invariant w.state

/-- Complete runtime observations include current corrupt contents, every
recorded exposure/signal, and retained attacker memory. -/
def BoundedConfidentiality (publicEquivalent : ℕ → M.Input → M.Input → Prop) : Prop :=
  ∀ (Memory : Type) (attack : M.Policy Memory), ∀ environment ∈ R.environments,
    ∀ time ≤ R.horizon, ∀ x ∈ R.inputs, ∀ y ∈ R.inputs, publicEquivalent time x y →
      (M.run R.toContext attack environment x time).map M.observation =
        (M.run R.toContext attack environment y time).map M.observation

/-- The benchmark is requester-supplied honest utility. Every adversarial payoff
uses this request's actual adaptive execution and utility on the physical state.
The summability obligation cannot disappear by choosing a divergent utility. -/
def PayoffBound (utility : M.Input → M.State → ℝ)
    (benchmark : M.Input → M.Environment → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ input ∈ R.inputs, ∀ environment ∈ R.environments,
    ∀ (Memory : Type) (attack : M.Policy Memory),
      let law := M.run R.toContext attack environment input R.horizon
      Summable (fun w => (law w).toReal * utility input w.state) ∧
      (∑' w, (law w).toReal * utility input w.state) ≤ benchmark input environment + ε
end Request

theorem observe_uncorrupted (C : Finset (Fin n)) (s : M.State) (i : Fin n) (h : i ∉ C) :
    (M.observe C s).2.2 i = none := by simp [observe, h]

theorem observe_corrupted (C : Finset (Fin n)) (s : M.State) (i : Fin n) (h : i ∈ C) :
    (M.observe C s).2.2 i = some (M.expose i s) := by simp [observe, h]

theorem static_run {Memory : Type} (T : M.Context) (init : M.Observation → PMF Memory)
    (move : M.Observation → Option M.RoundSignal → Memory → PMF (Joint M.Action × Memory))
    (environment : M.Environment) (input : M.Input) (time : ℕ)
    (w : M.World Memory) (hw : w ∈ (M.run T (M.staticPolicy init move) environment input time).support) :
    w.corrupted = T.initiallyCorrupt := by
  induction time generalizing w with
  | zero =>
    obtain ⟨s, _, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨memory, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    rfl
  | succ time ih =>
    obtain ⟨previous, hp, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    exact (M.static_next T init move environment previous w hw).trans (ih previous hp)

/-- Timing comparisons below forget only the extra rushing signals in the audit
log. They preserve physical state, corruption decisions and attacker memory. -/
def withoutTranscript {Memory : Type} (w : M.World Memory) : M.World Memory :=
  {w with transcript := []}

def blindPolicy {Memory : Type} (init : M.Observation → PMF Memory)
    (corrupt : M.Observation → Memory → PMF (Finset (Fin n) × Memory))
    (move : M.Observation → Memory → PMF (Joint M.Action × Memory)) : M.Policy Memory :=
  ⟨init, corrupt, fun observation _ memory => move observation memory⟩

theorem next_withoutTranscript {Memory : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (w : M.World Memory) :
    (M.next T attack environment w).map M.withoutTranscript =
      (M.next T attack environment (M.withoutTranscript w)).map M.withoutTranscript := by
  unfold next
  by_cases enabled : T.active (M.publicView w.state) = true <;>
    simp [enabled, finish, withoutTranscript, PMF.map_bind, PMF.map_comp, Function.comp_def] <;> rfl

theorem blind_next_timing {Memory : Type} (T : M.Context)
    (init : M.Observation → PMF Memory)
    (corrupt : M.Observation → Memory → PMF (Finset (Fin n) × Memory))
    (move : M.Observation → Memory → PMF (Joint M.Action × Memory))
    (environment : M.Environment) (w : M.World Memory) (timing : Timing) :
    (M.next {T with timing := timing} (M.blindPolicy init corrupt move) environment w).map
      M.withoutTranscript =
    (M.next T (M.blindPolicy init corrupt move) environment w).map M.withoutTranscript := by
  unfold next
  by_cases enabled : T.active (M.publicView w.state) = true <;>
    simp [enabled, blindPolicy, finish, withoutTranscript, PMF.map_bind, PMF.map_comp,
      Function.comp_def, admit] <;> rfl

theorem blind_run_timing {Memory : Type} (T : M.Context)
    (init : M.Observation → PMF Memory)
    (corrupt : M.Observation → Memory → PMF (Finset (Fin n) × Memory))
    (move : M.Observation → Memory → PMF (Joint M.Action × Memory))
    (environment : M.Environment) (input : M.Input) (time : ℕ) (timing : Timing) :
    (M.run {T with timing := timing} (M.blindPolicy init corrupt move) environment input time).map
      M.withoutTranscript =
    (M.run T (M.blindPolicy init corrupt move) environment input time).map M.withoutTranscript := by
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [run, PMF.map_bind]
    simp_rw [M.blind_next_timing]
    have commute (law : PMF (M.World Memory)) :
        (law.bind fun w => (M.next T (M.blindPolicy init corrupt move) environment w).map
          M.withoutTranscript) = (law.map M.withoutTranscript).bind
          (fun w => (M.next T (M.blindPolicy init corrupt move) environment w).map
            M.withoutTranscript) := by
      rw [PMF.bind_map]
      congr 1
      funext w
      exact M.next_withoutTranscript _ _ _ _
    conv_lhs => rw [commute, ih]
    rw [← commute]

end Machine
end Dovetail.Protocol.Adaptive
