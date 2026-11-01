import Dovetail.Protocol.Async.Execution
import Dovetail.Properties.Protocol

/-! An asynchronous transition machine embedded in Dovetail's probabilistic
arena semantics. All commands are chosen by one maximally informed scheduler;
its observation is the entire execution history, not Unit. Participant behavior
is already specified by the transition machine's guarded local actions.
This adapter makes no claim of strategic incentives or restricted adversary views. -/
noncomputable section
namespace Dovetail.Protocol.Async
variable {State Action : Type}

abbrev arena (n : ℕ) (initial : State) (step : State → Action → State) : Arena n where
  State := State
  Event := Unit
  Action _ := Unit
  EnvAction := Action
  PrivateType _ := Unit
  View _ := Unit
  EnvView := History State Action (Fin n → Unit) Unit
  initial _ := PMF.pure initial
  step s a _ := PMF.pure (step s a, [])
  observe _ _ := ()
  envObserve h := h

def profile (n : ℕ) (initial : State) (step : State → Action → State) : (arena n initial step).Profile :=
  fun _ _ _ => PMF.pure ()

def scheduleEnvironment (n : ℕ) (initial : State) (step : State → Action → State)
    (schedule : ℕ → Action) : (arena n initial step).Environment := fun h => PMF.pure (schedule h.2.length)

def history (n : ℕ) (initial : State) (step : State → Action → State) (schedule : ℕ → Action) :
    ℕ → (arena n initial step).Hist
  | 0 => History.start initial
  | t + 1 => History.advance (history n initial step schedule t) (schedule t) (fun _ => ())
      (step (History.current (history n initial step schedule t)) (schedule t), [])

theorem history_length (n : ℕ) (initial : State) (step : State → Action → State)
    (schedule : ℕ → Action) (t : ℕ) : (history n initial step schedule t).2.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [history, History.advance, List.length_cons, ih]

theorem history_state (n : ℕ) (initial : State) (step : State → Action → State)
    (schedule : ℕ → Action) (t : ℕ) :
    History.current (history n initial step schedule t) = (Execution.ofSchedule initial step schedule).state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step (History.current (history n initial step schedule t)) (schedule t) = _
    rw [ih]
    rfl

/-- Every command schedule has exactly its expected probability-one arena run.
In particular a deterministic round-robin schedule is representable. -/
theorem run_schedule (n : ℕ) (initial : State) (step : State → Action → State)
    (schedule : ℕ → Action) (t : ℕ) :
    (arena n initial step).run (fun _ => ()) (profile n initial step)
      (scheduleEnvironment n initial step schedule) t = PMF.pure (history n initial step schedule t) := by
  induction t with
  | zero => simp [Arena.run, arena, history, PMF.pure_map]
  | succ t ih =>
    rw [Arena.run.eq_2, ih, PMF.pure_bind]
    simp only [Arena.next, arena, scheduleEnvironment, profile, history_length, PMF.pure_bind,
      independent_pure, PMF.pure_map]
    rw [history_length]
    rfl

theorem arena_invariant (n : ℕ) (initial : State) (step : State → Action → State)
    (I : State → Prop) (start : I initial) (preserved : ∀ s a, I s → I (step s a))
    (types : (arena n initial step).Types) : (arena n initial step).Invariant types I := by
  constructor
  · intro s hs
    have eq : s = initial := (PMF.mem_support_pure_iff _ _).mp hs
    subst s
    exact start
  · intro s t safe possible
    obtain ⟨a, _, events, witness⟩ := possible
    have eq : (t, events) = (step s a, []) := (PMF.mem_support_pure_iff _ _).mp witness
    have state : t = step s a := congrArg Prod.fst eq
    rw [state]
    exact preserved s a safe

/-- Read the actual command from the latest history entry. -/
def command {n : ℕ} (fallback : Action) (h : History State Action (Fin n → Unit) Unit) : Action :=
  match h.2 with
  | [] => fallback
  | r :: _ => r.1

theorem next_step (n : ℕ) (initial : State) (step : State → Action → State) (fallback : Action)
    (types : (arena n initial step).Types) (players : (arena n initial step).Profile)
    (environment : (arena n initial step).Environment)
    {h h' : (arena n initial step).Hist} (possible : h' ∈ ((arena n initial step).next types players environment h).support) :
    History.current h' = step (History.current h) (command fallback h') := by
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨joint, _, hj⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hj
  have eq : out = (step (History.current h) a, []) := (PMF.mem_support_pure_iff _ _).mp ho
  subst out
  rfl

/-- Every supported arena execution projects to an asynchronous execution using
its actual recorded commands; fairness can consequently be stated on that run. -/
def ofArenaPath (n : ℕ) (initial : State) (step : State → Action → State) (fallback : Action)
    (types : (arena n initial step).Types) (players : (arena n initial step).Profile)
    (environment : (arena n initial step).Environment) (path : ℕ → (arena n initial step).Hist)
    (valid : path ∈ (arena n initial step).Executions types players environment) : Execution initial step where
  state t := History.current (path t)
  action t := command fallback (path (t + 1))
  initial_eq := by
    have eq : path 0 = History.start initial := by simpa [Arena.run, arena] using valid.1
    rw [eq]
    rfl
  step_eq t := next_step n initial step fallback types players environment (valid.2 t)
end Dovetail.Protocol.Async
