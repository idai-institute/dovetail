import Dovetail.Examples.AuctionServer
import Dovetail.Examples.AuctionIncentives
import Dovetail.Properties.Trace

/-! A timed crash/recovery execution layer. Each command consumes one slot. A
bounded service window may contain arbitrary aborted prepares, crashes and recovery,
then a successful recover/prepare/commit sequence. The deadline is conditional on
this explicit delivery/availability contract, not inferred from bidder cooperation.
Fees and capital-lock costs are evaluated on the actual command trace. -/
namespace Dovetail.Examples.Auction.Server
open scoped BigOperators

inductive Command where
  | prepare (request : Request)
  | commit
  | crash
  | recover
  | idle

def step (s : State) : Command → State
  | .prepare request => prepare s request
  | .commit => commit s
  | .crash => crash s
  | .recover => recover s
  | .idle => s

def run (s : State) (commands : List Command) : State := commands.foldl step s

theorem run_append (s : State) (left right : List Command) :
    run s (left ++ right) = run (run s left) right := List.foldl_append

/-- Faults and incomplete preparations have no committed economic effect. -/
inductive Interruption where
  | prepare (request : Request)
  | crash
  | recover
  | delay

def Interruption.command : Interruption → Command
  | .prepare request => .prepare request
  | .crash => .crash
  | .recover => .recover
  | .delay => .idle

theorem interruption_preserves (s : State) (fault : Interruption) :
    project (step s fault.command) = project s := by
  cases fault with
  | prepare request => exact prepare_preserves s request
  | crash => rfl
  | recover => rfl
  | delay => rfl

/-- Running any list of interruptions (crashes, aborted preparations, delays) leaves the projected
auction state unchanged. -/
theorem interruptions_preserve (s : State) (faults : List Interruption) :
    project (run s (faults.map Interruption.command)) = project s := by
  induction faults generalizing s with
  | nil => rfl
  | cons fault tail ih =>
    change project (run (step s fault.command) (tail.map Interruption.command)) = _
    rw [ih, interruption_preserves]

/-- Authentication and bounded delivery provide this batch of participant actions.
The faults model delays and failed attempts before its successful commit. -/
def window (faults : List Interruption) (actions : Player → Action) : List Command :=
  faults.map Interruption.command ++ [.recover, .prepare (true, actions), .commit]

theorem window_projects (s : State) (faults : List Interruption) (actions : Player → Action) :
    project (run s (window faults actions)) = transition (project s) true actions := by
  rw [window, run_append]
  change project (execute (run s (faults.map Interruption.command)) (true, actions)) = _
  rw [execute_projects, interruptions_preserve]

theorem window_length (faults : List Interruption) (actions : Player → Action) :
    (window faults actions).length = faults.length + 3 := by simp [window]

def session (faults : Fin 3 → List Interruption) (actions : Fin 3 → Player → Action) : List Command :=
  window (faults 0) (actions 0) ++ window (faults 1) (actions 1) ++ window (faults 2) (actions 2)

/-- Whatever interruptions occur, the server state after a full session projects to three
fault-free auction rounds over the same actions. -/
theorem session_projects (faults : Fin 3 → List Interruption) (actions : Fin 3 → Player → Action) :
    project (run initial (session faults actions)) =
      transition (transition (transition Auction.initial true (actions 0)) true (actions 1)) true (actions 2) := by
  simp only [session, run_append, window_projects]
  rfl

/-- No bidder cooperation is needed once the service-window contract holds.
The schedule here is the fixed shape `session`: three windows, each preceded only
by interruptions that never commit. `serves_settles` and `fair_availability`
below state settlement for every schedule that contains service windows. -/
theorem deadline (faults : Fin 3 → List Interruption) (actions : Fin 3 → Player → Action)
    (delayBound : ℕ) (bounded : ∀ k, (faults k).length ≤ delayBound) :
    (project (run initial (session faults actions))).clock = 3 ∧
      (session faults actions).length ≤ 3 * (delayBound + 3) := by
  constructor
  · rw [session_projects]
    simp [transition, Auction.initial]
  · have h0 := bounded 0
    have h1 := bounded 1
    have h2 := bounded 2
    simp only [session, List.length_append, window_length]
    omega

/-- Conversion from bounded command slots to a physical-time budget is explicit. -/
theorem physical_deadline (faults : Fin 3 → List Interruption) (actions : Fin 3 → Player → Action)
    (delayBound slotDuration : ℕ) (bounded : ∀ k, (faults k).length ≤ delayBound) :
    (session faults actions).length * slotDuration ≤ 3 * (delayBound + 3) * slotDuration :=
  Nat.mul_le_mul_right slotDuration (deadline faults actions delayBound bounded).2

def submitted (request : Request) (i : Player) : ℕ :=
  match request.2 i with | .submit _ _ => 1 | _ => 0

def submissions (commands : List Command) (i : Player) : ℕ :=
  (commands.map (fun command => match command with | .prepare request => submitted request i | _ => 0)).sum

theorem submissions_le_length (commands : List Command) (i : Player) : submissions commands i ≤ commands.length := by
  induction commands with
  | nil => simp [submissions]
  | cons command tail ih =>
    cases command <;> simp only [submissions, List.map_cons, List.sum_cons, List.length_cons] at *
    case prepare request =>
      have bound : submitted request i ≤ 1 := by
        cases h : request.2 i <;> simp [submitted, h]
      omega
    all_goals omega

/-- A submit attempt incurs a fee, including an aborted prepare. All three units
are reserved for the duration of this session; holding cost is charged per unit/slot.
These costs are external utility costs, not debits silently taken from auction escrow. -/
def cost (fee holdingRate : ℝ) (commands : List Command) (i : Player) : ℝ :=
  fee * submissions commands i + holdingRate * 3 * commands.length

theorem cost_nonnegative (fee holdingRate : ℝ) (commands : List Command) (i : Player)
    (hf : 0 ≤ fee) (hr : 0 ≤ holdingRate) : 0 ≤ cost fee holdingRate commands i := by
  unfold cost
  positivity

theorem cost_bound (fee holdingRate : ℝ) (commands : List Command) (i : Player)
    (hf : 0 ≤ fee) (hr : 0 ≤ holdingRate) (slots : ℕ) (bound : commands.length ≤ slots) :
    cost fee holdingRate commands i ≤ (fee + 3 * holdingRate) * slots := by
  have hs : (submissions commands i : ℝ) ≤ slots := by
    exact_mod_cast (submissions_le_length commands i).trans bound
  have hl : (commands.length : ℝ) ≤ slots := by exact_mod_cast bound
  unfold cost
  nlinarith

noncomputable def netUtility (values : arena.Types) (i : Player) (fee holdingRate : ℝ)
    (commands : List Command) : ℝ :=
  terminalUtility (values i) (project (run initial commands)) i - cost fee holdingRate commands i

/-- Operational gross incentive bound plus nonnegative deviation costs yields an
approximate net bound. Honest costs are explicit; exact zero-cost IC is not claimed
for a positive-fee implementation. Other bidders' binding truthful reports remain
an explicit premise, and the theorem applies to the actual server trace. -/
theorem costed_deviation_bound (values : arena.Types) (i : Player) (fee holdingRate : ℝ)
    (attackTrace honestTrace : List Command) (hf : 0 ≤ fee) (hr : 0 ≤ holdingRate)
    (admitted : Admitted values {i} 3 (project (run initial attackTrace))) :
    netUtility values i fee holdingRate attackTrace ≤
      (truthfulUtility values i - cost fee holdingRate honestTrace i) + cost fee holdingRate honestTrace i := by
  have gross := settled_utility_upper values i _ admitted
  have nonnegative := cost_nonnegative fee holdingRate attackTrace i hf hr
  unfold netUtility
  linarith

/-- Availability cannot be obtained from the storage safety proof. -/
theorem permanent_outage : ∀ slots,
    (project (run (crash initial) (List.replicate slots Command.idle))).clock = 0 := by
  intro slots
  induction slots with
  | zero => rfl
  | succ slots ih => simpa [run, List.replicate_succ, step] using ih

/-! ### Availability over a family of schedules

`deadline` holds on `session`, a schedule built by the theorem. The results below
quantify over schedules instead. The scheduler may issue any command at any slot,
including crashes, aborted prepares and commits of requests that perform no
service. The only assumption is that uninterrupted service windows occur:
`Serves k` for finite schedules, `RecurringService` for infinite ones. -/

theorem clock_le_transition (s : Auction.State) (service : Bool) (actions : Player → Action) :
    s.clock ≤ (transition s service actions).clock := by
  by_cases closed : 3 ≤ s.clock
  · have same : (transition s service actions).clock = s.clock := by
      rw [settlement_final s closed service actions]
    omega
  · cases service with
    | false =>
        have same : (transition s false actions).clock = s.clock := by simp [transition]
        omega
    | true =>
        have next := clock_service s actions (by omega)
        omega

/-- A commit either leaves the committed auction state unchanged or applies one
auction transition to it. -/
theorem commit_projects (s : State) :
    project (commit s) = project s ∨
      ∃ request : Request, project (commit s) = transition (project s) request.1 request.2 := by
  obtain ⟨durable, pending, cache, online⟩ := s
  cases online with
  | false => exact Or.inl rfl
  | true =>
      cases pending with
      | none => exact Or.inl rfl
      | some request =>
          have record := congrArg Snapshot.auction (replay_append durable request)
          exact Or.inr ⟨request, record⟩

/-- No command, whoever issues it, moves the committed clock backwards. -/
theorem step_clock (s : State) (c : Command) :
    (project s).clock ≤ (project (step s c)).clock := by
  cases c with
  | prepare request =>
      have same : (project (step s (Command.prepare request))).clock = (project s).clock :=
        congrArg Auction.State.clock (prepare_preserves s request)
      omega
  | commit =>
      rcases commit_projects s with same | ⟨request, moved⟩
      · have unchanged : (project (step s Command.commit)).clock = (project s).clock :=
          congrArg Auction.State.clock same
        omega
      · have bound := clock_le_transition (project s) request.1 request.2
        have advanced : (project (step s Command.commit)).clock =
            (transition (project s) request.1 request.2).clock :=
          congrArg Auction.State.clock moved
        omega
  | crash => exact Nat.le_refl _
  | recover => exact Nat.le_refl _
  | idle => exact Nat.le_refl _

/-- An arbitrary finite command schedule never decreases the committed auction clock. -/
theorem run_clock (s : State) (commands : List Command) :
    (project s).clock ≤ (project (run s commands)).clock := by
  induction commands generalizing s with
  | nil => exact Nat.le_refl _
  | cons c rest ih => exact Nat.le_trans (step_clock s c) (ih (step s c))

/-- One uninterrupted recover, prepare, commit of a service request advances an
open auction by one round, from every server state. -/
theorem serviced_clock (s : State) (actions : Player → Action) :
    min 3 ((project s).clock + 1) ≤ (project (execute s (true, actions))).clock := by
  have projected : project (execute s (true, actions)) = transition (project s) true actions :=
    execute_projects s (true, actions)
  rw [projected]
  by_cases closed : 3 ≤ (project s).clock
  · have same : (transition (project s) true actions).clock = (project s).clock := by
      rw [settlement_final (project s) closed true actions]
    omega
  · have next := clock_service (project s) actions (by omega)
    omega

/-- Finite schedules containing at least `k` uninterrupted service windows. All
other commands are unconstrained and may occur before, between and after the
windows in any number. -/
inductive Serves : ℕ → List Command → Prop
  | empty : Serves 0 []
  | other (c : Command) {k : ℕ} {commands : List Command} :
      Serves k commands → Serves k (c :: commands)
  | window (actions : Player → Action) {k : ℕ} {commands : List Command} :
      Serves k commands →
      Serves (k + 1)
        (Command.recover :: Command.prepare (true, actions) :: Command.commit :: commands)

/-- From every server state, a schedule with `k` service windows advances the
committed clock by `k` rounds or to settlement. -/
theorem serves_clock {k : ℕ} {commands : List Command} (fair : Serves k commands) :
    ∀ s : State, min 3 ((project s).clock + k) ≤ (project (run s commands)).clock := by
  induction fair with
  | empty =>
      intro s
      show min 3 ((project s).clock + 0) ≤ (project s).clock
      omega
  | @other c k commands _ ih =>
      intro s
      have moved := step_clock s c
      have rest := ih (step s c)
      show min 3 ((project s).clock + k) ≤ (project (run (step s c) commands)).clock
      omega
  | @window actions k commands _ ih =>
      intro s
      have served := serviced_clock s actions
      have rest := ih (execute s (true, actions))
      show min 3 ((project s).clock + (k + 1)) ≤
        (project (run (execute s (true, actions)) commands)).clock
      omega

/-- Every schedule with three service windows settles the auction, whatever else
the scheduler does. -/
theorem serves_settles {commands : List Command} (fair : Serves 3 commands) :
    3 ≤ (project (run initial commands)).clock := by
  have bound := serves_clock fair initial
  have start : (project initial).clock = 0 := rfl
  omega

/-- Prepending arbitrary commands preserves the service windows already present in a schedule. -/
theorem serves_prepend (before : List Command) {k : ℕ} {commands : List Command}
    (fair : Serves k commands) : Serves k (before ++ commands) := by
  induction before with
  | nil => exact fair
  | cons c rest ih => exact Serves.other c ih

/-- An interruption prefix followed by one uninterrupted service window adds one guaranteed round. -/
theorem serves_window (faults : List Interruption) (actions : Player → Action) {k : ℕ}
    {commands : List Command} (fair : Serves k commands) :
    Serves (k + 1) (window faults actions ++ commands) := by
  unfold window
  rw [List.append_assoc]
  exact serves_prepend _ (Serves.window actions fair)

/-- The scripted `session` is one member of the family. -/
theorem session_serves (faults : Fin 3 → List Interruption)
    (actions : Fin 3 → Player → Action) : Serves 3 (session faults actions) := by
  have last : Serves (0 + 1) (window (faults 2) (actions 2) ++ []) :=
    serves_window (faults 2) (actions 2) Serves.empty
  rw [List.append_nil] at last
  have middle := serves_window (faults 1) (actions 1) last
  have all := serves_window (faults 0) (actions 0) middle
  unfold session
  rw [List.append_assoc]
  exact all

/-- Server state after the first `t` commands of an infinite schedule. -/
def trace (schedule : ℕ → Command) : ℕ → State
  | 0 => initial
  | t + 1 => step (trace schedule t) (schedule t)

/-- The scheduler's obligation: after every time there is a later uninterrupted
service window. Nothing is assumed about any other slot. -/
def RecurringService (schedule : ℕ → Command) : Prop :=
  ∀ t, ∃ u ≥ t, ∃ actions : Player → Action,
    schedule u = Command.recover ∧ schedule (u + 1) = Command.prepare (true, actions) ∧
      schedule (u + 2) = Command.commit

/-- One command of an infinite schedule cannot decrease the committed clock. -/
theorem trace_clock_step (schedule : ℕ → Command) (t : ℕ) :
    (project (trace schedule t)).clock ≤ (project (trace schedule (t + 1))).clock :=
  step_clock (trace schedule t) (schedule t)

/-- The committed clock is monotone in time on every infinite command schedule. -/
theorem trace_clock_mono (schedule : ℕ → Command) {t u : ℕ} (le : t ≤ u) :
    (project (trace schedule t)).clock ≤ (project (trace schedule u)).clock := by
  induction u, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ k _ ih => exact Nat.le_trans ih (trace_clock_step schedule k)

/-- A recover/prepare/commit window has exactly the effect of executing its service request. -/
theorem trace_window (schedule : ℕ → Command) (u : ℕ) (actions : Player → Action)
    (first : schedule u = Command.recover)
    (second : schedule (u + 1) = Command.prepare (true, actions))
    (third : schedule (u + 2) = Command.commit) :
    trace schedule (u + 3) = execute (trace schedule u) (true, actions) :=
  calc trace schedule (u + 3)
      = step (step (step (trace schedule u) (schedule u)) (schedule (u + 1)))
          (schedule (u + 2)) := rfl
    _ = step (step (step (trace schedule u) Command.recover)
          (Command.prepare (true, actions))) Command.commit := by
        rw [first, second, third]
    _ = execute (trace schedule u) (true, actions) := rfl

/-- Recurring service eventually advances the clock by any requested number of rounds, capped at settlement. -/
theorem trace_progress (schedule : ℕ → Command) (fair : RecurringService schedule) (k : ℕ) :
    ∀ t, ∃ u ≥ t, min 3 ((project (trace schedule t)).clock + k) ≤
      (project (trace schedule u)).clock := by
  induction k with
  | zero =>
      intro t
      exact ⟨t, Nat.le_refl t, by omega⟩
  | succ k ih =>
      intro t
      obtain ⟨u, tu, reached⟩ := ih t
      obtain ⟨w, uw, actions, first, second, third⟩ := fair u
      have waited := trace_clock_mono schedule uw
      have served := serviced_clock (trace schedule w) actions
      rw [← trace_window schedule w actions first second third] at served
      exact ⟨w + 3, by omega, by omega⟩

/-- Server traces of every schedule whose service windows recur. -/
def fairRuns : Set (Trace State) :=
  {ρ | ∃ schedule, RecurringService schedule ∧ ρ = trace schedule}

/-- A schedule consisting only of service windows for silent bidders. It shows
that the family of fair schedules is inhabited. -/
def steadySchedule : ℕ → Command
  | 0 => Command.recover
  | 1 => Command.prepare (true, fun _ => Action.silence)
  | 2 => Command.commit
  | t + 3 => steadySchedule t

/-- The uninterrupted example schedule repeats every three commands. -/
theorem steadySchedule_period (t : ℕ) : steadySchedule (t + 3) = steadySchedule t := by
  first
    | rfl
    | rw [steadySchedule]

/-- Each three-command block of the steady schedule is a service window for silent bidders. -/
theorem steadySchedule_window (t : ℕ) :
    steadySchedule (3 * t) = Command.recover ∧
    steadySchedule (3 * t + 1) = Command.prepare (true, fun _ => Action.silence) ∧
    steadySchedule (3 * t + 2) = Command.commit := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
      have e0 : 3 * (t + 1) = 3 * t + 3 := by omega
      have e1 : 3 * (t + 1) + 1 = 3 * t + 1 + 3 := by omega
      have e2 : 3 * (t + 1) + 2 = 3 * t + 2 + 3 := by omega
      rw [e2, e1, e0, steadySchedule_period, steadySchedule_period, steadySchedule_period]
      exact ih

/-- The steady schedule satisfies the recurring-service fairness assumption. -/
theorem steadySchedule_fair : RecurringService steadySchedule := by
  intro t
  obtain ⟨first, second, third⟩ := steadySchedule_window t
  exact ⟨3 * t, by omega, fun _ => Action.silence, first, second, third⟩

/-- Availability as a property of a run family: on every schedule with recurring
service windows, an open auction is eventually settled. This instantiates
`Properties.AvailabilityOn` with the adversary choosing every other slot. -/
theorem fair_availability :
    Properties.AvailabilityOn (Set.univ : Set Unit) fairRuns
      (fun _ s => (project s).clock < 3) (fun _ s => 3 ≤ (project s).clock) := by
  have member : trace steadySchedule ∈ fairRuns := ⟨steadySchedule, steadySchedule_fair, rfl⟩
  have start : (project (trace steadySchedule 0)).clock = 0 := rfl
  refine ⟨⟨trace steadySchedule, member⟩, ?_, ?_⟩
  · intro r _
    refine ⟨trace steadySchedule, member, 0, ?_⟩
    show (project (trace steadySchedule 0)).clock < 3
    omega
  · rintro ρ ⟨schedule, fair, rfl⟩ r _ t _
    obtain ⟨u, tu, reached⟩ := trace_progress schedule fair 3 t
    refine ⟨u, tu, ?_⟩
    show 3 ≤ (project (trace schedule u)).clock
    omega

/-- The assumption cannot be dropped: `permanent_outage` is a schedule with no
service window on which the clock never moves. -/
theorem outage_not_served (slots : ℕ) :
    (project (run (crash initial) (List.replicate slots Command.idle))).clock < 3 := by
  have stuck := permanent_outage slots
  omega
end Dovetail.Examples.Auction.Server
