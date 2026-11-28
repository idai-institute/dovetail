import Dovetail.Examples.AuctionServer
import Dovetail.Examples.AuctionIncentives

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

/-- No bidder cooperation is needed once the service-window contract holds. -/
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
end Dovetail.Examples.Auction.Server
