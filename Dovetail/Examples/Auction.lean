import Dovetail.Examples.AuctionReports

namespace Dovetail.Examples.Auction
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure State where
  clock : ℕ
  admissions : Player → Local
  previous : Player → Option Action

def initial : State := ⟨0, fun _ => none, fun _ => none⟩
def reports (s : State) : Reports := fun i => (s.admissions i).map Prod.snd

def transition (s : State) (service : Bool) (actions : Player → Action) : State :=
  if !service || decide (3 ≤ s.clock) then s
  else if s.clock < 2 then
    ⟨s.clock + 1, fun i => admit (s.admissions i) (actions i), fun i => some (actions i)⟩
  else {s with clock := 3}

def released (s : State) : Option (Option Player × ℕ) :=
  if 3 ≤ s.clock then some (chooseWinner (reports s), price (reports s)) else none

/-- Other bidders' reports and admission metadata are hidden until settlement. -/
def view (s : State) (i : Player) := (s.clock, s.admissions i, s.previous i, released s)

def wallet (s : State) (i : Player) : ℕ :=
  if 3 ≤ s.clock ∧ chooseWinner (reports s) = some i then 3 - price (reports s) else 3

def seller (s : State) : ℕ :=
  if 3 ≤ s.clock ∧ (chooseWinner (reports s)).isSome then price (reports s) else 0

def ledgerTotal (s : State) : ℕ := seller s + ∑ i, wallet s i

/-- Once a bid is admitted, no later action changes it: admission is idempotent under retries and
resubmissions. -/
theorem admission_replay (id : RequestId) (bid : Bid) (a : Action) :
    admit (some (id, bid)) a = some (id, bid) := by cases a <;> rfl

/-- After settlement (clock at least 3) the auction state is final: no service step or action
changes it. -/
theorem settlement_final (s : State) (h : 3 ≤ s.clock) (service : Bool) (a : Player → Action) :
    transition s service a = s := by simp [transition, h]

theorem pre_release_privacy (s t : State) (i : Player)
    (_hs : s.clock < 3) (ht : t.clock < 3)
    (clock : s.clock = t.clock) (own : s.admissions i = t.admissions i)
    (previous : s.previous i = t.previous i) : view s i = view t i := by
  simp [view, released, Nat.not_le.mpr ht, clock, own, previous]

def terminalUtility (value : Bid) (s : State) (i : Player) : ℚ :=
  if 3 ≤ s.clock then reportUtility value (reports s) i else 0

/-- Plans include any response to the bidder's own first action. In this private
    two-round interface there is no other opponent-dependent input before close. -/
abbrev Plan := Action × (Action → Action)
def planReport (p : Plan) : Option Bid :=
  (admit (admit none p.1) (p.2 p.1)).map Prod.snd

def honestPlan (v : Bid) : Plan := (.submit 0 v, fun _ => .silence)
def abstainPlan : Plan := (.abstain, fun _ => .abstain)

def recommendations (values : Player → Bid) : Player → Plan := fun i => honestPlan (values i)
def finalReports (plans : Player → Plan) : Reports := fun i => planReport (plans i)

def runPlans (plans : Player → Plan) : ℕ → State
  | 0 => initial
  | t + 1 => transition (runPlans plans t) true
      (fun i => if t = 0 then (plans i).1 else (plans i).2 (plans i).1)

theorem closes_in_two (plans : Player → Plan) : (runPlans plans 2).clock = 2 := rfl
theorem settles_in_three (plans : Player → Plan) : (runPlans plans 3).clock = 3 := rfl
theorem final_reports (plans : Player → Plan) : reports (runPlans plans 3) = finalReports plans := rfl

abbrev game (values : Player → Bid) : RationalGame Player where
  Strategy := fun _ => Plan
  payoff plans i := terminalUtility (values i) (runPlans plans 3) i

theorem payoff_execution (values : Player → Bid) (plans : Player → Plan) (i : Player) :
    (game values).payoff plans i = reportUtility (values i) (finalReports plans) i := rfl

theorem reports_change (plans : Player → Plan) (i : Player) (p : Plan) :
    finalReports (Function.update plans i p) = Function.update (finalReports plans) i (planReport p) := by
  funext j
  by_cases h : j = i
  · subst j; simp [finalReports]
  · simp [finalReports, h]

theorem honest_plan_report (v : Bid) : planReport (honestPlan v) = some v := rfl

theorem operational_dominance (values : Player → Bid) (plans : Player → Plan) (i : Player) (d : Plan) :
    (game values).payoff ((game values).change plans i d) i ≤
      (game values).payoff ((game values).change plans i (honestPlan (values i))) i := by
  show reportUtility (values i) (finalReports (Function.update plans i d)) i ≤
    reportUtility (values i) (finalReports (Function.update plans i (honestPlan (values i)))) i
  rw [reports_change, reports_change, honest_plan_report]
  exact truthful_report_dominant (values i) (finalReports plans) i (planReport d)

theorem operational_nash (values : Player → Bid) : (game values).Nash (recommendations values) := by
  intro i d
  have h := operational_dominance values (recommendations values) i d
  have unchanged : Function.update (recommendations values) i (honestPlan (values i)) =
      recommendations values := by
    funext j
    by_cases hj : j = i
    · subst j; simp [recommendations]
    · simp [hj]
  simpa only [RationalGame.change, unchanged] using h

noncomputable abbrev arena : Arena 4 where
  State := State
  Event := Unit
  Action := fun _ => Action
  EnvAction := Bool
  PrivateType := fun _ => Bid
  View := fun _ => ℕ × Local × Option Action × Option (Option Player × ℕ)
  EnvView := ℕ
  initial := fun _ => PMF.pure initial
  step s service actions := PMF.pure (transition s service actions, [])
  observe i h := view (History.current h) i
  envObserve h := (History.current h).clock

noncomputable def planProfile (plans : Player → Plan) : arena.Profile := fun i _ v =>
  PMF.pure (if v.1 = 0 then (plans i).1 else (plans i).2 (v.2.2.1.getD .silence))
noncomputable def service : arena.Environment := fun _ => PMF.pure true

def planHistory (plans : Player → Plan) : ℕ → arena.Hist
  | 0 => History.start initial
  | t + 1 => History.advance (planHistory plans t) true
      (fun i => if t = 0 then (plans i).1 else (plans i).2 (plans i).1)
      (runPlans plans (t + 1), [])

/-- The strategic game is the utility of the actual arena at settlement. -/
theorem arena_settlement (values : Player → Bid) (plans : Player → Plan) :
    (arena.run values (planProfile plans) service 3).map History.current =
      PMF.pure (runPlans plans 3) := by
  simp [Arena.run, Arena.next, arena, planProfile, service, independent_pure,
    PMF.pure_bind, PMF.pure_map, History.current, History.start, History.advance,
    transition, initial, view, runPlans, released]
end Dovetail.Examples.Auction
