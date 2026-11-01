import Dovetail.Examples.Auction

noncomputable section
namespace Dovetail.Examples.Auction
open scoped Classical

/-- A realized pair of actions, including silence, malformed requests and aborts. -/
def pairPlan (actions : Action × Action) : Plan := (actions.1, fun _ => actions.2)

def firstActions (plans : Player → Plan) : Player → Action := fun i => (plans i).1
def secondActions (plans : Player → Plan) : Player → Action := fun i => (plans i).2 (plans i).1

/-- Three actual substrate transitions, with an arbitrary pair of own actions. -/
def executePair (plans : Player → Plan) (i : Player) (actions : Action × Action) : State :=
  transition
    (transition
      (transition initial true (Function.update (firstActions plans) i actions.1))
      true (Function.update (secondActions plans) i actions.2))
    true (fun _ => .silence)

theorem executePair_matches_plan (plans : Player → Plan) (i : Player) (actions : Action × Action) :
    executePair plans i actions = runPlans (Function.update plans i (pairPlan actions)) 3 := by
  have first : firstActions (Function.update plans i (pairPlan actions)) =
      Function.update (firstActions plans) i actions.1 := by
    funext j; by_cases h : j = i
    · subst j; simp [firstActions, pairPlan]
    · simp [firstActions, h]
  have second : secondActions (Function.update plans i (pairPlan actions)) =
      Function.update (secondActions plans) i actions.2 := by
    funext j; by_cases h : j = i
    · subst j; simp [secondActions, pairPlan]
    · simp [secondActions, h]
  change _ = transition (transition (transition initial true
    (firstActions (Function.update plans i (pairPlan actions)))) true
    (secondActions (Function.update plans i (pairPlan actions)))) true _
  rw [first, second]
  rfl

/-- The second local view contains only this bidder's admission and previous action. -/
def secondView (a : Action) : arena.View 0 := (1, admit none a, some a, none)

theorem actual_second_view (plans : Player → Plan) (i : Player) (a : Action) :
    view (transition initial true (Function.update (firstActions plans) i a)) i = secondView a := by
  simp [view, transition, initial, released, secondView]

/-- Arbitrary retained memory and randomized choices at both admission opportunities.
    The view argument is exactly the view proved by `actual_second_view`. -/
def controllerPairs {Memory : Type} (i : Player) (value : Bid)
    (controller : arena.Controller i Memory) : PMF (Action × Action) :=
  (controller.initial value).bind fun m =>
    (controller.move value (view initial i) m).bind fun first =>
      (controller.move value (secondView first.1) first.2).map fun second => (first.1, second.1)

/-- The realized operational outcome law, including correlations via private memory. -/
def controllerOutcome {Memory : Type} (plans : Player → Plan) (i : Player) (value : Bid)
    (controller : arena.Controller i Memory) : PMF State :=
  (controllerPairs i value controller).map (executePair plans i)

theorem controller_reduction {Memory : Type} (plans : Player → Plan) (i : Player) (value : Bid)
    (controller : arena.Controller i Memory) :
    controllerOutcome plans i value controller =
      (controllerPairs i value controller).map
        (fun actions => runPlans (Function.update plans i (pairPlan actions)) 3) := by
  unfold controllerOutcome
  congr 1
  funext actions
  exact executePair_matches_plan plans i actions

theorem operational_ir (values : Player → Bid) (i : Player) :
    0 ≤ (game values).payoff (recommendations values) i := by
  have h := truthful_report_ir (finalReports (recommendations values)) i (values i)
  have eq : Function.update (finalReports (recommendations values)) i (some (values i)) =
      finalReports (recommendations values) := by
    apply Function.update_eq_self
  show 0 ≤ reportUtility (values i) (finalReports (recommendations values)) i
  simpa only [eq] using h

/-- Covers every distribution on actual two-action executions, hence every controller
    with arbitrary private memory under the stated two-opportunity service schedule. -/
theorem randomized_operational_bound (values : Player → Bid) (i : Player)
    (actions : PMF (Action × Action)) :
    FiniteUtility.expected actions
      (fun a => (terminalUtility (values i) (executePair (recommendations values) i a) i : ℝ)) ≤
      ((game values).payoff (recommendations values) i : ℝ) := by
  apply FiniteUtility.upper
  intro a
  rw [executePair_matches_plan]
  exact_mod_cast operational_nash values i (pairPlan a)

/-- The stronger dominant-strategy statement keeps arbitrary opponent plans fixed. -/
theorem randomized_operational_dominance (values : Player → Bid) (plans : Player → Plan)
    (i : Player) (actions : PMF (Action × Action)) :
    FiniteUtility.expected actions
      (fun a => (terminalUtility (values i) (executePair plans i a) i : ℝ)) ≤
      ((game values).payoff ((game values).change plans i (honestPlan (values i))) i : ℝ) := by
  apply FiniteUtility.upper
  intro a
  rw [executePair_matches_plan]
  exact_mod_cast operational_dominance values plans i (pairPlan a)

theorem private_memory_dominance {Memory : Type} (values : Player → Bid) (plans : Player → Plan)
    (i : Player) (controller : arena.Controller i Memory) :
    FiniteUtility.expected (controllerPairs i (values i) controller)
      (fun a => (terminalUtility (values i) (executePair plans i a) i : ℝ)) ≤
      ((game values).payoff ((game values).change plans i (honestPlan (values i))) i : ℝ) :=
  randomized_operational_dominance values plans i _

theorem private_memory_bound {Memory : Type} (values : Player → Bid) (i : Player)
    (controller : arena.Controller i Memory) :
    FiniteUtility.expected (controllerPairs i (values i) controller)
      (fun a => (terminalUtility (values i) (executePair (recommendations values) i a) i : ℝ)) ≤
      ((game values).payoff (recommendations values) i : ℝ) :=
  randomized_operational_bound values i _

/-- Before release, the complete local two-opportunity action law cannot depend on
    opponents' values: its parameters contain only this bidder's value and code. -/
theorem pre_release_controller_law {Memory : Type} (values values' : Player → Bid)
    (i : Player) (same : values i = values' i) (controller : arena.Controller i Memory) :
    controllerPairs i (values i) controller = controllerPairs i (values' i) controller := by
  rw [same]

end Dovetail.Examples.Auction
