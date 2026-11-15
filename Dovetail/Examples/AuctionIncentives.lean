import Dovetail.Examples.AuctionPrivacy
import Dovetail.IndependentLaws

noncomputable section
namespace Dovetail.Examples.Auction
open scoped Classical
set_option maxHeartbeats 800000

/-- Honest participants have one binding report after their first opportunity. -/
def Admitted (values : arena.Types) (C : Set Player) (time : ℕ) (s : State) : Prop :=
  s.clock = time ∧ ∀ j, j ∉ C → s.admissions j = if time = 0 then none else some (0, values j)

theorem admitted_step (values : arena.Types) (C : Set Player) (time : ℕ) (s : State)
    (a : Player → Action) (before : time < 3) (old : Admitted values C time s)
    (honestAction : ∀ j, j ∉ C → a j = if s.clock = 0 then .submit 0 (values j) else .silence) :
    Admitted values C (time + 1) (transition s true a) := by
  have hc := old.1
  refine ⟨by simpa [hc] using clock_service s a (by omega), ?_⟩
  intro j hj
  by_cases zero : time = 0
  · have clock : s.clock = 0 := hc.trans zero
    simp [transition, clock, honestAction j hj, old.2 j hj, zero, admit]
  · have report : s.admissions j = some (0, values j) := by simpa [zero] using old.2 j hj
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false]
    simp only [transition, Bool.not_true, Bool.false_or, decide_eq_true_eq,
      if_neg (by omega : ¬ 3 ≤ s.clock)]
    split
    · change admit (s.admissions j) (a j) = _
      rw [report]
      exact admission_replay 0 (values j) (a j)
    · exact report

theorem coalition_admitted {C : Set Player} {Memory : Type} (values : arena.Types)
    (attack : arena.CoalitionPolicy C Memory) (time : ℕ) (before : time ≤ 3) :
    ∀ w ∈ (arena.runCoalition values honest service attack (fun _ => true) (fun _ => .silence) time).support,
      Admitted values C time (History.current w.1) := by
  induction time with
  | zero =>
    intro w hw
    simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.pure_bind] at hw
    obtain ⟨m, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ time ih =>
    intro w hw
    obtain ⟨previous, hp, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    rw [coalitionNext_eq] at hw
    obtain ⟨choice, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    apply admitted_step values C time _ _ (by omega) (ih (by omega) previous hp)
    intro j hj
    simp [attackActions, hj]

theorem behavioral_admitted (values : arena.Types) (i : Player) (deviation : arena.Strategy i)
    (time : ℕ) (before : time ≤ 3) :
    ∀ h ∈ (arena.run values (Function.update honest i deviation) service time).support,
      Admitted values {i} time (History.current h) := by
  induction time with
  | zero =>
    intro h hh
    have eq : h = History.start initial := by simpa [Arena.run, arena] using hh
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ time ih =>
    intro h hh
    obtain ⟨previous, hp, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    obtain ⟨e, he, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    have ee : e = true := by simpa [service] using he
    subst e
    obtain ⟨actions, ha, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    have eq : out = (transition (History.current previous) true actions, []) := by simpa [arena] using ho
    rw [History.current_advance, eq]
    apply admitted_step values {i} time _ _ (by omega) (ih (by omega) previous hp)
    intro j hj
    have hji : j ≠ i := hj
    have chosen := independent_support _ _ ha j
    simpa [Function.update_of_ne hji, honest, arena, view] using chosen

def truthfulUtility (values : arena.Types) (i : Player) : ℝ :=
  reportUtility (values i) (fun j => some (values j)) i

theorem settled_utility_upper (values : arena.Types) (i : Player) (s : State)
    (admitted : Admitted values {i} 3 s) : (terminalUtility (values i) s i : ℝ) ≤ truthfulUtility values i := by
  have reportsEq : reports s = Function.update (fun j => some (values j)) i (reports s i) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h, reports, admitted.2 j h]
  have updateTruth : Function.update (fun j => some (values j)) i (some (values i)) =
      (fun j => some (values j)) := Function.update_eq_self i _
  have bound := truthful_report_dominant (values i) (fun j => some (values j)) i (reports s i)
  rw [updateTruth, ← reportsEq] at bound
  simpa [terminalUtility, admitted.1, truthfulUtility] using (Rat.cast_le.mpr bound :
    (reportUtility (values i) (reports s) i : ℝ) ≤ _)

/-- Actual expected payoff, against every randomized private-memory unilateral attack. -/
theorem arbitrary_memory_incentive (values : arena.Types) (i : Player) (Memory : Type)
    (attack : arena.CoalitionPolicy ({i} : Set Player) Memory) :
    arena.coalitionPayoff values honest service attack (fun _ => true) (fun _ => .silence) 3
      (fun h => utility values h i)
      (Probability.bounded_summable _ _ 3 (fun w => utility_bounded values w.1 i)) ≤
      truthfulUtility values i := by
  apply Probability.expectation_upper
  intro w hw
  exact settled_utility_upper values i _ (coalition_admitted values attack 3 (by decide) w hw)

/-- The recommended code's entire finite law is computed by the arena interpreter. -/
theorem honest_run (values : arena.Types) :
    arena.run values honest service 3 = PMF.pure (planHistory (recommendations values) 3) := by
  simp [Arena.run, Arena.next, arena, honest, service, independent_pure, PMF.pure_bind, PMF.pure_map,
    view, released, transition, initial, planHistory, runPlans, recommendations, honestPlan,
    History.current, History.advance, History.start, admit]

theorem honest_payoff (values : arena.Types) :
    ∀ i, (context.game values service (by rfl)).payoff honest i = truthfulUtility values i := by
  intro i
  simp only [OperationalContext.game, Probability.finiteGame, Probability.expectation, context, honest_run]
  have single (h : arena.Hist) :
      ∑' x, ((PMF.pure h) x).toReal * utility values x i = utility values h i := by
    rw [tsum_eq_single h]
    · simp
    · intro x hx
      simp [PMF.pure_apply, hx]
  rw [single]
  rfl


theorem robust_nash : verificationModel.ViewIncentive 0 := by
  intro values η hη
  have env : η = service := hη
  subst η
  refine ⟨le_rfl, ?_⟩
  intro i deviation
  dsimp only [verificationModel]
  rw [StrategicGame.change_eq_update]
  conv_rhs => rw [honest_payoff, add_zero]
  simp only [OperationalContext.game, Probability.finiteGame, context]
  exact Probability.expectation_upper
    (arena.run values (Function.update honest i deviation) service 3)
    (fun h => utility values h i)
    (context.integrable values (Function.update honest i deviation) service (by rfl) i)
    (truthfulUtility values i)
    (fun h hh => settled_utility_upper values i _
      (behavioral_admitted values i deviation 3 (by decide) h hh))


theorem individual_rationality : verificationModel.IndividuallyRational := by
  intro values η hη i
  have env : η = service := hη
  subst η
  change 0 ≤ (context.game values service (by rfl)).payoff honest i
  rw [honest_payoff]
  have h := truthful_report_ir (fun j => some (values j)) i (values i)
  rw [Function.update_eq_self] at h
  unfold truthfulUtility
  exact_mod_cast h
end Dovetail.Examples.Auction
