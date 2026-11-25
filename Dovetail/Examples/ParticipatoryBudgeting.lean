import Dovetail.Institutions.ParticipatoryBudgeting.Scenarios
import Dovetail.Institutions.ParticipatoryBudgeting.SearchCost
import Dovetail.Protocol.Assumptions

/-! An externally sourced fairness target with concrete service/arena execution.
The small arena is a reporting fixture; the main requirements quantify separately
across arbitrary finite elections. No incentive or privacy guarantee is asserted. -/
noncomputable section
set_option maxRecDepth 20000
namespace Dovetail.Examples.ParticipatoryBudgeting
open Institutions.ParticipatoryBudgeting Institutions.ParticipatoryBudgeting.Scenarios
open Protocol Verification
open scoped BigOperators

abbrev arena : Arena 1 where
  State := State 4
  Event := Unit
  Action _ := Request 4
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := State 4
  EnvView := Unit
  initial _ := PMF.pure majority.initial
  step s _ a := PMF.pure ((majority.handle (a 0) s).1, [])
  observe _ h := History.current h
  envObserve _ := ()

def context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (), Set.mem_univ _⟩
  horizon := 5
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by intros; simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Model 1 := ⟨arena, context, fun _ _ _ => PMF.pure .status,
  "Closed fixed integer-score profile; atomic durable treasury with fixed project accounts. The reporting arena executes the actual handler. Generic requirements quantify all finite elections. No incentive, privacy, eligibility, distributed consensus or physical payment claim."⟩

theorem arena_safe : model.StateInvariant majority.Valid := by
  apply model.stateInvariant_of_invariant
  intro theta
  constructor
  · intro s hs
    have eq : s = majority.initial := by simpa [model, arena] using hs
    simpa [eq] using majority.initial_valid
  · intro s t valid possible
    obtain ⟨e, actions, events, h⟩ := possible
    have eq : (t, events) = ((majority.handle (actions 0) s).1, []) := by
      simpa [model, arena] using h
    have state : t = (majority.handle (actions 0) s).1 := congrArg Prod.fst eq
    rw [state]
    exact majority.handle_valid (actions 0) s valid

def requirements : List (Requirement model) := [
  ⟨"allocation/feasible-FJR-and-exhaustive", ∀ n m (E : Election n m), 0 < n → E.Meets E.allocate⟩,
  ⟨"allocation/approval-EJR", ∀ n m (_population : 0 < n) (budget : ℕ)
    (cost : Fin m → ℕ) (ballot : Fin n → Projects m) (S : Voters n) (T : Projects m),
    S.Nonempty → n * (∑ p ∈ T, cost p) ≤ S.card * budget →
    (∀ i ∈ S, T ⊆ ballot i) →
    ∃ i ∈ S, T.card ≤ ((approvalElection budget cost ballot).allocate ∩ ballot i).card⟩,
  ⟨"allocation/approval-core-and-linear-scan-bound", ∀ n m (E : Election n m),
    0 < n → E.IsApproval →
    (E.residualLevelsMetered m E.residualInitial).1.chosen = E.allocationCore ∧
    (E.residualLevelsMetered m E.residualInitial).2 ≤ 2 * m⟩,
  ⟨"allocation/score-proposal-bound", ∀ n m (E : Election n m) remaining,
    (E.candidates remaining).length ≤ n * 2 ^ m⟩,
  ⟨"boundary/one-voter-exact-knapsack-optimality", ∀ m (E : Election 1 m) T,
    E.Feasible T → E.utility 0 T ≤ E.utility 0 E.allocate⟩,
  ⟨"clients/all-adaptive-randomized-invariant", ∀ n m (E : Election n m) (X : Type)
    (client : Program (api m) X), ∀ out ∈ (client.run E.service).support, E.Valid out.1⟩,
  ⟨"treasury/cash-plus-actual-credits", ∀ n m (E : Election n m) (X : Type)
    (client : Program (api m) X), ∀ out ∈ (client.run E.service).support,
    out.1.cash + ∑ p, out.1.credit p = E.budget⟩,
  ⟨"finalization/every-final-outcome-meets-requirements", ∀ n m (E : Election n m)
    (X : Type), 0 < n → ∀ (client : Program (api m) X) out,
    out ∈ (client.run E.service).support → ∀ W, out.1.outcome = some W → E.Meets W⟩,
  ⟨"finalization/stable-through-arbitrary-clients", ∀ n m (E : Election n m) (X : Type)
    (client : Program (api m) X) s W, s.outcome = some W →
    ∀ out ∈ (client.eval E.service s).support, out.1.outcome = some W⟩,
  ⟨"payment/delayed-retry-rejected", ∀ n m (E : Election n m) (X : Type)
    (client : Program (api m) X) s p, p ∈ s.paid → ∀ out,
    out ∈ (client.eval E.service s).support → E.pay p out.1 = (out.1, false)⟩,
  ⟨"payment/unselected-rejected", ∀ n m (E : Election n m) p s,
    p ∉ Election.selected s → E.pay p s = (s, false)⟩,
  ⟨"recovery/every-crash-schedule-preserves-ledger-invariant", ∀ n m (E : Election n m)
    (node : Node m) (steps : List (Step m)),
    E.Valid node.ledger → E.Valid (E.operate node steps).ledger⟩,
  ⟨"recovery/every-crash-schedule-refines-atomic-payments", ∀ n m (E : Election n m)
    (node : Node m) (steps : List (Step m)),
    ∃ payments, (E.operate node steps).ledger = E.applyPayments node.ledger payments⟩,
  ⟨"recovery/interrupted-payment-applied-at-most-once", ∀ n m (E : Election n m)
    (p : Fin m) (s : State m) (steps : List (Step m)),
    (∀ c ∈ steps, ∀ q, c = Step.intend q → q = p) →
    (E.operate ⟨s, none⟩ steps).ledger = s ∨
      (E.operate ⟨s, none⟩ steps).ledger = (E.pay p s).1⟩,
  ⟨"recovery/retry-after-any-interruption-pays-once", ∀ n m (E : Election n m)
    (p : Fin m) (s : State m) (steps : List (Step m)),
    (∀ c ∈ steps, ∀ q, c = Step.intend q → q = p) →
    (E.operate ⟨s, none⟩ (steps ++ [Step.intend p, Step.execute])).ledger = (E.pay p s).1⟩,
  ⟨"execution/exact-DSL-result", ∀ n m (E : Election n m),
    Election.honest.run E.service = PMF.pure (E.settled, ())⟩,
  ⟨"execution/exact-project-count-plus-one-calls", ∀ n m (E : Election n m),
    Election.honest.run (E.service.metered (fun _ _ _ => 1)) = PMF.pure ((E.settled, m+1), ())⟩,
  ⟨"execution/all-selected-projects-paid", ∀ n m (E : Election n m), 0 < n →
    E.Valid E.settled ∧ E.settled.outcome = some E.allocate ∧ E.settled.paid = E.allocate⟩,
  ⟨"arena/all-strategy-execution-safety", model.StateInvariant majority.Valid⟩,
  ⟨"representation/minority-project-funded", (3 : Fin 4) ∈ majority.allocate⟩,
  ⟨"mutation/approval-score-majority-capture", majority.Feasible naive ∧ ¬ majority.FJR naive⟩,
  ⟨"boundary/profitable-ballot-manipulation", truthful.allocate = {0,1} ∧
    misreported.allocate = {0,2} ∧ truthful.utility 1 truthful.allocate < truthful.utility 1 misreported.allocate⟩,
  ⟨"boundary/zero-budget-free-projects", free.allocate = Finset.univ⟩]

abbrev bundle : Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ E => E.allocation_meets
  · exact fun _ _ => allocation_ejr
  · exact fun _ _ E => E.approval_core_metered
  · exact fun _ _ E => E.candidate_count_le
  · exact fun _ E => single_voter_fjr_optimal E E.allocate (E.allocation_meets (by decide)).2.1
  · exact fun _ _ E _ => E.every_client_valid
  · exact fun _ _ E _ => E.every_client_conserves
  · exact fun _ _ E _ => E.every_finalized_allocation
  · exact fun _ _ E _ => E.every_client_final
  · exact fun _ _ E _ => E.delayed_replay_rejected
  · exact fun _ _ E => E.unselected_rejected
  · exact fun _ _ E => E.operate_valid
  · exact fun _ _ E => E.operate_refines
  · exact fun _ _ E => E.payment_at_most_once
  · exact fun _ _ E => E.payment_completes
  · exact fun _ _ E => E.honest_runs
  · exact fun _ _ E => E.honest_call_count
  · exact fun _ _ E => E.settled_spec
  · exact arena_safe
  · exact minority_funded
  · exact naive_fails_fjr
  · exact report_manipulation
  · exact free_projects_included

end Dovetail.Examples.ParticipatoryBudgeting
