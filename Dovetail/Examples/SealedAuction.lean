import Dovetail.Examples.AuctionIncentives
import Dovetail.Protocol.Game

/-! An agent-authored, end-to-end verification bundle. The statements below are
    the exact claims certified by scripts/dovetail.py, including their quantifiers. -/
noncomputable section
namespace Dovetail.Examples.Auction
open scoped Classical

def MemoryIncentives : Prop := verificationModel.Incentive (fun _ => .silence) 0

theorem memory_incentives : MemoryIncentives := by
  refine ⟨le_rfl, ⟨fun _ => (0 : Bid), Set.mem_univ _⟩, ?_⟩
  intro values _ η hη i Memory attack
  have env : η = service := hη
  subst η
  refine ⟨Probability.bounded_summable _ _ 3 (fun w => utility_bounded values w.1 i), ?_⟩
  change arena.coalitionPayoff values honest service attack (fun _ => true)
    (fun _ => .silence) 3 (fun h => utility values h i) _ ≤
      (context.game values service (by rfl)).payoff honest i + 0
  rw [honest_payoff, add_zero]
  exact arbitrary_memory_incentive values i Memory attack

def AdversarialSettlement : Prop := ∀ (C : Set Player) (Memory : Type)
    (values : arena.Types) (attack : arena.CoalitionPolicy C Memory),
    ∀ w ∈ (arena.runCoalition values honest service attack (fun _ => true) (fun _ => .silence) 3).support,
      (History.current w.1).clock = 3

theorem adversarial_settlement : AdversarialSettlement := by
  intro C Memory values attack w hw
  exact (coalition_admitted values attack 3 (by decide) w hw).1

/-- A concrete limit: the second bidder can lower the winner's payment by abstaining.
    Truthfulness is unilateral IC, not a claim of collusion resistance. -/
def collusionValues : Player → Bid := ![3, 2, 0, 0]
def collusionReports : Reports := ![some 3, none, some 0, some 0]
theorem collusion_profitable :
    reportUtility (collusionValues 0) collusionReports 0 + reportUtility (collusionValues 1) collusionReports 1 >
    reportUtility (collusionValues 0) (fun j => some (collusionValues j)) 0 +
      reportUtility (collusionValues 1) (fun j => some (collusionValues j)) 1 := by decide +kernel

def collusionPlans : Player → Plan := ![honestPlan 3, abstainPlan, honestPlan 0, honestPlan 0]

/-- The profitable reports are realized by permitted admission plans and actual
    three-round terminal utilities, rather than an infeasible payoff table. -/
theorem collusion_execution_profitable :
    (game collusionValues).payoff collusionPlans 0 + (game collusionValues).payoff collusionPlans 1 >
    (game collusionValues).payoff (recommendations collusionValues) 0 +
      (game collusionValues).payoff (recommendations collusionValues) 1 := by decide +kernel

/-- The specification deliberately permits winner/price disclosure at close. -/
theorem release_reveals :
    view (runPlans (recommendations (fun _ => 0)) 3) 3 ≠
    view (runPlans (recommendations (fun j => if j = 1 then 3 else 0)) 3) 3 := by decide +kernel

abbrev bundle : Verification.Bundle 4 where
  model := verificationModel
  requirements := [
    ⟨"accounting/derived-ledger-identity-all-profiles", verificationModel.StateInvariant (fun s => ledgerTotal s = 12)⟩,
    ⟨"accounting/derived-ledger-identity-coalition-paths", context.StatefulByzantineCorrect honest 4
      (fun _ => true) (fun _ => .silence) (fun _ ρ => ∀ t, ledgerTotal (History.current (ρ t)) = 12)⟩,
    ⟨"privacy/adaptive-coalitions-before-release", ∀ C, verificationModel.ConfidentialUntil 3 C
      (fun _ _ => True) (fun _ => true) (fun _ => .silence)⟩,
    ⟨"settlement/three-enabled-rounds-against-coalitions", AdversarialSettlement⟩,
    ⟨"settlement/finality", ∀ s, 3 ≤ s.clock → ∀ enabled a, transition s enabled a = s⟩,
    ⟨"admission/retry-and-abort-cannot-rewrite", ∀ id bid a, admit (some (id, bid)) a = some (id, bid)⟩,
    ⟨"incentives/current-view-Nash", verificationModel.ViewIncentive 0⟩,
    ⟨"incentives/arbitrary-private-memory-deviation", MemoryIncentives⟩,
    ⟨"participation/execution-outside-option", verificationModel.IndividuallyRational⟩,
    ⟨"semantics/program-interpreter-agreement", ∀ plans,
      ((executionProgram plans).run roundService).map Prod.fst = PMF.pure (runPlans plans 3)⟩,
    ⟨"resources/three-service-calls", ∀ plans,
      ((executionProgram plans).run (roundService.metered (fun _ _ _ => 1))).map (fun out => out.1.2) = PMF.pure 3⟩,
    ⟨"boundary/collusion-counterexample",
      (game collusionValues).payoff collusionPlans 0 + (game collusionValues).payoff collusionPlans 1 >
      (game collusionValues).payoff (recommendations collusionValues) 0 +
        (game collusionValues).payoff (recommendations collusionValues) 1⟩]
  nonempty := by simp
  unique_names := by decide

theorem certificate : Verification.Certificate bundle := by
  intro requirement member
  simp only [bundle, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verificationModel.stateInvariant_of_invariant _ derived_ledger_invariant
  · exact byzantine_derived_ledger_identity
  · exact active_privacy_before_release
  · exact adversarial_settlement
  · exact settlement_final
  · exact admission_replay
  · exact robust_nash
  · exact memory_incentives
  · exact individual_rationality
  · exact interpreter_agreement
  · exact three_service_calls
  · exact collusion_execution_profitable
end Dovetail.Examples.Auction
