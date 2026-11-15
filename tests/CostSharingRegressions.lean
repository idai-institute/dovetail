import Dovetail.Examples.SharedInfrastructureAssumptions
import Dovetail.Protocol.AuditBackend

namespace CostSharingRegressions
open scoped BigOperators
open Dovetail
open Mechanisms.CostSharing
open Mechanisms.CostSharing.Scenarios

/-- The proof is not an enumeration of the representative four organizations. -/
theorem arbitrary_population_and_memory (D : Resources 101 37) :
    (D.rule.setup 100000).ExpectedCoalitionResistance := D.rule.arbitrary_memory_coalitions _

theorem beneficiaries_resist_internal_bribes (D : Resources 101 37) :
    D.rule.ServedCoalitionResistance 100000 := D.rule.served_coalition_resistance _

def freeService : Resources 7 0 where
  needs := fun _ _ => false
  cost := fun r => Fin.elim0 r
  nonnegative := by intro r; exact Fin.elim0 r

/-- Silence is explicit opt-out, even when all costs and values are zero. -/
theorem free_service_respects_opt_out (r : Submitted 7 10) (i : Fin 7) (absent : r i = none) :
    i ∉ freeService.rule.choose (reported r) := freeService.rule.abstention_excluded _ _ absent

theorem free_service_serves_willing_zero_values :
    freeService.rule.choose (fun _ => 0) = Finset.univ := by decide +kernel

theorem empty_population (R : Rule 0) (v : Values 0) : R.choose v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  exact Fin.elim0 i

/-- Equality is affordable: losing the indifferent member changes other charges. -/
theorem zero_surplus_member_is_retained : (1 : Fin 4) ∈ served ∧
    infrastructure.rule.utility (valueProfile values) served 1 = 0 := by decide +kernel

theorem elimination_must_reach_a_fixed_point :
    onePass subscriptionValues ≠ subscriptionTruth := by decide +kernel

/-- Full information can be pooled; the probability space need not be finite. -/
theorem arbitrary_correlated_law (R : Rule 19) (v : Values 19) (C : Set (Fin 19))
    (p : PMF Nat) (out : Nat → Participants 19)
    (outside : ∀ x ∈ p.support, ∀ i ∈ out x, i ∉ C → R.share (out x) i ≤ v i)
    (integrable : ∀ i, Summable (fun x => (p x).toReal * (R.utility v (out x) i : ℝ)))
    (no_harm : ∀ i ∈ C, (R.utility v (R.choose v) i : ℝ) ≤
      Probability.expectation p (fun x => (R.utility v (out x) i : ℝ)) (integrable i)) :
    ∀ i ∈ C, Probability.expectation p (fun x => (R.utility v (out x) i : ℝ)) (integrable i) =
      (R.utility v (R.choose v) i : ℝ) :=
  R.expected_group_strategyproof v C p out outside integrable no_harm

theorem secession_includes_grand_coalition (D : Resources 11 8) (v : Values 11) (S : Participants 11) :
    (∑ i ∈ S, v i) - D.totalCost S ≤ ∑ i ∈ S, D.rule.utility v S i :=
  D.secession_resistance v S S (Finset.Subset.refl _)

#print axioms arbitrary_population_and_memory
#print axioms arbitrary_correlated_law
end CostSharingRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `CostSharingRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected cost-sharing regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Cost-sharing regression audit passed for {checked} declarations."
