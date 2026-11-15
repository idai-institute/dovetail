import Dovetail.Examples.Assurance

/-! Witness for FOURTH_ORDER_META_AUDIT_2026-10-12.md.
THIRD_ORDER T1 argues that Assurance's outcome over-approximation soundly
implies resistance for feasible coalition attacks, given payoff coverage. The
repository states no such coverage. This file discharges it for pure
coalition deviations, using the existing execution bridge
`payoff_matches_execution`. Randomized arena attacks remain outside this check.
Audit artifact only: excluded from production imports and proof counts. -/
noncomputable section
namespace DovetailFourthOrderAudit
open Dovetail Dovetail.Examples.Assurance
open scoped BigOperators

/-- A coalition may change exactly its members' choices; others keep `σ`. -/
def override (σ τ : Choices) (C : Finset Player) : Choices :=
  fun j => if j ∈ C then τ j else σ j

/-- The precise pure-deviation model, with payoffs from the actual game. -/
def productCoalitions : CoalitionModel game where
  Deviation _ := Choices
  payoff σ C τ i := game.payoff (override σ τ C) i

theorem outcomePayoff_pure (s : State) (i : Player) :
    outcomePayoff (PMF.pure s) i = terminalUtility s i := by
  unfold outcomePayoff
  rw [Finset.sum_eq_single s]
  · simp [PMF.pure_apply]
  · intro other _ different
    simp [PMF.pure_apply, different]
  · simp

/-- Coverage: every pure coalition deviation is matched, with equal payoff, by
the point law on its actually executed terminal state. -/
theorem product_covered (σ : Choices) (C : Finset Player) (τ : Choices) :
    ∃ p : PMF State, ∀ i ∈ C,
      productCoalitions.payoff σ C τ i ≤ outcomeCoalitions.payoff σ C p i := by
  refine ⟨PMF.pure (pureRun (override σ τ C) 4), fun i _ => ?_⟩
  change game.payoff (override σ τ C) i ≤ outcomePayoff _ i
  rw [outcomePayoff_pure, payoff_matches_execution]

/-- Hence the existing over-approximate theorem yields resistance for the
precise pure-coalition model, by the transfer argument of THIRD_ORDER T1. -/
theorem product_no_member_gain (k : ℕ) : productCoalitions.NoMemberGain k allJoin := by
  intro C size τ i member
  obtain ⟨p, bound⟩ := product_covered allJoin C τ
  exact (bound i member).trans (randomized_no_member_gain k C size p i member)

end DovetailFourthOrderAudit

open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailFourthOrderAudit && !info.isUnsafe then
      let (_, nextState) := ((CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected fourth-order audit axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Fourth-order audit witness axiom audit passed for {checked} declarations."
