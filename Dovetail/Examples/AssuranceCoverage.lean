import Dovetail.Examples.Assurance
import Dovetail.CoalitionCoverage
import Dovetail.Controllers
import Dovetail.BoundedUtility

/-! Actual coalition executions covered by Assurance's outcome upper bound.
Pure deviations retain the coalition's capabilities. Randomized policies use
the full runCoalition law, including arbitrary retained attacker memory. -/
noncomputable section
namespace Dovetail.Examples.Assurance
open scoped BigOperators
open scoped Classical

theorem outcomePayoff_pure (s : State) (i : Player) :
    outcomePayoff (PMF.pure s) i = terminalUtility s i := by
  unfold outcomePayoff
  rw [Finset.sum_eq_single s]
  · simp [PMF.pure_apply]
  · intro other _ different; simp [PMF.pure_apply, different]
  · simp

theorem product_faithful : outcomeCoalitions.FaithfullyRepresents (CoalitionModel.product game) := by
  intro σ C τ
  refine ⟨PMF.pure (pureRun (fun j => if j ∈ C then τ j else σ j) 4), fun i _ => ?_⟩
  change game.payoff _ i = outcomePayoff _ i
  rw [outcomePayoff_pure, payoff_matches_execution]
  apply congrArg (fun choices : Choices => terminalUtility (pureRun choices 4) i)
  funext j
  by_cases h : j ∈ C <;> simp [h]

theorem product_no_member_gain (k : ℕ) : (CoalitionModel.product game).NoMemberGain k allJoin :=
  product_faithful.covers.noMemberGain (randomized_no_member_gain k)

/-- A coalition missing any player cannot turn universal decline into funding. -/
theorem proper_coalition_cannot_fund (C : Finset Player) (missing : ∃ j, j ∉ C) (τ : Choices) :
    ¬ Success (fun j => if j ∈ C then τ j else allDecline j) := by
  obtain ⟨j, hj⟩ := missing
  intro h
  have := h j
  simp [hj, allDecline] at this

theorem full_coalition_can_fund :
    Success (fun j : Player => if j ∈ (Finset.univ : Finset Player) then allJoin j else allDecline j) := by
  simp [Success, allJoin]

theorem terminal_utility_abs (s : State) (i : Player) : |terminalUtility s i| ≤ 10 := by
  cases s with
  | «open» k => simp only [terminalUtility, wallets]; split_ifs <;> norm_num
  | aborted => norm_num [terminalUtility]
  | funded => norm_num [terminalUtility]

/-- The payoff is the expectation on this exact execution, not an unrelated
outcome distribution. Bounded terminal utility discharges integrability for
every memory type, even infinite ones. -/
def attackPayoff {C : Set Player} {Memory : Type} (θ : arena.Types)
    (σ : Choices) (η : arena.Environment) (attack : arena.CoalitionPolicy C Memory)
    (active : arena.Hist → Bool) (idle : (i : C) → arena.Action i.val) (time : ℕ) (i : Player) : ℝ :=
  arena.coalitionPayoff θ (pureProfile σ) η attack active idle time
    (fun h => terminalUtility (History.current h) i)
    (Probability.bounded_summable _ _ 10 (fun w => terminal_utility_abs _ i))

theorem attackPayoff_bounded {C : Set Player} {Memory : Type} (θ : arena.Types)
    (σ : Choices) (η : arena.Environment) (attack : arena.CoalitionPolicy C Memory)
    (active : arena.Hist → Bool) (idle : (i : C) → arena.Action i.val) (time : ℕ) (i : Player) :
    attackPayoff θ σ η attack active idle time i ≤ 6 := by
  unfold attackPayoff Arena.coalitionPayoff
  apply Probability.expectation_upper
  exact fun _ _ => terminal_utility_bounded _ i

def executionCoalitions (Memory : Type) (θ : arena.Types) (η : arena.Environment)
    (active : arena.Hist → Bool) (time : ℕ) : CoalitionModel game where
  Deviation C := arena.CoalitionPolicy (↑C : Set Player) Memory
  payoff σ C attack i := attackPayoff θ σ η attack active (fun _ => false) time i

/-- The funded point distribution upper-bounds every actual attack. Equality is
not claimed: the representative need not itself be feasible for that coalition. -/
theorem execution_covered (Memory : Type) (θ : arena.Types) (η : arena.Environment)
    (active : arena.Hist → Bool) (time : ℕ) :
    outcomeCoalitions.Covers (executionCoalitions Memory θ η active time) := by
  intro σ C attack
  refine ⟨PMF.pure .funded, fun i _ => ?_⟩
  change attackPayoff _ _ _ _ _ _ _ _ ≤ outcomePayoff _ _
  rw [outcomePayoff_pure]
  have h := attackPayoff_bounded θ σ η attack active (fun _ => false) time i
  norm_num [terminalUtility, wallets]
  exact h

theorem execution_no_member_gain (Memory : Type) (θ : arena.Types) (η : arena.Environment)
    (active : arena.Hist → Bool) (time k : ℕ) :
    (executionCoalitions Memory θ η active time).NoMemberGain k allJoin :=
  (execution_covered Memory θ η active time).noMemberGain (randomized_no_member_gain k)
end Dovetail.Examples.Assurance
