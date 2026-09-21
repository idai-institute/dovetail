import Dovetail.Mechanisms.FragmentFunding.Lotteries
import Dovetail.Mechanisms.CostSharing.Protocol

/-! Connection to actual sealed-service executions. Identities control messages;
utilities belong to real owners and count the complete workload only once.
The public alias population is registered before sealed admission. -/
noncomputable section
namespace Dovetail.Mechanisms.FragmentFunding
open scoped BigOperators
open CostSharing
variable {n m k bound : ℕ} {D : Resources n m}

namespace Aliases
variable (A : Aliases D k)

structure HonestRegistration (C : Set (Fin n)) : Prop where
  present : ∀ i, i ∉ C → ∃ a, A.owner a = i
  unique : ∀ a b, A.owner a ∉ C → A.owner b = A.owner a → b = a
  whole : ∀ a, A.owner a ∉ C → A.needs a = D.needs (A.owner a)

abbrev mechanism (bound : ℕ) := (rule A.resources).mechanism bound

def identityValues (v : Fin n → Bid bound) : Fin k → Bid bound := fun a => v (A.owner a)

def payoffBound (v : Values n) (i : Fin n) : ℝ :=
  ∑ T : Participants k, |(A.utility v T i : ℝ)|

theorem payoff_bounded (v : Values n) (T : Participants k) (i : Fin n) :
    |(A.utility v T i : ℝ)| ≤ A.payoffBound v i := by
  unfold payoffBound
  exact Finset.single_le_sum (fun U _ => abs_nonneg (A.utility v U i : ℝ)) (Finset.mem_univ T)

def terminalPayoff (v : Values n) (s : (A.mechanism bound).State) (i : Fin n) : ℝ :=
  ((A.mechanism bound).outcome s).elim 0 (fun T => (A.utility v T i : ℝ))

theorem terminal_bounded (v : Values n) (s : (A.mechanism bound).State) (i : Fin n) :
    |A.terminalPayoff v s i| ≤ A.payoffBound v i := by
  unfold terminalPayoff
  cases (A.mechanism bound).outcome s with
  | none => simpa only [Option.elim_none, abs_zero] using
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ A.payoffBound v i)
  | some T => exact A.payoff_bounded v T i

def attackLaw (v : Fin n → Bid bound) (C : Set (Fin n)) {Memory : Type}
    (attack : (A.mechanism bound).arena.CoalitionPolicy {a | A.owner a ∈ C} Memory) :=
  (A.mechanism bound).arena.runCoalition (A.identityValues v) (A.mechanism bound).honest
    (A.mechanism bound).service attack (fun _ => true) (fun _ => .silence) 2

def attackPayoff (v : Fin n → Bid bound) (C : Set (Fin n)) {Memory : Type}
    (attack : (A.mechanism bound).arena.CoalitionPolicy {a | A.owner a ∈ C} Memory) (i : Fin n) : ℝ :=
  Probability.expectation (A.attackLaw v C attack)
    (fun w => A.terminalPayoff (valueProfile v) (History.current w.1) i)
    (Probability.bounded_summable _ _ (A.payoffBound (valueProfile v) i)
      (fun w => A.terminal_bounded _ (History.current w.1) i))

/-- Actual controller histories settle and preserve every outsider's funded bid. -/
theorem execution_settled (v : Fin n → Bid bound) (C : Set (Fin n)) {Memory : Type}
    (attack : (A.mechanism bound).arena.CoalitionPolicy {a | A.owner a ∈ C} Memory)
    (w : (A.mechanism bound).arena.CoalitionWorld Memory) (possible : w ∈ (A.attackLaw v C attack).support) :
    (A.mechanism bound).outcome (History.current w.1) =
      some ((rule A.resources).choose (reported (History.current w.1).reports)) ∧
    (∀ a, A.owner a ∉ C → (History.current w.1).reports a = some (v (A.owner a))) := by
  obtain ⟨closed, admitted⟩ := (A.mechanism bound).coalition_settled (A.identityValues v) attack w possible
  constructor
  · simp only [Sealed.outcome, closed, ↓reduceIte]
    rfl
  · intro a outside
    exact admitted a outside

/-- Coalitions pool alias observations and arbitrary retained memory. Their
physical owner payoffs are computed from the ACTUAL terminal outcome. -/
theorem arbitrary_memory_false_name (v : Fin n → Bid bound) (C : Set (Fin n))
    (registration : A.HonestRegistration C) (Memory : Type)
    (attack : (A.mechanism bound).arena.CoalitionPolicy {a | A.owner a ∈ C} Memory) :
    ¬ ((∀ i ∈ C, ((rule D).utility (valueProfile v) ((rule D).choose (valueProfile v)) i : ℝ) ≤
        A.attackPayoff v C attack i) ∧
      ∃ i ∈ C, ((rule D).utility (valueProfile v) ((rule D).choose (valueProfile v)) i : ℝ) <
        A.attackPayoff v C attack i) := by
  intro ⟨no_harm, i, member, gain⟩
  let p := A.attackLaw v C attack
  let bids := fun w : (A.mechanism bound).arena.CoalitionWorld Memory => reported (History.current w.1).reports
  have integrable : ∀ j, Summable (fun w => (p w).toReal *
      (A.utility (valueProfile v) ((rule A.resources).choose (bids w)) j : ℝ)) :=
    fun j => Probability.bounded_summable _ _ (A.payoffBound (valueProfile v) j)
      (fun w => A.payoff_bounded _ _ j)
  have honest : ∀ w ∈ p.support, A.HonestOutside (valueProfile v) (bids w) C := by
    intro w possible
    refine ⟨registration.present, registration.unique, registration.whole, ?_⟩
    intro a outside
    have admitted := (A.execution_settled v C attack w possible).2 a outside
    simp only [bids, reported, admitted, Option.elim_some, valueProfile]
  have equality : ∀ j, A.attackPayoff v C attack j = Probability.expectation p
      (fun w => (A.utility (valueProfile v) ((rule A.resources).choose (bids w)) j : ℝ)) (integrable j) := by
    intro j
    unfold attackPayoff Probability.expectation
    apply tsum_congr
    intro w
    by_cases zero : p w = 0
    · change (p w).toReal * _ = (p w).toReal * _
      simp [zero]
    · have possible := (PMF.mem_support_iff p w).mpr zero
      have settled := (A.execution_settled v C attack w possible).1
      change (p w).toReal * A.terminalPayoff (valueProfile v) (History.current w.1) j = _
      simp only [terminalPayoff, settled, Option.elim_some]
      rfl
  have same := expected_false_name (valueProfile v) C p (fun _ => k) (fun _ => A) bids honest
    integrable (by intro j hj; rw [← equality]; exact no_harm j hj) i member
  rw [← equality] at same
  exact (ne_of_gt gain) same

end Aliases
end Dovetail.Mechanisms.FragmentFunding
