import Dovetail.Mechanisms.FragmentFunding.Scenarios
import Dovetail.Protocol.CertificateBuilders

noncomputable section
namespace Dovetail.Examples.FragmentFunding
open scoped BigOperators
open Mechanisms.CostSharing Mechanisms.FragmentFunding
open Mechanisms.FragmentFunding.Scenarios
open Verification

/-- The baseline economic game has three real owners. The additional theorems
quantify independently over arbitrary owner and alias populations. -/
def setup : ((rule workload).mechanism 20).Setup :=
  { (rule workload).setup 20 with
    substrate := "Baseline: fixed public complementary workloads and nonnegative resource costs, private values, sealed funded admission and atomic enabled settlement. Additional owner-payoff theorems allow arbitrary aliases and workload fragments, require unchanged truthful outsiders and exclude invented demands, side transfers and resale. Ownership is specification data, not an algorithm input. No cryptographic or physical realization is claimed." }

def RandomizedResistance : Prop := ∀ n m (D : Resources n m) (X : Type)
    (v : Values n) (C : Set (Fin n)) (p : PMF X) (count : X → ℕ)
    (A : ∀ x, Aliases D (count x)) (bids : ∀ x, Values (count x)),
    (∀ x ∈ p.support, (A x).HonestOutside v (bids x) C) →
    ∀ (integrable : ∀ i, Summable (fun x => (p x).toReal *
      ((A x).utility v ((rule (A x).resources).choose (bids x)) i : ℝ))),
    (∀ i ∈ C, ((rule D).utility v ((rule D).choose v) i : ℝ) ≤
      Probability.expectation p
        (fun x => ((A x).utility v ((rule (A x).resources).choose (bids x)) i : ℝ)) (integrable i)) →
    ∀ i ∈ C, Probability.expectation p
      (fun x => ((A x).utility v ((rule (A x).resources).choose (bids x)) i : ℝ)) (integrable i) =
      ((rule D).utility v ((rule D).choose v) i : ℝ)

def ControllerResistance : Prop := ∀ n m k bound (D : Resources n m) (A : Aliases D k)
    (v : Fin n → Bid bound) (C : Set (Fin n)), A.HonestRegistration C → ∀ (Memory : Type)
    (attack : (A.mechanism bound).arena.CoalitionPolicy {a | A.owner a ∈ C} Memory),
    ¬ ((∀ i ∈ C, ((rule D).utility (valueProfile v) ((rule D).choose (valueProfile v)) i : ℝ) ≤
        A.attackPayoff v C attack i) ∧
      ∃ i ∈ C, ((rule D).utility (valueProfile v) ((rule D).choose (valueProfile v)) i : ℝ) <
        A.attackPayoff v C attack i)

def extra : List (Requirement setup.model) := [
  ⟨"algorithm/affordable-within-population-passes", ∀ n m (D : Resources n m) v,
    (rule D).Affordable v ((rule D).choose v)⟩,
  ⟨"algorithm/greatest-affordable-set", ∀ n m (D : Resources n m) v T,
    (rule D).Affordable v T → T ⊆ (rule D).choose v⟩,
  ⟨"funding/no-deficit", ∀ n m (D : Resources n m) S,
    D.totalCost S ≤ ∑ i, (rule D).payment S i⟩,
  ⟨"participation/individual-rationality", ∀ n m (D : Resources n m) v i,
    0 ≤ (rule D).utility v ((rule D).choose v) i⟩,
  ⟨"payments/escrow-bounded", ∀ n m (D : Resources n m) bound (r : Submitted n bound) i,
    0 ≤ (rule D).payment ((rule D).choose (reported r)) i ∧
    (rule D).payment ((rule D).choose (reported r)) i ≤ bound⟩,
  ⟨"payments/refunds-plus-revenue-equals-escrow", ∀ n m (D : Resources n m) bound (r : Submitted n bound),
    (∑ i, ((bound : ℚ) - (rule D).payment ((rule D).choose (reported r)) i)) +
    (∑ i, (rule D).payment ((rule D).choose (reported r)) i) = n * bound⟩,
  ⟨"aliases/deterministic-coalition-resistance", ∀ n m k (D : Resources n m) (A : Aliases D k) v bids C,
    A.HonestOutside v bids C →
    (∀ i ∈ C, (rule D).utility v ((rule D).choose v) i ≤
      A.utility v ((rule A.resources).choose bids) i) →
    ∀ i ∈ C, A.utility v ((rule A.resources).choose bids) i =
      (rule D).utility v ((rule D).choose v) i⟩,
  ⟨"aliases/random-populations-and-correlated-attacks", RandomizedResistance⟩,
  ⟨"aliases/actual-arbitrary-memory-owner-payoffs", ControllerResistance⟩,
  ⟨"execution/fragmented-DSL-settlement", (Protocol.Processes.run
    (splitWorkload.mechanism 20).arena splitValues (splitWorkload.mechanism 20).process
    (splitWorkload.mechanism 20).service (splitWorkload.mechanism 20).activation 2).map
      (fun w => (splitWorkload.mechanism 20).outcome (History.current w.1)) = PMF.pure (some splitServed)⟩,
  ⟨"trace/complete-workload-counted-once", truth = Finset.univ ∧ splitServed = Finset.univ ∧
    (fun i => splitWorkload.charge splitServed i) = ![12, 6, 6] ∧
    (fun i => splitWorkload.utility (valueProfile values) splitServed i) = ![6, 1, 1] ∧
    splitWorkload.resources.totalCost splitServed = 24⟩,
  ⟨"trace/incomplete-paid-fragments-lose-value", partialServed = {1, 3} ∧
    0 ∉ splitWorkload.completed partialServed ∧ splitWorkload.charge partialServed 0 = 6 ∧
    splitWorkload.utility (valueProfile values) partialServed 0 = -6⟩,
  ⟨"mutation/equal-splitting-allows-cloning", club.rule.choose clubValues = {0} ∧
    club.rule.payment (club.rule.choose clubValues) 0 = 12 ∧
    clones.resources.rule.choose cloneBids = Finset.univ ∧
    (∑ a ∈ clones.owned (clones.resources.rule.choose cloneBids) 0,
      clones.resources.rule.payment (clones.resources.rule.choose cloneBids) a) = 6⟩,
  ⟨"trace/half-cost-floor-blocks-cloning", (rule club).choose clubValues = {0} ∧
    (rule clones.resources).choose cloneBids = {2, 3} ∧
    clones.charge ((rule clones.resources).choose cloneBids) 0 = 12 ∧
    clones.utility clubValues ((rule clones.resources).choose cloneBids) 0 = 0⟩,
  ⟨"boundary/invented-demands-enable-gain", (rule unrestrictedTruth).choose unrestrictedValues = {0} ∧
    (rule unrestrictedTruth).utility unrestrictedValues {0} 0 = 1/4 ∧
    extraServed = {0, 2, 3} ∧ extraResources.needs 2 1 = true ∧
    unrestrictedTruth.needs 0 1 = false ∧
    (9/4 : ℚ) - ((rule extraResources).payment extraServed 2 +
      (rule extraResources).payment extraServed 3) = 3/4⟩,
  ⟨"boundary/side-transfers-enable-gain", (rule briberyResources).choose unrestrictedValues = {0} ∧
    (rule briberyResources).choose briberyBids = Finset.univ ∧ (∑ i, bribes i) = 0 ∧
    (∀ i ∈ ({0, 2} : Participants 3), (rule briberyResources).utility unrestrictedValues {0} i <
      (rule briberyResources).utility unrestrictedValues Finset.univ i + bribes i)⟩,
  ⟨"boundary/surplus-revenue", club.totalCost Finset.univ = 12 ∧
    (∑ i, (rule club).payment Finset.univ i) = 18⟩]

abbrev bundle : Bundle 3 := setup.privateBundle extra (by decide)

theorem certificate : Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ D => (rule D).choose_affordable
  · exact fun _ _ D => (rule D).greatest
  · exact fun _ _ => payment_no_deficit
  · exact fun _ _ D => (rule D).individually_rational
  · exact fun _ _ D _ => (rule D).payment_bounded
  · exact fun _ _ D _ => (rule D).escrow_accounting_identity
  · exact fun _ _ _ _ => Aliases.group_false_name
  · exact fun _ _ _ _ => expected_false_name
  · exact fun _ _ _ _ _ => Aliases.arbitrary_memory_false_name
  · exact actual_dsl_settlement
  · exact fragmented_delivery
  · exact incomplete_delivery_is_a_loss
  · exact equal_splitting_sybil_attack
  · exact capped_clones_no_gain
  · exact invented_demands_break_resistance
  · exact side_transfers_break_resistance
  · exact surplus_is_possible

end Dovetail.Examples.FragmentFunding
