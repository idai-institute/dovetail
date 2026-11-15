import Dovetail.Mechanisms.CostSharing.Scenarios
import Dovetail.Protocol.CertificateBuilders

noncomputable section
namespace Dovetail.Examples.SharedInfrastructure
open scoped BigOperators
open Mechanisms.CostSharing
open Mechanisms.CostSharing.Scenarios
open Verification

def setup := infrastructure.rule.setup 10

def extra : List (Requirement setup.model) := [
  ⟨"algorithm/affordable-within-n-passes", ∀ n (R : Rule n) v, R.Affordable v (R.choose v)⟩,
  ⟨"algorithm/greatest-affordable-set", ∀ n (R : Rule n) v T, R.Affordable v T → T ⊆ R.choose v⟩,
  ⟨"coalitions/strong-deterministic-Pareto-resistance", ∀ n (R : Rule n) v r (C : Set (Fin n)),
    (∀ i, i ∉ C → r i = v i) →
    (∀ i ∈ C, R.utility v (R.choose v) i ≤ R.utility v (R.choose r) i) →
    ∀ i ∈ C, R.utility v (R.choose r) i = R.utility v (R.choose v) i⟩,
  ⟨"coalitions/correlated-report-lotteries", ∀ n (R : Rule n) bound,
    (R.mechanism bound).ExpectedReportCoalitionResistance⟩,
  ⟨"coalitions/actual-arbitrary-memory-expected-payoffs", ∀ n (R : Rule n) bound,
    (R.setup bound).ExpectedCoalitionResistance⟩,
  ⟨"coalitions/served-members-with-side-transfers", ∀ n (R : Rule n) bound,
    R.ServedCoalitionResistance bound⟩,
  ⟨"resources/cross-monotone-prices", ∀ n m (D : Resources n m) S T, S ⊆ T →
    ∀ i ∈ S, D.share T i ≤ D.share S i⟩,
  ⟨"funding/exact-resource-cost-recovery", ∀ n m (D : Resources n m) S,
    (∑ i, D.rule.payment S i) = D.totalCost S⟩,
  ⟨"coalitions/secession-with-internal-transfers", ∀ n m (D : Resources n m) v S T, T ⊆ S →
    (∑ i ∈ T, v i) - D.totalCost T ≤ ∑ i ∈ T, D.rule.utility v S i⟩,
  ⟨"participation/individual-rationality", (infrastructure.rule.mechanism 10).IndividuallyRational⟩,
  ⟨"participation/explicit-opt-out", ∀ n (R : Rule n) bound (r : Submitted n bound) i,
    r i = none → i ∉ R.choose (reported r)⟩,
  ⟨"payments/funded-nonnegative-charges", ∀ n (R : Rule n) bound (r : Submitted n bound) i,
    0 ≤ R.payment (R.choose (reported r)) i ∧ R.payment (R.choose (reported r)) i ≤ bound⟩,
  ⟨"funding/refunds-plus-cost-equals-escrow", ∀ r : Submitted 4 10,
    (∑ i, ((10 : ℚ) - infrastructure.rule.payment (infrastructure.rule.choose (reported r)) i)) +
      infrastructure.totalCost (infrastructure.rule.choose (reported r)) = 40⟩,
  ⟨"participation/monotone-admission", ∀ n (R : Rule n) v w,
    (∀ i, v i ≤ w i) → R.choose v ⊆ R.choose w⟩,
  ⟨"participation/standalone-affordability-suffices", ∀ n (R : Rule n) v i,
    R.share {i} i ≤ v i → i ∈ R.choose v⟩,
  ⟨"execution/actual-infrastructure-programs", (Protocol.Processes.run
    (infrastructure.rule.mechanism 10).arena values (infrastructure.rule.mechanism 10).process
    (infrastructure.rule.mechanism 10).service (infrastructure.rule.mechanism 10).activation 2).map
      (fun w => (infrastructure.rule.mechanism 10).outcome (History.current w.1)) = PMF.pure (some served)⟩,
  ⟨"trace/overlapping-resource-settlement", served = {0, 1, 2} ∧
    (fun i => infrastructure.rule.payment served i) = ![3, 6, 3, 0] ∧
    infrastructure.totalCost served = 12 ∧
    (fun i => infrastructure.rule.utility (valueProfile values) served i) = ![4, 0, 2, 0]⟩,
  ⟨"boundary/side-payments-enable-collusion", subscriptionTruth = {0} ∧ subscriptionAttack = Finset.univ ∧
    subsidizedReports 1 = subscriptionValues 1 ∧ (∑ i, transfers i) = 0 ∧
    subscription.rule.utility subscriptionValues subscriptionAttack 2 < 0 ∧
    (∀ i ∈ ({0, 2} : Participants 3), subscription.rule.utility subscriptionValues subscriptionTruth i <
      subscription.rule.utility subscriptionValues subscriptionAttack i + transfers i)⟩,
  ⟨"boundary/welfare-loss", subscription.rule.choose lowValues = ∅ ∧
    welfare lowValues (subscription.rule.choose lowValues) = 0 ∧ welfare lowValues {0, 1} = 1⟩,
  ⟨"boundary/malicious-withdrawal", afterWithdrawal = {0} ∧
    infrastructure.rule.utility (valueProfile values) served 1 = 0 ∧
    infrastructure.rule.utility (valueProfile values) afterWithdrawal 1 = 0 ∧
    infrastructure.rule.utility (valueProfile values) afterWithdrawal 0 <
      infrastructure.rule.utility (valueProfile values) served 0⟩,
  ⟨"mutation/one-pass-settlement-is-not-truthful", onePass subscriptionValues = {0, 1} ∧
    subscription.rule.utility subscriptionValues (onePass subscriptionValues) 1 = -1 ∧
    subscription.rule.utility subscriptionValues (onePass (Function.update subscriptionValues 1 (-1))) 1 = 0⟩,
  ⟨"boundary/ex-ante-type-insurance", insuranceHonest 0 = 1 ∧ insuranceHonest 1 = 1 ∧
    insuranceAttack 0 = 2 ∧ insuranceAttack 1 = 2⟩]

abbrev bundle : Bundle 4 := setup.privateBundle extra (by decide)

theorem certificate : Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ => Rule.choose_affordable
  · exact fun _ => Rule.greatest
  · exact fun _ => Rule.group_strategyproof
  · exact fun _ => Rule.expected_report_coalitions
  · exact fun _ => Rule.arbitrary_memory_coalitions
  · exact fun _ => Rule.served_coalition_resistance
  · exact fun _ _ => Resources.share_cross
  · exact fun _ _ => Resources.payment_balance
  · exact fun _ _ => Resources.secession_resistance
  · exact infrastructure.rule.participation 10
  · exact fun _ R _ => R.abstention_excluded
  · exact fun _ R _ => R.payment_bounded
  · intro r
    rw [← infrastructure.payment_balance]
    calc
      _ = (4 : ℚ) * 10 := infrastructure.rule.escrow_accounting_identity r
      _ = 40 := by norm_num
  · exact fun _ => Rule.choose_mono
  · exact fun _ => Rule.standalone_admission
  · exact actual_participant_execution
  · exact infrastructure_settlement
  · exact side_payment_attack
  · exact welfare_loss
  · exact withdrawal_sabotage
  · exact premature_settlement_breaks_incentives
  · exact ex_ante_insurance_boundary

end Dovetail.Examples.SharedInfrastructure
