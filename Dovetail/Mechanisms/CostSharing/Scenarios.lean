import Dovetail.Mechanisms.CostSharing.Protocol

/-! Positive shared-resource execution and checked limits: side payments,
efficiency, malicious withdrawal, and an incorrectly truncated elimination loop. -/
namespace Dovetail.Mechanisms.CostSharing.Scenarios
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def infrastructure : Resources 4 2 where
  needs := ![![true, false], ![true, true], ![false, true], ![true, false]]
  cost := fun _ => 6
  nonnegative := by intro r; norm_num

def values : Fin 4 → Bid 10 := ![7, 6, 5, 1]
def reports : Submitted 4 10 := fun i => some (values i)
def served := infrastructure.rule.choose (reported reports)

theorem infrastructure_settlement : served = {0, 1, 2} ∧
    (fun i => infrastructure.rule.payment served i) = ![3, 6, 3, 0] ∧
    infrastructure.totalCost served = 12 ∧
    (fun i => infrastructure.rule.utility (valueProfile values) served i) = ![4, 0, 2, 0] := by
  decide +kernel

theorem actual_participant_execution :
    (Protocol.Processes.run (infrastructure.rule.mechanism 10).arena values
      (infrastructure.rule.mechanism 10).process (infrastructure.rule.mechanism 10).service
      (infrastructure.rule.mechanism 10).activation 2).map
        (fun w => (infrastructure.rule.mechanism 10).outcome (History.current w.1)) = PMF.pure (some served) := by
  have law := congrArg (fun p => p.map (infrastructure.rule.mechanism 10).outcome)
    ((infrastructure.rule.mechanism 10).process_law values)
  simp only [PMF.map_comp, PMF.pure_map, Function.comp_def] at law
  rw [law]
  rfl

def withdrawal : Submitted 4 10 := Function.update reports 1 none
def afterWithdrawal := infrastructure.rule.choose (reported withdrawal)

/-- The withdrawing member had zero utility already; it can harm others without
improving its own utility. Coalition resistance is not Byzantine availability. -/
theorem withdrawal_sabotage : afterWithdrawal = {0} ∧
    infrastructure.rule.utility (valueProfile values) served 1 = 0 ∧
    infrastructure.rule.utility (valueProfile values) afterWithdrawal 1 = 0 ∧
    infrastructure.rule.utility (valueProfile values) afterWithdrawal 0 <
      infrastructure.rule.utility (valueProfile values) served 0 := by decide +kernel

def subscription : Resources 3 1 where
  needs := fun _ _ => true
  cost := fun _ => 6
  nonnegative := by intro r; norm_num

def subscriptionValues : Values 3 := ![6, 2, 0]
def subsidizedReports : Values 3 := ![6, 2, 6]
def subscriptionTruth := subscription.rule.choose subscriptionValues
def subscriptionAttack := subscription.rule.choose subsidizedReports
def transfers : Fin 3 → ℚ := ![-3, 0, 3]

/-- The liar with value zero loses without a bribe. With a balanced side
transfer both coalition members 0 and 2 strictly benefit. Player 1 stays honest. -/
theorem side_payment_attack : subscriptionTruth = {0} ∧ subscriptionAttack = Finset.univ ∧
    subsidizedReports 1 = subscriptionValues 1 ∧
    (∑ i, transfers i) = 0 ∧
    subscription.rule.utility subscriptionValues subscriptionAttack 2 < 0 ∧
    (∀ i ∈ ({0, 2} : Participants 3),
      subscription.rule.utility subscriptionValues subscriptionTruth i <
        subscription.rule.utility subscriptionValues subscriptionAttack i + transfers i) := by
  decide +kernel

def lowValues : Values 3 := ![5, 2, 0]
def welfare (v : Values 3) (S : Participants 3) : ℚ :=
  (∑ i ∈ S, v i) - subscription.totalCost S

/-- Budget-balanced coalition resistance here sacrifices exact surplus optimality. -/
theorem welfare_loss : subscription.rule.choose lowValues = ∅ ∧
    welfare lowValues (subscription.rule.choose lowValues) = 0 ∧
    welfare lowValues {0, 1} = 1 := by decide +kernel

def onePass (v : Values 3) := subscription.rule.prune v Finset.univ

/-- Stopping after one pass can serve bidders at unaffordable final prices,
breaking participation and even unilateral truthfulness. -/
theorem premature_settlement_breaks_incentives : onePass subscriptionValues = {0, 1} ∧
    subscription.rule.utility subscriptionValues (onePass subscriptionValues) 1 = -1 ∧
    subscription.rule.utility subscriptionValues
      (onePass (Function.update subscriptionValues 1 (-1))) 1 = 0 := by decide +kernel

def insuranceA : Values 3 := ![8, 2, 0]
def insuranceB : Values 3 := ![2, 8, 0]
def insuranceReports : Values 3 := ![8, 8, 0]
def insuranceHonest (i : Fin 3) : ℚ :=
  (subscription.rule.utility insuranceA (subscription.rule.choose insuranceA) i +
    subscription.rule.utility insuranceB (subscription.rule.choose insuranceB) i) / 2
def insuranceAttack (i : Fin 3) : ℚ :=
  (subscription.rule.utility insuranceA (subscription.rule.choose insuranceReports) i +
    subscription.rule.utility insuranceB (subscription.rule.choose insuranceReports) i) / 2

/-- Our theorem fixes the true profile before taking expectations over attacks.
An ex-ante agreement to take turns suffering across uncertain types is stronger:
in each state somebody loses, but both members gain before the state is known. -/
theorem ex_ante_insurance_boundary : insuranceHonest 0 = 1 ∧ insuranceHonest 1 = 1 ∧
    insuranceAttack 0 = 2 ∧ insuranceAttack 1 = 2 := by decide +kernel

end Dovetail.Mechanisms.CostSharing.Scenarios
