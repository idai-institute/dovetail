import Dovetail.Mechanisms.FragmentFunding.Protocol

namespace Dovetail.Mechanisms.FragmentFunding.Scenarios
open scoped BigOperators
open CostSharing
set_option maxRecDepth 4096

def workload : Resources 3 2 where
  needs := ![![true, true], ![true, false], ![false, true]]
  cost := fun _ => 12
  nonnegative := by intro r; norm_num

def values : Fin 3 → Bid 20 := ![18, 7, 7]

def splitWorkload : Aliases workload 4 where
  owner := ![1, 2, 0, 0]
  needs := ![![true, false], ![false, true], ![true, false], ![false, true]]
  fragment := by decide

def splitValues : Fin 4 → Bid 20 := ![7, 7, 9, 9]
def splitBids : Values 4 := valueProfile splitValues
def truth := (rule workload).choose (valueProfile values)
def splitServed := (rule splitWorkload.resources).choose splitBids

theorem split_registration : splitWorkload.HonestRegistration ({0} : Set (Fin 3)) := by
  constructor <;> decide

theorem fragmented_delivery : truth = Finset.univ ∧ splitServed = Finset.univ ∧
    (fun i => splitWorkload.charge splitServed i) = ![12, 6, 6] ∧
    (fun i => splitWorkload.utility (valueProfile values) splitServed i) = ![6, 1, 1] ∧
    splitWorkload.resources.totalCost splitServed = 24 := by decide +kernel

def partialBids : Values 4 := ![7, 7, 0, 9]
def partialServed := (rule splitWorkload.resources).choose partialBids

theorem incomplete_delivery_is_a_loss : partialServed = {1, 3} ∧
    0 ∉ splitWorkload.completed partialServed ∧ splitWorkload.charge partialServed 0 = 6 ∧
    splitWorkload.utility (valueProfile values) partialServed 0 = -6 := by decide +kernel

theorem actual_dsl_settlement :
    (Protocol.Processes.run (splitWorkload.mechanism 20).arena splitValues
      (splitWorkload.mechanism 20).process (splitWorkload.mechanism 20).service
      (splitWorkload.mechanism 20).activation 2).map
      (fun w => (splitWorkload.mechanism 20).outcome (History.current w.1)) =
      PMF.pure (some splitServed) := by
  have law := congrArg (fun p => p.map (splitWorkload.mechanism 20).outcome)
    ((splitWorkload.mechanism 20).process_law splitValues)
  simp only [PMF.map_comp, PMF.pure_map, Function.comp_def] at law
  rw [law]
  rfl

def club : Resources 3 1 where
  needs := fun _ _ => true
  cost := fun _ => 12
  nonnegative := by intro r; norm_num
def clubValues : Values 3 := ![12, 3, 3]
def clones : Aliases club 4 where
  owner := ![1, 2, 0, 0]
  needs := fun _ _ => true
  fragment := by decide
def cloneBids : Values 4 := ![3, 3, 12, 12]

/-- Ordinary equal splitting fails even without changed resource demands. -/
theorem equal_splitting_sybil_attack :
    club.rule.choose clubValues = {0} ∧
    club.rule.payment (club.rule.choose clubValues) 0 = 12 ∧
    clones.resources.rule.choose cloneBids = Finset.univ ∧
    (∑ a ∈ clones.owned (clones.resources.rule.choose cloneBids) 0,
      clones.resources.rule.payment (clones.resources.rule.choose cloneBids) a) = 6 := by decide +kernel

theorem capped_clones_no_gain :
    (rule club).choose clubValues = {0} ∧
    (rule clones.resources).choose cloneBids = {2, 3} ∧
    clones.charge ((rule clones.resources).choose cloneBids) 0 = 12 ∧
    clones.utility clubValues ((rule clones.resources).choose cloneBids) 0 = 0 := by decide +kernel

def unrestrictedTruth : Resources 3 3 where
  needs := ![![true, false, true], ![true, true, true], ![false, false, true]]
  cost := fun _ => 1
  nonnegative := by intro r; norm_num
def unrestrictedValues : Values 3 := ![9/4, 3/2, 0]
def extraResources : Resources 4 3 where
  needs := ![![true, true, true], ![false, false, true], ![true, true, false], ![false, false, true]]
  cost := fun _ => 1
  nonnegative := by intro r; norm_num
def extraBids : Values 4 := ![3/2, 0, 9/4, 7/4]
def extraServed := (rule extraResources).choose extraBids

/-- Buying B, which was not in the true AC workload, subsidizes an outsider.
This raw service instance is deliberately NOT a valid Aliases registration. -/
theorem invented_demands_break_resistance :
    (rule unrestrictedTruth).choose unrestrictedValues = {0} ∧
    (rule unrestrictedTruth).utility unrestrictedValues {0} 0 = 1/4 ∧
    extraServed = {0, 2, 3} ∧ extraResources.needs 2 1 = true ∧
    unrestrictedTruth.needs 0 1 = false ∧
    (9/4 : ℚ) - ((rule extraResources).payment extraServed 2 +
      (rule extraResources).payment extraServed 3) = 3/4 := by decide +kernel

def briberyResources : Resources 3 3 where
  needs := ![![true, false, true], ![true, true, true], ![false, true, false]]
  cost := fun _ => 1
  nonnegative := by intro r; norm_num
def briberyBids : Values 3 := ![9/4, 3/2, 1]
def bribes : Fin 3 → ℚ := ![-3/4, 0, 3/4]

theorem side_transfers_break_resistance :
    (rule briberyResources).choose unrestrictedValues = {0} ∧
    (rule briberyResources).choose briberyBids = Finset.univ ∧
    (∑ i, bribes i) = 0 ∧
    (∀ i ∈ ({0, 2} : Participants 3),
      (rule briberyResources).utility unrestrictedValues {0} i <
      (rule briberyResources).utility unrestrictedValues Finset.univ i + bribes i) := by decide +kernel

theorem surplus_is_possible :
    club.totalCost Finset.univ = 12 ∧
    (∑ i, (rule club).payment Finset.univ i) = 18 := by decide +kernel

end Dovetail.Mechanisms.FragmentFunding.Scenarios
