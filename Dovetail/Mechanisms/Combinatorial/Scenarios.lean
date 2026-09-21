import Dovetail.Mechanisms.Combinatorial.Protocol

namespace Dovetail.Mechanisms.Combinatorial.Scenarios
open scoped BigOperators
open Optimization
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- A coupled CPU/GPU job competes with two jobs needing one resource each. -/
def menu : Menu (Assignment 3 2) := fullMenu 3 2 (fun _ => true)
def demand (items : Finset (Fin 2)) (value : Fin 21) : Bid 2 20 :=
  fun received => if items ⊆ received then value else 0

def trueValues : Fin 3 → Bid 2 20 :=
  ![demand {0, 1} 10, demand {0} 6, demand {1} 6]
def reports : Submitted 3 2 20 := fun i => some (trueValues i)
def result := settle menu reports

theorem optimal_split :
    result.assignment 0 = some 1 ∧ result.assignment 1 = some 2 ∧
      result.payments 0 = 0 ∧ result.payments 1 = 4 ∧ result.payments 2 = 4 := by decide +kernel

theorem welfare_twelve : (∑ i, reported reports i result.assignment) = 12 := by decide +kernel

def colluding : Submitted 3 2 20 :=
  ![some (trueValues 0), some (demand {0} 20), some (demand {1} 20)]

/-- Unilateral DSIC does not imply coalition-proofness: complementary winners
jointly inflate bids, retain their allocations and each strictly reduce payment. -/
theorem coalition_attack :
    (settle menu colluding).assignment = result.assignment ∧
      outcomeUtility trueValues result 1 = 2 ∧ outcomeUtility trueValues result 2 = 2 ∧
      outcomeUtility trueValues (settle menu colluding) 1 = 6 ∧
      outcomeUtility trueValues (settle menu colluding) 2 = 6 := by decide +kernel

def combined : Assignment 3 2 := fun _ => some 0
def split : Assignment 3 2 := ![some 1, some 2]

/-- Greedily prioritize the single highest submitted job, then fill leftover
resources. The two smaller jobs are disjoint, so they fit together. -/
def greedy (r : Submitted 3 2 20) : Assignment 3 2 :=
  if reported r 1 split ≤ reported r 0 combined ∧ reported r 2 split ≤ reported r 0 combined
    then combined else split

def greedyCharge (r : Submitted 3 2 20) (i : Fin 3) : ℚ :=
  Groves.other (fun _ => 0) (reported r) i (menu.maximize (Groves.other (fun _ => 0) (reported r) i)) -
    Groves.other (fun _ => 0) (reported r) i (greedy r)

def greedyUtility (r : Submitted 3 2 20) (i : Fin 3) : ℚ :=
  (trueValues i (bundle (greedy r) i)).val - greedyCharge r i

def profitableLie := Function.update reports 1 (some (demand {0} 11))

/-- Even exact counterfactual optimization cannot rescue an incorrect main
allocator: a unilateral lie changes utility from zero to two. -/
theorem greedy_breaks_truthfulness : greedyUtility reports 1 = 0 ∧ greedyUtility profitableLie 1 = 2 := by
  decide +kernel

/-- A smaller, fixed allocation range retains DSIC but may lose welfare. -/
def restrictedMenu : Menu (Assignment 3 2) := ⟨emptyAssignment 3 2, [combined]⟩

theorem restricted_range_loss :
    (∑ i, reported reports i (allocate restrictedMenu (reported reports))) = 10 ∧
      (∑ i, reported reports i result.assignment) = 12 := by decide +kernel

theorem actual_process_settlement :
    (Protocol.Processes.run (mechanism menu 20).arena trueValues (mechanism menu 20).process
      (mechanism menu 20).service (mechanism menu 20).activation 2).map
        (fun w => (mechanism menu 20).outcome (History.current w.1)) = PMF.pure (some result) := by
  have h := congrArg (PMF.map (mechanism menu 20).outcome) ((mechanism menu 20).process_law trueValues)
  simpa [PMF.map_comp, Function.comp_def, Sealed.outcome, Sealed.finalState,
    Sealed.honestReports, mechanism, decode, PMF.pure_map, result, reports] using h
end Dovetail.Mechanisms.Combinatorial.Scenarios
