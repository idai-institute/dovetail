import Dovetail.Institutions.ParticipatoryBudgeting.Progress

/-! A naive majority-capture failure and a concrete manipulation boundary.
Closed computations below are reduced by the Lean kernel, not native_decide. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting.Scenarios
open Election
set_option maxRecDepth 20000

/-- Two voters approve three projects; the remaining voter approves a fourth. -/
def majority : Election 3 4 := approvalElection 3 (fun _ => 1)
  ![{0, 1, 2}, {0, 1, 2}, {3}]

def naive : Projects 4 := {0, 1, 2}

theorem minority_entitled : majority.Cohesive {2} {3} 1 := by
  unfold Cohesive
  decide +kernel

theorem naive_fails_fjr : majority.Feasible naive ∧ ¬ majority.FJR naive := by
  refine ⟨by unfold Feasible; decide +kernel, ?_⟩
  intro fair
  obtain ⟨i, hi, enough⟩ := fair {2} {3} 1 minority_entitled
  have eq : i = 2 := by simpa using hi
  subst i
  have zero : majority.utility 2 naive = 0 := by decide +kernel
  omega

/-- General fairness forces the minority project; no closed search is needed. -/
theorem minority_funded : (3 : Fin 4) ∈ majority.allocate := by
  obtain ⟨i, hi, enough⟩ := (majority.allocation_meets (by decide)).2.1 {2} {3} 1 minority_entitled
  have eq : i = 2 := by simpa using hi
  subst i
  have count : majority.utility 2 majority.allocate = (majority.allocate ∩ {3}).card := by
    exact approval_utility 3 (fun _ => 1) ![{0, 1, 2}, {0, 1, 2}, {3}] 2 _
  rw [count] at enough
  by_contra absent
  have empty : majority.allocate ∩ {3} = ∅ := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.not_mem_empty, iff_false,
      not_and]
    intro hp eq
    subst p
    exact absent hp
  simp [empty] at enough

def truthful : Election 2 3 := approvalElection 2 (fun _ => 1) ![∅, {0, 2}]
def misreported : Election 2 3 := approvalElection 2 (fun _ => 1) ![∅, {2}]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem report_manipulation :
    truthful.allocate = {0, 1} ∧ misreported.allocate = {0, 2} ∧
    truthful.utility 1 truthful.allocate < truthful.utility 1 misreported.allocate := by
  decide +kernel

/-- Zero budget is supported: all free projects can still be funded. -/
def free : Election 1 2 := ⟨0, fun _ => 0, fun _ _ => 0⟩

theorem free_projects_included : free.allocate = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro p
  by_contra absent
  have impossible := (free.allocation_meets (by decide)).2.2 p absent
  simp [free, expense] at impossible

end Dovetail.Institutions.ParticipatoryBudgeting.Scenarios
