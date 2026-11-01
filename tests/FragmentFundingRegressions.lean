import Dovetail.Examples.FragmentFundingAssumptions
import Dovetail.Protocol.AuditBackend

namespace FragmentFundingRegressions
open Dovetail
open Mechanisms.CostSharing Mechanisms.FragmentFunding
open Mechanisms.FragmentFunding.Scenarios

/-- Neither number of principals nor aliases is fixed to the sample deployment. -/
theorem unbounded_aliases (D : Resources 101 37) (k : ℕ) (A : Aliases D k)
    (v : Values 101) (bids : Values k) (i : Fin 101)
    (outside : A.HonestOutside v bids {i}) :
    A.utility v ((rule A.resources).choose bids) i ≤ (rule D).utility v ((rule D).choose v) i :=
  A.unilateral_false_name v bids i outside

def freeWorkload : Resources 1 0 where
  needs := fun _ _ => false
  cost := Fin.elim0
  nonnegative := by intro r; exact Fin.elim0 r
def freeAliases : Aliases freeWorkload 2 where
  owner := fun _ => 0
  needs := fun _ _ => false
  fragment := by intro a r; exact Fin.elim0 r

/-- Empty bundles still need a served registration, and give their value once. -/
theorem free_aliases_do_not_multiply_value :
    freeAliases.utility (fun _ => 7) Finset.univ 0 = 7 ∧
    freeAliases.utility (fun _ => 7) ∅ 0 = 0 := by decide +kernel

theorem zero_cost_opt_out (r : Submitted 2 10) (a : Fin 2) (absent : r a = none) :
    a ∉ (rule freeAliases.resources).choose (reported r) :=
  (rule freeAliases.resources).abstention_excluded _ _ absent

/-- The finite package's assumptions have a joint witness with an actual split. -/
theorem package_nonvacuous : ∀ p ∈ Examples.FragmentFunding.premises,
    p.holds Examples.FragmentFunding.reference := Examples.FragmentFunding.reference_valid

theorem physical_incomplete_loss : splitWorkload.utility (valueProfile values) partialServed 0 = -6 :=
  incomplete_delivery_is_a_loss.2.2.2

end FragmentFundingRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `FragmentFundingRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected fragment-funding regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Fragment-funding regression audit passed for {checked} declarations."
