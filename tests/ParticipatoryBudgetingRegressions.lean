import Dovetail.Examples.ParticipatoryBudgetingAssumptions
import Dovetail.Protocol.AuditBackend

namespace ParticipatoryBudgetingRegressions
open Dovetail Institutions.ParticipatoryBudgeting Protocol
open Examples.ParticipatoryBudgeting
open scoped BigOperators

/-- A silent client makes no progress: the proved progress theorem has a script. -/
theorem silence_is_not_finalization {n m : ℕ} (E : Election n m) :
    (Program.pure (I := api m) ()).run E.service = PMF.pure (E.initial, ()) := by
  simp [Program.run, Program.eval, Election.service, Service.deterministic]

theorem payment_before_finalize {n m : ℕ} (E : Election n m) (p : Fin m) :
    E.pay p E.initial = (E.initial, false) := by
  apply E.unselected_rejected
  simp [Election.selected, Election.initial]

/-- Retrying a rejected request cannot create a payment. Recovery only promises
the effect of one attempt, not unconditional transfer of funds. -/
theorem recovery_before_finalize {n m : ℕ} (E : Election n m) (p : Fin m)
    (steps : List (Step m))
    (sameProject : ∀ c ∈ steps, ∀ q, c = Step.intend q → q = p) :
    (E.operate ⟨E.initial, none⟩ (steps ++ [Step.intend p, Step.execute])).ledger =
      E.initial := by
  rw [E.payment_completes p E.initial steps sameProject, payment_before_finalize E p]

/-- Step conformance does not supply the missing initial-balance premise. -/
def badGenesis : Platform 4 :=
  { reference Scenarios.majority with initial := { Scenarios.majority.initial with cash := 4 } }

theorem genesis_contract_independent :
    (∀ c s, badGenesis.handle c s = Scenarios.majority.handle c s) ∧
    badGenesis.initial.cash + ∑ p, badGenesis.initial.credit p ≠ Scenarios.majority.budget := by
  constructor
  · exact fun _ _ => rfl
  · decide +kernel

def small : Election 1 1 := ⟨2, fun _ => 1, fun _ _ => 1⟩

/-- A corrupt restart that forgets the ledger permits a second actual transfer. -/
def forgetful : Platform 1 where
  initial := small.initial
  handle c s := match c with
    | .restart => ({s with paid := ∅}, ())
    | .finalize => small.handle .finalize s
    | .status => small.handle .status s
    | .pay p => small.pay p s

def retried : List (Request 1) := [.finalize, .pay 0, .restart, .pay 0]
def normalEnd := retried.foldl (fun s c => (small.handle c s).1) small.initial
def brokenEnd := retried.foldl (fun s c => (forgetful.handle c s).1) forgetful.initial

set_option maxRecDepth 10000 in
theorem forgotten_ledger_enables_duplicate :
    forgetful.initial = small.initial ∧ normalEnd.credit 0 = 1 ∧ brokenEnd.credit 0 = 2 := by
  exact ⟨rfl, by decide +kernel⟩

noncomputable def retryProgram : Program (api 1) Unit := Program.requests retried

theorem restart_trace_uses_actual_DSL :
    retryProgram.run small.service = PMF.pure (normalEnd, ()) := by
  change PMF.bind (PMF.pure small.initial) _ = _
  rw [PMF.pure_bind]
  exact Program.eval_requests (I := api 1) small.initial small.handle retried small.initial

theorem broken_trace_uses_actual_DSL :
    retryProgram.run forgetful.service = PMF.pure (brokenEnd, ()) := by
  change PMF.bind (PMF.pure forgetful.initial) _ = _
  rw [PMF.pure_bind]
  exact Program.eval_requests (I := api 1) forgetful.initial forgetful.handle retried forgetful.initial

set_option maxRecDepth 10000 in
/-- Exhaustive completion alone cannot repair a prematurely stopped approval
search. The proved fuel bound is necessary to reach genuine affordability stops. -/
theorem premature_approval_stop_loses_fjr :
    let E := Scenarios.majority
    let W := E.fill (List.finRange 4) (E.residualLevel 4 0 E.residualInitial).chosen
    E.Feasible W ∧ ¬ E.FJR W := by
  have outcome : Scenarios.majority.fill (List.finRange 4)
      (Scenarios.majority.residualLevel 4 0 Scenarios.majority.residualInitial).chosen =
      Scenarios.naive := by decide +kernel
  simp only [outcome]
  exact Scenarios.naive_fails_fjr

end ParticipatoryBudgetingRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `ParticipatoryBudgetingRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, next) => state := next
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected budgeting regression axiom {ax} in {name}"
      count := count + 1
  logInfo m!"Participatory budgeting regression dependency check passed for {count} safe declarations."
