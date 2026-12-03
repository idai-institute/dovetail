import AuditGuarantees

/-! Negative tests for `AuditGuarantees`: each check must reject a known-bad
declaration. Run with `lake env lean tests/AuditRegressions.lean` from `lean2exec/`;
it fails if any check accepts its bad input. -/

open Lean Elab Command DovetailAuctions.Audit

namespace AuditRegressions

theorem usesSorry : 1 = 2 := by sorry
axiom extraAxiom : 1 = 1
theorem usesExtraAxiom : 1 = 1 := extraAxiom
def notATheorem : Nat := 0
theorem fine : 1 = 1 := rfl

unsafe def fastImpl (n : Nat) : Nat := n + 1
@[implemented_by fastImpl] def replaced (n : Nat) : Nat := n + 1

@[implemented_by Nat.succ] def replacedByCore (n : Nat) : Nat := n

@[noinline] def callsReplacedByCore (n : Nat) : Nat := replacedByCore n
def callsReplaced (n : Nat) : Nat := replaced n

@[extern "lean_audit_regression_external"] opaque external (n : Nat) : Nat
def callsExternal (n : Nat) : Nat := external n

def safe (n : Nat) : Nat := n + 1

/-- Mentions only the input type of `vickrey`, not anything it computes. -/
theorem vacuousVickrey (b : Dovetail.Examples.Vickrey.Bids) : b = b := rfl

end AuditRegressions

/-- Fails unless `failures` is nonempty and mentions `fragment`. -/
def expectFailure (label fragment : String) (failures : Array String) : CommandElabM Unit := do
  unless failures.any (fun f => (f.splitOn fragment).length > 1) do
    throwError m!"audit regression '{label}': expected a failure mentioning '{fragment}', got {failures}"
  logInfo m!"audit regression '{label}': rejected as expected"

run_cmd do
  let env ← getEnv
  let check (names : List Name) := liftCoreM (checkTheorems env names)
  expectFailure "sorry" "sorryAx" (← check [``AuditRegressions.usesSorry])
  expectFailure "extra axiom" "extraAxiom" (← check [``AuditRegressions.usesExtraAxiom])
  expectFailure "not a theorem" "not a theorem" (← check [``AuditRegressions.notATheorem])
  expectFailure "missing" "not found" (← check [`AuditRegressions.doesNotExist])
  unless (← check [``AuditRegressions.fine]).isEmpty do throwError "audit regression: a sound theorem was rejected"
  expectFailure "implemented_by" "implemented_by" (checkCode env [``AuditRegressions.callsReplaced]).failures
  expectFailure "implemented_by core target" "implemented_by" (checkCode env [``AuditRegressions.callsReplacedByCore]).failures
  expectFailure "extern" "@[extern]" (checkCode env [``AuditRegressions.callsExternal]).failures
  expectFailure "no compiled code" "no compiled code" (checkCode env [``AuditRegressions.fine]).failures
  unless (checkCode env [``AuditRegressions.safe]).failures.isEmpty do
    throwError "audit regression: safe code was rejected"
  -- keep: Check 5: a statement linked to `vickrey` only through its input type is rejected,
  -- also when cited next to the real bridges; the real table is accepted.
  let withVacuous (m : DovetailAuctions.MechanismId) : List Name :=
    (DovetailAuctions.guarantees m).flatMap (·.theorems) ++
      (if m = .vickrey then [``AuditRegressions.vacuousVickrey] else [])
  expectFailure "linkage: input type only" "vacuousVickrey" (checkLinkage env withVacuous).2
  unless (checkLinkage env).2.isEmpty do
    throwError m!"audit regression: the guarantee table fails check 5: {(checkLinkage env).2}"
  logInfo "audit regressions: all checks reject their bad inputs and accept the good ones"
