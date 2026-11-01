import Dovetail.Mechanisms.MultiUnit.AsymptoticBarrier
import Dovetail.Mechanisms.MultiUnit.Normalization
import Dovetail.Protocol.AuditBackend

namespace MultiUnitRegressions
open Dovetail Dovetail.Mechanisms.MultiUnit

/-- A concrete rejection of an alleged fast fixed-range solution. The queried
program and all of its adaptive branches remain arbitrary. -/
theorem reject_fast_fixed_range {budget : ℕ} (small : budget < 1022)
    (p : Query.Program (ValueQuestion 2 1024) ℝ (Outcome 2 1024) budget)
    {α : ℝ} (better : 1 / 2 < α) :
    ¬ (Approximates (fun v => (induced p v).allocation) α ∧
      MaximalInRange (fun v => (induced p v).allocation)) := by
  rintro ⟨approx, mir⟩
  have bound := maximalInRange_budget_bound p better approx mir
  omega

/-- The hard profiles are legal monotone valuations with increasing marginal
values. Accidentally imposing concavity would exclude this witness. -/
theorem bump_has_increasing_marginal_values :
    (bumpedValue (2 : Quantity 4) (by decide)).value 2 -
      (bumpedValue (2 : Quantity 4) (by decide)).value 1 >
    (bumpedValue (2 : Quantity 4) (by decide)).value 1 -
      (bumpedValue (2 : Quantity 4) (by decide)).value 0 := by
  norm_num [bumpedValue, Fin.ext_iff]

/-- DSIC is inhabited and does not itself imply a better-than-half guarantee. -/
theorem truthful_baseline_still_fails_target :
    DSIC (bundled 2) ∧
      ¬ Approximates (fun v => (bundled 2 v).allocation) (51 / 100) :=
  ⟨bundled_dsic 2, bundled_not_better_half _ (by norm_num)⟩

/-- The tempting removal of the scalability premise has a checked profitable
deviation; it is not a valid reduction for arbitrary truthful mechanisms. -/
theorem normalization_does_not_preserve_truthfulness :
    DSIC fixedThreshold ∧ ¬ DSIC normalizedThreshold :=
  ⟨fixedThreshold_dsic, normalization_not_dsic⟩

end MultiUnitRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `MultiUnitRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected multi-unit regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Multi-unit regression audit passed for {checked} declarations."
