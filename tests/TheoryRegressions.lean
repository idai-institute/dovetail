import Dovetail.ApproximateComposition
import Dovetail.Sampling
import Dovetail.Examples.ConcurrentMailbox
import Dovetail.Mechanisms.Groves
import Dovetail.Examples.TheoreticalAssumptions
import Dovetail.Protocol.AuditBackend
namespace DovetailTheoryTests
open Dovetail Dovetail.Examples.TheoreticalAssumptions
noncomputable def leaking : Platform := {reference with observe := fun state => state.cell.value}
theorem untampered_does_not_imply_secret : hardwarePackage.Holds leaking ∧ ¬ confidentiality leaking := by
  constructor
  · intro premise member selected
    simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => le_rfl
    · simp [hardwarePackage] at selected
    · simp [hardwarePackage] at selected
  · intro secret
    have bad := secret ⟨0, ⟨0,0⟩⟩ ⟨0, ⟨0,1⟩⟩ rfl
    norm_num [leaking] at bad

noncomputable def corrupting : Platform := {reference with interfere := fun state _ =>
  {state with cell := {state.cell with value := 0}}}
theorem responsive_does_not_imply_integrity : responsive corrupting ∧ ¬ dataIntegrity corrupting := by
  constructor
  · exact fun _ _ time _ => ⟨time, le_rfl, le_rfl, rfl⟩
  · intro integrity
    have bad := integrity ⟨0, ⟨0,1⟩⟩ 0
    norm_num [corrupting] at bad

theorem banning_overrides_allowing :
    ¬ (Verification.AssumptionPolicy.mk (fun _ => True) (fun name => name = "hardware/no-rollback")).Accepts
      ["hardware/no-rollback"] := by
  apply Verification.AssumptionPolicy.ban_wins _ _ "hardware/no-rollback"
  · simp
  · rfl
end DovetailTheoryTests

namespace DovetailTheoryTests
open Dovetail Dovetail.Properties
open scoped ENNReal BigOperators
noncomputable def reveal (input : Bool) : PMF (Option Bool) :=
  Sampling.law (fun seed : Fin 4 => if seed = 0 then some input else none)
theorem reveal_count : ∀ (input : Bool) (output : Option Bool),
    Sampling.count (fun seed : Fin 4 => if seed = 0 then some input else none) output =
      match output with | none => 3 | some b => if b = input then 1 else 0 := by decide +kernel
theorem reveal_excess : ∀ left right : Bool,
    (∑ output : Option Bool, (reveal left output - reveal right output)) ≤ (1 : ℝ≥0∞)/4 := by
  intro left right
  cases left <;> cases right <;>
    norm_num [reveal, Sampling.law_apply, reveal_count, Fintype.sum_option, Fintype.sum_bool, Fin.sum_univ_succ]
theorem reveal_approximate : DifferentialPrivacy 0 ((1 : ℝ≥0∞)/4) (fun _ _ : Bool => True) reveal := by
  refine ⟨le_rfl, ?_⟩
  intro left right _ event
  simpa using event_bound_of_excess (reveal left) (reveal right) 1 ((1 : ℝ≥0∞)/4)
    (by simpa using reveal_excess left right) event
noncomputable def releases (time : ℕ) (input : Bool) (history : Fin time → Option Bool) : PMF (Option Bool) :=
  if (∃ previous, (history previous).isSome) then PMF.pure none else reveal input
theorem release_private (time : ℕ) (history : Fin time → Option Bool) :
    DifferentialPrivacy 0 ((1 : ℝ≥0∞)/4) (fun _ _ : Bool => True) (fun input => releases time input history) := by
  classical
  by_cases observed : ∃ previous, (history previous).isSome
  · refine ⟨le_rfl, ?_⟩
    intro left right _ event
    simp [releases, observed]
  · simpa [releases, observed] using reveal_approximate

theorem two_adaptive_releases : DifferentialPrivacy 0 (2 * ((1 : ℝ≥0∞)/4)) (fun _ _ : Bool => True)
    (adaptiveTranscript releases 2) := by
  have result := adaptive_transcript_budget (fun _ _ : Bool => True) releases (fun _ => 0)
    (fun _ => (1 : ℝ≥0∞)/4) release_private 2
  norm_num [Finset.sum_range_succ] at result ⊢
  exact result

theorem reveal_not_pure (epsilon : ℝ) : ¬ DifferentialPrivacy epsilon 0 (fun _ _ : Bool => True) reveal := by
  intro privacy
  have bad := privacy.2 true false trivial {some true}
  norm_num [PMF.toOuterMeasure_apply_singleton, Set.indicator_apply, reveal, Sampling.law_apply, reveal_count,
    Fin.sum_univ_succ] at bad
end DovetailTheoryTests

namespace DovetailTheoryTests
open Dovetail Dovetail.Protocol Concurrent Dovetail.Examples.ConcurrentMailbox
def grantWriter : Task := .newChannel fun channel => .grant channel 1 fun _ =>
  .receive channel fun value => .done (value.getD 0)
def delegatedWriter : Task := .send 0 7 fun accepted => .done (if accepted then 1 else 0)
theorem actual_delegation :
    (execute service (initial service () [grantWriter, delegatedWriter]) [0,0,1,0,0,1]).map
      (fun state => (state.completed 0, state.completed 1)) = PMF.pure (some 7, some 1) := by
  simp [execute, initial, grantWriter, delegatedWriter, step, resume, service, PMF.pure_bind, PMF.pure_map]
def joinGuess : Task := .join 0 fun value => .done (value.getD 0)
theorem unrelated_join_rejected :
    (execute service (initial service () [.done 9, joinGuess]) [0,1,1]).map
      (fun state => state.completed 1) = PMF.pure (some 0) := by
  simp [execute, initial, joinGuess, step, resume, service, PMF.pure_bind, PMF.pure_map]
theorem groves_negative_value_not_IR :
    Mechanisms.Groves.payoff (fun _ : Unit => 0) (fun _ : Fin 1 => fun _ : Unit => -1)
      (fun _ : Fin 1 => fun _ : Unit => -1) 0 < 0 := by
  norm_num [Mechanisms.Groves.payoff, Mechanisms.Groves.charge, Mechanisms.Groves.other]
end DovetailTheoryTests

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailTheoryTests && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected theory regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Theory regression audit passed for {checked} declarations."
