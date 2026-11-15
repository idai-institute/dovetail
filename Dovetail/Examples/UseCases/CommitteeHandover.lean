import Dovetail.Examples.UseCases.CommitteeHandoverTrace
import Dovetail.Protocol.CertificateBuilders
import Dovetail.Protocol.CoalitionSafety

namespace Dovetail.Examples.UseCases.CommitteeHandover
open Consensus.Reconfiguration
open Consensus.Quorum (Node)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

noncomputable abbrev arena : Arena 4 where
  State := State
  Event := Unit
  Action := fun _ => Action
  EnvAction := Node
  PrivateType := fun _ => Bool
  View := fun _ => State
  EnvView := Unit
  initial _ := PMF.pure initial
  step s i actions := PMF.pure (invoke s i (actions i), [])
  observe _ h := History.current h
  envObserve _ := ()

theorem arena_invariant (values : arena.Types) : arena.Invariant values Safe := by
  constructor
  · intro s hs
    have eq : s = initial := by simpa [arena] using hs
    subst s; exact initial_safe
  · intro s t safe possible
    obtain ⟨i, actions, events, witness⟩ := possible
    have eq : (t, events) = (invoke s i (actions i), []) := by simpa [arena] using witness
    have state : t = invoke s i (actions i) := congrArg Prod.fst eq
    rw [state]
    exact invoke_safe s i (actions i) safe

/-- Coordinated requests still pass through persistent non-equivocating guards. -/
noncomputable def AllGuardedPathsAgree : Prop :=
  ∀ (values : arena.Types) (outsiders : arena.Profile) (environment : arena.Environment)
    (C : Set Node) (Memory : Type) (attack : arena.CoalitionPolicy C Memory)
    (active : arena.Hist → Bool) (idle : (i : C) → arena.Action i.val)
    (trace : Trace (arena.CoalitionWorld Memory)),
    trace ∈ arena.CoalitionExecutions values outsiders environment attack active idle →
    Properties.Agreement Set.univ (fun s i => s.decided i)
      (fun t => History.current (trace t).1)

theorem all_guarded_paths_agree : AllGuardedPathsAgree := by
  intro values outsiders environment C Memory attack active idle trace execution
  have safe := arena.coalition_invariant_all_paths values outsiders environment attack active idle
    (arena_invariant values) execution
  apply Properties.agreement_of_persistence
  · intro t i _ j _ a b ha hb
    exact agreement _ (safe t) i j a b ha hb
  · apply Properties.finality_of_step
    intro t i value old
    have possible := arena.coalitionNext_possible values outsiders environment attack active idle (execution.2 t)
    obtain ⟨caller, actions, events, witness⟩ := possible
    have eq : (History.current (trace (t+1)).1, events) =
        (invoke (History.current (trace t).1) caller (actions caller), []) := by simpa [arena] using witness
    have state := congrArg Prod.fst eq
    change (History.current (trace (t+1)).1).decided i = some value
    change History.current (trace (t+1)).1 = invoke (History.current (trace t).1) caller (actions caller) at state
    rw [state]
    exact decision_final _ caller i (actions caller) value old

theorem arena_safe (values : arena.Types) (profile : arena.Profile)
    (environment : arena.Environment) (time : ℕ) :
    ∀ h ∈ (arena.run values profile environment time).support, Safe (History.current h) :=
  arena.run_invariant (arena_invariant values) profile environment time

theorem checkpoint_replay_rejected (s : State) (i : Node) (value : Bool) (signers : List Node)
    (height : ℕ) (wrong : height ≠ 7) : invoke s i (.installJoint height value signers) = s := by
  simp [invoke, wrong]

theorem new_commit_needs_checkpoint (s : State) (i : Node) (value : Bool) (signers : List Node)
    (missing : s.installed i = none) : invoke s i (.newCommit 7 value signers) = s := by
  simp [invoke, missing]

noncomputable def context : OperationalContext arena where
  prior := PMF.pure (fun _ => false)
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (0 : Node), Set.mem_univ _⟩
  horizon := 6
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

noncomputable abbrev model : Verification.Model 4 :=
  ⟨arena, context, fun _ value _ => PMF.pure (.vote 7 value),
    "Crash-fault handover at height 7: old committee 0,1,2 and new 1,2,3 use majorities of two; no Byzantine equivocation; persistent vote locks and ideal authenticated board; new commits require an installed joint checkpoint; arbitrary scheduling."⟩

noncomputable def requirements : List (Verification.Requirement model) := [
  ⟨"safety/actual-arena-agreement", model.StateInvariant Agreement⟩,
  ⟨"safety/all-command-sequences", ∀ commands, Agreement (execute commands)⟩,
  ⟨"semantics/DSL-interpreter", ∀ commands,
    Protocol.Program.run service (program commands) = PMF.pure (execute commands, ())⟩,
  ⟨"liveness/delivered-handover", DeliveredHandover⟩,
  ⟨"adversaries/stale-checkpoint-rejected", ∀ s i value signers height, height ≠ 7 →
    invoke s i (.installJoint height value signers) = s⟩,
  ⟨"handover/new-commit-requires-checkpoint", ∀ s i value signers, s.installed i = none →
    invoke s i (.newCommit 7 value signers) = s⟩,
  ⟨"boundary/naive-switch-forks-without-Byzantines", NaiveSwitchForks⟩,
  ⟨"repair/joint-checkpoint-blocks-fork", GuardedSwitchRejects⟩,
  ⟨"settlement/decision-finality", ∀ s caller i action value, s.decided i = some value →
    (invoke s caller action).decided i = some value⟩,
  ⟨"safety/original-cross-time-guarded-agreement", AllGuardedPathsAgree⟩]
noncomputable abbrev bundle : Verification.Bundle 4 := ⟨model, requirements, by simp [requirements], by decide⟩
theorem certificate : Verification.Certificate bundle := by
  change ∀ r ∈ requirements, r.statement
  refine Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_cons ?_ (Verification.certify_nil))))))))))
  · intro values profile environment _ time h possible
    exact agreement _ (arena_safe values profile environment time h possible)
  · intro commands; exact agreement _ (execute_safe commands)
  · exact interpreter_agreement
  · exact delivered_handover
  · exact checkpoint_replay_rejected
  · exact new_commit_needs_checkpoint
  · exact naive_committee_switch_forks
  · exact guarded_switch_rejects
  · exact decision_final
  · exact all_guarded_paths_agree
end Dovetail.Examples.UseCases.CommitteeHandover
