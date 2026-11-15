import Dovetail.Consensus.QuorumCoalitions
import Dovetail.Protocol.Script

namespace Dovetail.Examples.UseCases.QuorumCommit
open Consensus.Quorum
abbrev Command := Node × Action

def step (C : Config) (s : State) (command : Command) : State := invoke C s command.1 command.2
def execute (C : Config) (commands : List Command) : State := commands.foldl (step C) initial

theorem execute_safe (C : Config) (commands : List Command) : Safe C (execute C commands) := by
  have general : ∀ (commands : List Command) (s : State), Safe C s →
      Safe C (commands.foldl (step C) s) := by
    intro commands
    induction commands with
    | nil => intro s safe; exact safe
    | cons command rest ih =>
      intro s safe
      exact ih _ (invoke_safe C s command.1 command.2 safe)
  exact general commands initial (initial_safe C)

theorem execute_agreement (C : Config) (small : C.faults.card ≤ 1) (commands : List Command) :
    Agreement (execute C commands) := agreement C small _ (execute_safe C commands)

noncomputable def service (C : Config) := Protocol.commandService initial (step C)
noncomputable def program (commands : List Command) := Protocol.script commands

theorem interpreter_agreement (C : Config) (commands : List Command) :
    Protocol.Program.run (service C) (program commands) = PMF.pure (execute C commands, ()) :=
  Protocol.run_script initial (step C) commands

def deliveryScript (faults : Finset Node) (value : Bool) : List Command :=
  let honest := (List.finRange 4).filter (fun i => decide (i ∉ faults))
  honest.map (fun i => (i, Action.vote 7 value)) ++
    honest.map (fun i => (i, Action.certificate 7 value honest))

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Byzantine nodes can be silent: three honest votes and their delivery suffice. -/
theorem honest_delivery_terminates : ∀ (faults : Finset Node) (value : Bool), faults.card ≤ 1 →
    ∀ i, i ∉ faults →
      (execute ⟨7, faults⟩ (deliveryScript faults value)).decided i = some value := by decide +kernel

def splitScript : List Command := [
  (0, .vote 7 false), (0, .vote 7 true), (1, .vote 7 false), (1, .vote 7 true),
  (2, .vote 7 false), (3, .vote 7 true),
  (2, .certificate 7 false [0,1,2]), (3, .certificate 7 true [0,1,3])]

theorem two_faults_fork :
    (execute ⟨7, {0,1}⟩ splitScript).decided 2 = some false ∧
      (execute ⟨7, {0,1}⟩ splitScript).decided 3 = some true := by decide +kernel

def splitHonest : List Command := [
  (1, .vote 7 false), (2, .vote 7 false), (3, .vote 7 true),
  (1, .certificate 7 false [1,2]), (3, .certificate 7 true [3])]

theorem split_votes_stall : ∀ i : Node, (execute ⟨7, {0}⟩ splitHonest).decided i = none := by decide +kernel

def config : Config := ⟨7, {0}⟩
noncomputable def honest : (arena config).Profile := fun i value s =>
  PMF.pure (if s.issued i = ∅ then .vote 7 value
    else .certificate 7 value ((List.finRange 4).filter (fun j => value ∈ s.issued j)))

noncomputable def context : OperationalContext (arena config) where
  prior := PMF.pure (fun _ => false)
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (0 : Node), Set.mem_univ _⟩
  horizon := 8
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : (arena config).Hist => (0 : ℝ)))

noncomputable abbrev model : Verification.Model 4 :=
  ⟨arena config, context, honest,
    "Four authenticated validators at height 7; node 0 may equivocate; honest persistent vote-once state, public authentication board and local certificate verification; arbitrary scheduling; no blanket termination or economic incentive claim."⟩

noncomputable def requirements : List (Verification.Requirement model) := [
  ⟨"safety/actual-arena-agreement", model.StateInvariant Agreement⟩,
  ⟨"safety/all-command-sequences", ∀ C : Config, C.faults.card ≤ 1 →
    ∀ commands, Agreement (execute C commands)⟩,
  ⟨"semantics/DSL-interpreter", ∀ C commands,
    Protocol.Program.run (service C) (program commands) = PMF.pure (execute C commands, ())⟩,
  ⟨"liveness/honest-votes-delivered", ∀ (faults : Finset Node) (value : Bool), faults.card ≤ 1 →
    ∀ i, i ∉ faults → (execute ⟨7, faults⟩ (deliveryScript faults value)).decided i = some value⟩,
  ⟨"adversaries/duplicate-signers-rejected", ∀ s i signer value,
    accept s i value [signer, signer, signer] = s⟩,
  ⟨"adversaries/stale-certificates-rejected", ∀ C s i height value signers, height ≠ C.height →
    invoke C s i (.certificate height value signers) = s⟩,
  ⟨"settlement/decision-finality", ∀ C s caller i action value, s.decided i = some value →
    (invoke C s caller action).decided i = some value⟩,
  ⟨"boundary/two-Byzantine-fork", (execute ⟨7, {0,1}⟩ splitScript).decided 2 = some false ∧
    (execute ⟨7, {0,1}⟩ splitScript).decided 3 = some true⟩,
  ⟨"boundary/split-honest-votes-stall", ∀ i : Node, (execute ⟨7, {0}⟩ splitHonest).decided i = none⟩,
  ⟨"safety/arbitrary-memory-fault-coalitions", AllCoalitionsAgree⟩,
  ⟨"safety/original-cross-time-agreement", AllCoalitionPathsAgree⟩]
noncomputable abbrev bundle : Verification.Bundle 4 := ⟨model, requirements, by simp [requirements], by decide⟩
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro values profile environment _ time h possible
    exact agreement config (by decide) _ (arena_safe config values profile environment time h possible)
  · exact execute_agreement
  · exact interpreter_agreement
  · exact honest_delivery_terminates
  · exact duplicates_do_not_form_quorum
  · exact wrong_height_certificate
  · exact decision_final
  · exact two_faults_fork
  · exact split_votes_stall
  · exact all_coalitions_agree
  · exact all_coalition_paths_agree
end Dovetail.Examples.UseCases.QuorumCommit
