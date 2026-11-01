import Dovetail.Examples.ReliableBroadcast
import Dovetail.Consensus.ReliableBroadcast.Programs
import Dovetail.Consensus.ReliableBroadcast.Composition
import Dovetail.Consensus.ReliableBroadcast.CountableSchedules
import Dovetail.Consensus.ReliableBroadcast.Recovery
import Dovetail.Consensus.ReliableBroadcast.Contracts

noncomputable section
namespace Dovetail.Examples.ReliableBroadcastIntegration
open Consensus.ReliableBroadcast
open Verification

def model := ReliableBroadcast.model

def requirements : List (Requirement model) := [
  ⟨"programs/local-Process-interpreter-refinement", ∀ n (V : Type) [DecidableEq V] (C : Config n V) s i a,
    Programs.interpretActivation C s i a = PMF.pure (step C s (Programs.command C i a))⟩,
  ⟨"programs/arbitrary-schedule-execution-refinement", ∀ n (V : Type) [DecidableEq V] (C : Config n V) s actions,
    Programs.run C s actions = PMF.pure (actions.foldl (step C) s)⟩,
  ⟨"sessions/arbitrary-interleaving-agreement", ∀ n (V I : Type) [DecidableEq V] [DecidableEq I]
    (C : I → Config n V), (∀ i, Resilient (C i)) → ∀ (run : Sessions.Run C) i,
    Properties.Agreement (↑(honest (C i)) : Set (Fin n)) (fun s j => s.delivered j) (fun t => run.state t i)⟩,
  ⟨"sessions/fair-interleaving-totality", ∀ n (V I : Type) [DecidableEq V] [DecidableEq I]
    (C : I → Config n V), (∀ i, Resilient (C i)) → ∀ (run : Sessions.Run C), Sessions.Fair C run →
      ∀ i t j v, (run.state t i).delivered j = some v →
        ∃ u, t ≤ u ∧ ∀ k ∈ honest (C i), (run.state u i).delivered k = some v⟩,
  ⟨"network/shared-transport-refinement", ∀ n (V I : Type) [DecidableEq V] [DecidableEq I]
    (C : I → Config n V), Function.Injective (fun i => (C i).session) → ∀ s j receiver message,
    Sessions.sharedReceive C s j receiver message =
      Protocol.Async.Composition.transition (fun i => step (C i)) s (j, .receive receiver message)⟩,
  ⟨"scheduler/unbounded-encodable-payload-fairness", ∀ n (V : Type) [DecidableEq V] [Encodable V]
    (C : Config n V), Fair (CountableSchedules.fairRun C)⟩,
  ⟨"recovery/arbitrary-crashes-preserve-agreement", ∀ n (V : Type) [DecidableEq V]
    (C : Config n V), Resilient C → ∀ run : Recovery.Run C,
    Properties.Agreement (↑(honest C) : Set (Fin n)) (fun s i => s.delivered i) (fun t => (run.state t).durable)⟩,
  ⟨"recovery/eventual-restart-restores-totality", ∀ n (V : Type) [DecidableEq V]
    (C : Config n V), Resilient C → ∀ run : Recovery.Run C,
    run.WeakFair (Protocol.Async.Suspension.Enabled (owner := Recovery.owner C) (Enabled C)) →
    (∃ cutoff, ∀ t, cutoff ≤ t → ∀ a, Enabled C (run.state t).durable a →
      Protocol.Async.Suspension.available (Recovery.owner C) (run.state t) a) →
    ∀ t i v, (run.state t).durable.delivered i = some v →
      ∃ u, t ≤ u ∧ ∀ j ∈ honest C, (run.state u).durable.delivered j = some v⟩,
  ⟨"contracts/generic-separated-conformance", ∀ n (V : Type) [DecidableEq V] (C : Config n V) (run : Run C),
    Contracts.initialized ⟨C, run.state, run.action⟩ ∧ Contracts.networkConforms ⟨C, run.state, run.action⟩ ∧
      Contracts.processorsConform ⟨C, run.state, run.action⟩⟩]

abbrev bundle : Bundle 4 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ => Programs.interpreter_refines
  · exact fun _ _ _ => Programs.run_refines
  · exact fun _ _ _ _ _ => Sessions.agreement
  · exact fun _ _ _ _ _ => Sessions.totality
  · exact fun _ _ _ _ _ => Sessions.shared_transport_refines
  · exact fun _ _ _ _ => CountableSchedules.fairRun_fair
  · exact fun _ _ _ => Recovery.agreement
  · exact fun _ _ _ => Recovery.totality
  · exact fun _ _ _ => Contracts.execution_conforms

abbrev Subject := Contracts.Subject 4 Bool
def premises : List (Premise Subject) := Contracts.premises

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"mathematics/program-and-composition-certificate", "The registered bundle proves generic program, transport, interleaving, scheduling and recovery refinements.", Certificate bundle, certificate⟩]
  arguments := [Contracts.agreementArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    let C := Scenarios.correct
    let run := fairRun C
    refine ⟨⟨C, run.state, run.action⟩, ?_⟩
    intro p hp
    simp only [premises, Contracts.premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Contracts.execution_conforms C run).1
    · exact (Contracts.execution_conforms C run).2.1
    · exact (Contracts.execution_conforms C run).2.2
    · decide
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def networkPackage : AssumptionPackage premises :=
  ⟨"authenticated-session-network", "Initially empty session state and authenticated session-scoped transport.",
    ["initialization/empty-durable-state", "network/authenticated-session-transitions"], by decide, by simp [premises, Contracts.premises]⟩
def processPackage : AssumptionPackage premises :=
  ⟨"durable-honest-processes", "Executed local programs persist their own state, within the Byzantine threshold.",
    ["processors/local-program-persistent-commit", "membership/byzantine-bound"], by decide, by simp [premises, Contracts.premises]⟩
def assumptionAudit : AssumptionAudit bundle := ⟨assurance, [networkPackage, processPackage], by decide⟩
end Dovetail.Examples.ReliableBroadcastIntegration
