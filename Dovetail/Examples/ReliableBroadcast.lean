import Dovetail.Consensus.ReliableBroadcast.Specification
import Dovetail.Consensus.ReliableBroadcast.Scenarios
import Dovetail.Protocol.CertificateBuilders

/-! A checked end-to-end bundle. The representative arena permits a malicious
source; the first obligation additionally certifies arbitrary committee sizes and
payload types. All trace obligations use the same executable transition function. -/
noncomputable section
namespace Dovetail.Examples.ReliableBroadcast
set_option maxRecDepth 32768
open Consensus.ReliableBroadcast
open Consensus.ReliableBroadcast.Scenarios
open Verification

def config : Config 4 Bool := malicious

def context : OperationalContext (arena config) where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure .idle, Set.mem_univ _⟩
  horizon := 1
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : (arena config).Hist => (0 : ℝ)))

abbrev model : Model 4 := ⟨arena config, context, Protocol.Async.profile 4 initial (step config),
  "Session-scoped validated Bracha reliable broadcast; arbitrary adaptive full-history scheduling; authenticated asynchronous links; fixed common membership and fault set; honest guarded local code with durable send/decision slots. Fair honest delivery and local processing are required only for liveness. The designated sender may be Byzantine. No economic, secrecy, cryptographic implementation, clock deadline or consensus-ordering claim."⟩

def requirements : List (Requirement model) := [
  ⟨"theory/arbitrary-membership-and-payload-full-contract", ∀ (n : ℕ) (Value : Type) [DecidableEq Value]
    (C : Config n Value), Resilient C → Correct C⟩,
  ⟨"safety/actual-arena-agreement", model.StateInvariant Agreement⟩,
  ⟨"safety/cross-time-agreement-without-fairness", ∀ run : Run config,
    Properties.Agreement (↑(honest config) : Set (Fin 4)) (fun s i => s.delivered i) run.state⟩,
  ⟨"liveness/faulty-source-totality", ∀ run : Run config, Fair run → ∀ t i v,
    (run.state t).delivered i = some v → ∃ u, t ≤ u ∧ ∀ j ∈ honest config, (run.state u).delivered j = some v⟩,
  ⟨"liveness/honest-valid-source", ∀ run : Run correct, Fair run →
    ∃ t, ∀ i ∈ honest correct, (run.state t).delivered i = some true⟩,
  ⟨"integrity/honest-source-value", ∀ (run : Run correct) t i v,
    (run.state t).delivered i = some v → v = true⟩,
  ⟨"integrity/no-fabricated-broadcast", ∀ (run : Run config) t i v,
    (run.state t).delivered i = some v → Sent config (run.state t) (message config config.sender .init v)⟩,
  ⟨"validation/public-predicate", ∀ (C : Config 4 Bool), Resilient C → ∀ (run : Run C) t i v,
    (run.state t).delivered i = some v → C.valid v = true⟩,
  ⟨"finality/accepted-value-persists", ∀ (run : Run config) t u i v, t ≤ u →
    (run.state t).delivered i = some v → (run.state u).delivered i = some v⟩,
  ⟨"authentication/stale-session-rejected", ∀ s i m, m.session ≠ config.session → step config s (.receive i m) = s⟩,
  ⟨"authentication/honest-identity-cannot-be-forged", ∀ s m, m.sender ∉ config.faults → step config s (.inject m) = s⟩,
  ⟨"deduplication/replayed-packet-is-idempotent", ∀ s i m, m ∈ s.inbox i → step config s (.receive i m) = s⟩,
  ⟨"evidence/no-false-local-equivocation-blame", ∀ (run : Run config) t receiver sender p v w,
    v ≠ w → message config sender p v ∈ (run.state t).inbox receiver →
      message config sender p w ∈ (run.state t).inbox receiver → sender ∈ config.faults⟩,
  ⟨"cost/quadratic-honest-transmissions", ∀ (n : ℕ) (Value : Type) [DecidableEq Value]
    (C : Config n Value) s, honestTransmissions C s ≤ 2 * n * n + n⟩,
  ⟨"semantics/DSL-interpreter", ∀ commands,
    Protocol.Program.run (Protocol.commandService initial (step config)) (Protocol.script commands) =
      PMF.pure (execute config commands, ())⟩,
  ⟨"nonvacuity/explicit-fair-scheduler", ∀ (n : ℕ) (C : Config n Bool), ∃ run : Run C, Fair run⟩,
  ⟨"boundary/fair-malicious-source-can-stay-silent", Fair (idleRun config) ∧
    ∀ t i, ((idleRun config).state t).delivered i = none⟩,
  ⟨"boundary/fairness-gives-no-finite-deadline", ∀ deadline, ∃ run : Run correct,
    Fair run ∧ ∀ i, (run.state deadline).delivered i = none⟩,
  ⟨"trace/honest-source-with-silent-fault", outputs (execute correct honestScript) = [some true, some true, some true, none]⟩,
  ⟨"trace/first-delivery-despite-conflicting-echo", outputs (execute malicious splitPrefix) = [none, some true, none, none] ∧
    (execute malicious splitPrefix).echoed 3 = some false⟩,
  ⟨"trace/recover-using-only-honest-relays", outputs (execute malicious recoveredScript) = [none, some true, some true, some true] ∧
    (execute malicious recoveredScript).echoed 3 = some false⟩,
  ⟨"trace/duplicate-flood-rejected", (voters malicious (execute malicious floodingScript) 1 .ready true).card = 1 ∧
    outputs (execute malicious floodingScript) = [none, none, none, none]⟩,
  ⟨"boundary/too-many-faults-can-fork", outputs (execute excessive forkScript) = [none, none, some true, some false]⟩,
  ⟨"mutation/removing-ready-relay-breaks-recovery", outputs (recoveredScript.foldl (noRelayStep malicious) initial) = [none, some true, none, none]⟩]

abbrev bundle : Bundle 4 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Certificate bundle := by
  change ∀ r ∈ requirements, r.statement
  refine certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_
    (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_
    (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_
    (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ (certify_cons ?_ certify_nil)))))))))))))))))))))))
  · intro n Value dec C resilient
    exact Consensus.ReliableBroadcast.correct C resilient
  · intro types players environment _ t h possible
    exact arena_agreement config (by decide) types players environment t h possible
  · exact cross_time_agreement config (by decide)
  · exact totality config (by decide)
  · intro run fair
    exact validity correct (by decide) run fair (by decide) (by decide)
  · intro run t i v delivered
    exact integrity correct (by decide) _ (run_safe correct (by decide) run t) (by decide) i v delivered
  · intro run t i v delivered
    exact no_fabrication config (by decide) _ (run_safe config (by decide) run t) i v delivered
  · intro C resilient run t i v delivered
    exact (run_safe C resilient.1 run t).delivered_valid i v delivered
  · intro run t u i v le old
    exact (run_extends config run le).delivered i v old
  · exact stale_message_rejected config
  · exact spoofed_send_rejected config
  · exact repeated_receive_idempotent config
  · intro run t receiver sender p v w different left right
    exact equivocation_evidence_sound config _ (run_safe config (by decide) run t) receiver sender p v w different left right
  · intro n Value dec C s
    exact quadratic_transmission_bound C s
  · exact interpreter_eq config
  · intro n C
    exact fair_execution_exists C
  · exact faulty_sender_fair_silence config (by decide) (by decide)
  · exact no_uniform_deadline correct
  · exact honest_delivery
  · exact split_first_acceptance
  · exact recovery_after_equivocation
  · exact duplicate_flood_rejected
  · exact excessive_faults_fork
  · exact relay_removal_breaks_recovery
end Dovetail.Examples.ReliableBroadcast
