import Dovetail.Examples.SealedAuction
import Dovetail.Examples.AuctionProcesses
import Dovetail.Examples.AuctionMechanismBridge
import Dovetail.Examples.AuctionRealization
import Dovetail.Examples.AuctionEnvironment
import Dovetail.Examples.AuctionCosts

noncomputable section
namespace Dovetail.Examples.Auction.Complete
open scoped Classical

def fullPrivacy : Prop := ∀ (C : Set Player) (Memory : Type) (values : arena.Types)
    (attack : arena.CoalitionPolicy C Memory) (time : ℕ),
    (arena.runCoalition values honest service attack (fun _ => true) (fun _ => .silence) time).map
      Disclosure.project = Disclosure.simulate (fun i => values i.val) attack (Disclosure.releaseOracle values) time

def serverPrivacy : Prop := ∀ (C : Set Player) (Memory : Type) (values : arena.Types)
    (attack : Server.operationalArena.CoalitionPolicy C Memory) (time : ℕ),
    (Server.operationalArena.runCoalition values honest service attack (fun _ => true)
      (fun _ => .silence) time).map (Disclosure.project ∘ Server.realization.world) =
      Disclosure.simulate (fun i => values i.val) (Server.realization.policy attack)
        (Disclosure.releaseOracle values) time

def extensions : List (Verification.Requirement Auction.bundle.model) := [
  ⟨"programs/independent-bidder-execution", ∀ values,
    Protocol.Processes.run arena values bidderProcess service processActivation 3 =
      PMF.pure (planHistory (recommendations values) 3, fun _ => ())⟩,
  ⟨"programs/all-controller-deviations", ∀ (i : Player) (Memory : Type) (attack : arena.Controller i Memory),
    ∃ code : Protocol.Process (arena.PrivateType i) (arena.View i) (arena.Action i) Memory,
      Protocol.Process.compile (A := arena) (i := i) .silence code = attack⟩,
  ⟨"privacy/full-lifetime-disclosure-simulation", fullPrivacy⟩,
  ⟨"mechanism/arbitrary-size-truthful-dominance", ∀ (n : ℕ) (r : AuctionMechanism.Reports n)
    (i : Fin n) (value : ℕ) (d : Option ℕ),
    AuctionMechanism.utility value (Function.update r i d) i ≤
      AuctionMechanism.utility value (Function.update r i (some value)) i⟩,
  ⟨"mechanism/arbitrary-size-funded-accounting-identity", ∀ (n : ℕ) (r : AuctionMechanism.Reports n)
    (budget : Fin n → ℕ), (∀ i b, r i = some b → b ≤ budget i) →
    (∑ i, (budget i - AuctionMechanism.debit r i)) + AuctionMechanism.price r = ∑ i, budget i⟩,
  ⟨"allocation/highest-admitted-bid", ∀ r i, chooseWinner r = some i →
    ∃ b, naturalReports r i = some b ∧ ∀ j c, naturalReports r j = some c → c ≤ b⟩,
  ⟨"allocation/truthful-efficiency", ∀ (values : Player → Bid) i,
    chooseWinner (fun j => some (values j)) = some i → ∀ j, (values j).val ≤ (values i).val⟩,
  ⟨"settlement/exact-payment-balance", ∀ r : Reports,
    ∑ i, (if chooseWinner r = some i then price r else 0) = price r⟩,
  ⟨"settlement/second-price-specification", ∀ r i, chooseWinner r = some i →
    price r = AuctionMechanism.threshold (naturalReports r) i⟩,
  ⟨"server/all-client-program-refinement", ∀ p : Protocol.Program roundInterface Unit,
    (p.run Server.service).map (fun out => (Server.project out.1, out.2)) = p.run roundService⟩,
  ⟨"server/full-lifetime-adversarial-privacy", serverPrivacy⟩,
  ⟨"server/uncommitted-crash-atomicity", ∀ s request,
    Server.project (Server.recover (Server.crash (Server.prepare s request))) = Server.project s⟩,
  ⟨"server/committed-crash-durability", ∀ s request,
    Server.project (Server.recover (Server.crash (Server.execute s request))) =
      transition (Server.project s) request.1 request.2⟩,
  ⟨"server/repeated-commit-idempotence", ∀ s, Server.commit (Server.commit s) = Server.commit s⟩,
  ⟨"server/materialized-ledger-conservation", ∀ s : Server.State,
    (Server.replay s.durable).ledger.seller + ∑ i, (Server.replay s.durable).ledger.bidder i = 12⟩,
  ⟨"server/materialized-ledger-consistency", ∀ log : List Server.Request,
    Server.Consistent (Server.replay log)⟩,
  ⟨"availability/bounded-crash-recovery-deadline", ∀ faults actions delayBound,
    (∀ k, (faults k).length ≤ delayBound) →
    (Server.project (Server.run Server.initial (Server.session faults actions))).clock = 3 ∧
      (Server.session faults actions).length ≤ 3 * (delayBound + 3)⟩,
  ⟨"availability/any-schedule-with-three-service-windows-settles",
    ∀ commands : List Server.Command, Server.Serves 3 commands →
      3 ≤ (Server.project (Server.run Server.initial commands)).clock⟩,
  ⟨"availability/recurring-service-settles-on-every-fair-schedule",
    Properties.AvailabilityOn (Set.univ : Set Unit) Server.fairRuns
      (fun _ s => (Server.project s).clock < 3) (fun _ s => 3 ≤ (Server.project s).clock)⟩,
  ⟨"resources/actual-trace-fee-and-holding-bound", ∀ fee rate commands i (slots : ℕ),
    0 ≤ fee → 0 ≤ rate → commands.length ≤ slots →
    Server.cost fee rate commands i ≤ (fee + 3 * rate) * slots⟩,
  ⟨"boundary/permanent-service-outage", ∀ slots,
    (Server.project (Server.run (Server.crash Server.initial) (List.replicate slots Server.Command.idle))).clock = 0⟩,
  ⟨"server/independent-local-program-execution", ∀ values,
    (Protocol.Processes.run Server.operationalArena values bidderProcess service
      (Server.realization.activation processActivation) 3).map Server.realization.controllerWorld =
        PMF.pure (planHistory (recommendations values) 3, fun _ => ())⟩,
  ⟨"incentives/actual-cost-approximate-bound", ∀ values i fee rate faults actions,
    0 ≤ fee → 0 ≤ rate → (∀ j, j ≠ i → actions 0 j = .submit 0 (values j)) →
    ∀ delayBound : ℕ, (∀ k, (faults k).length ≤ delayBound) →
    Server.netUtility values i fee rate (Server.session faults actions) ≤
      Server.netUtility values i fee rate (Server.honestTrace values faults) +
        (fee + 3 * rate) * (3 * (delayBound + 3) : ℕ)⟩,
  ⟨"boundary/positive-fee-participation-failure",
    Server.netUtility Server.feeExample 3 1 0 (Server.honestTrace Server.feeExample (fun _ => [])) = -1 ∧
      Server.netUtility Server.feeExample 3 1 0 Server.abstainingTrace = 0⟩]

abbrev bundle : Verification.Bundle 4 where
  model := Auction.bundle.model
  requirements := Auction.bundle.requirements ++ extensions
  nonempty := by simp [Auction.bundle]
  unique_names := by decide

theorem extension_certificate : ∀ r ∈ extensions, r.statement := by
  intro r member
  simp only [extensions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact honest_process_execution
  · intro i Memory attack
    exact Protocol.Process.compile_surjective (A := arena) (i := i) .silence attack
  · exact fun _ _ values attack time => Disclosure.full_lifetime_simulation values attack time
  · exact fun _ => AuctionMechanism.truthful_dominant
  · exact fun _ => AuctionMechanism.funded_accounting_identity
  · exact highest_bid_allocation
  · exact truthful_efficiency
  · exact exact_payment_balance
  · exact price_specification
  · exact Server.all_programs
  · exact fun _ _ values attack time => Server.full_lifetime_privacy values attack time
  · exact Server.crash_discards_uncommitted
  · exact Server.committed_survives_crash
  · exact Server.commit_once
  · exact Server.ledger_conservation
  · exact Server.replay_consistent
  · exact Server.deadline
  · exact fun _ fair => Server.serves_settles fair
  · exact Server.fair_availability
  · intro fee rate commands i slots hf hr bound
    exact Server.cost_bound fee rate commands i hf hr slots bound
  · exact Server.permanent_outage
  · exact Server.honest_participant_execution
  · exact Server.timed_net_incentive
  · exact Server.positive_fee_breaks_participation

theorem certificate : Verification.Certificate bundle :=
  Verification.certify_append _ _ Auction.certificate extension_certificate
end Dovetail.Examples.Auction.Complete
