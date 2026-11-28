import Dovetail.Examples.AuctionComplete
import Dovetail.Protocol.Assurance

/-! The deployment subject supplies physical/platform operations. Its contracts
remain external obligations until a particular implementation supplies proofs.
Conditional arguments use those operations, rather than merely attaching prose
assumptions to the already-verified ideal model. -/
noncomputable section
namespace Dovetail.Examples.Auction.Complete
open scoped BigOperators Classical

structure Platform where
  append : List Server.Request → Server.Request → List Server.Request
  restart : List Server.Request → List Server.Request
  route : Player → Action → Player × Action
  observe : Server.State → Player → arena.View 0
  balances : Server.Snapshot → Server.Ledger
  elapsed : List Server.Command → ℕ

structure Deployment where
  platform : Platform
  faults : Fin 3 → List Server.Interruption
  actions : Fin 3 → Player → Action
  delayBound : ℕ
  slotDuration : ℕ

def authentic (d : Deployment) : Prop := ∀ i a, d.platform.route i a = (i, a)
def durable (d : Deployment) : Prop :=
  (∀ log request, d.platform.append log request = log ++ [request]) ∧
  (∀ log, d.platform.restart log = log)
def sealed (d : Deployment) : Prop := ∀ s i, d.platform.observe s i = Server.reply s i
def escrow (d : Deployment) : Prop := ∀ s, d.platform.balances s = s.ledger
def available (d : Deployment) : Prop :=
  (∀ k, (d.faults k).length ≤ d.delayBound) ∧
  d.platform.elapsed (Server.session d.faults d.actions) ≤
    (Server.session d.faults d.actions).length * d.slotDuration

def premises : List (Verification.Premise Deployment) := [
  ⟨"authenticated-ports", "The platform binds every request to its actual bidder and preserves the payload.", authentic⟩,
  ⟨"atomic-durable-storage", "Successful append is atomic and durable; recovery retains every committed log entry.", durable⟩,
  ⟨"sealed-server-observations", "The trusted server exports only each bidder's declared view, including the public result.", sealed⟩,
  ⟨"collectible-escrow", "The platform's spendable escrow balances agree with the materialized ledger; physical delivery is separate.", escrow⟩,
  ⟨"bounded-service-windows", "Authenticated batch delivery and recovery supply bounded successful windows and bounded command-slot duration.", available⟩]

/-- An implementation operation whose behavior is supplied by the deployment. -/
def deployedExecute (d : Deployment) (s : Server.State) (request : Server.Request) : Server.State :=
  let log := d.platform.append (d.platform.restart s.durable) request
  ⟨log, none, some (Server.replay log), true⟩

def deployedStep (d : Deployment) (s : Server.State) : Server.Command → Server.State
  | .prepare request => Server.prepare s request
  | .commit => if s.online then
      match s.pending with
      | none => s
      | some request =>
        let log := d.platform.append s.durable request
        ⟨log, none, some (Server.replay log), true⟩
    else s
  | .crash => Server.crash s
  | .recover =>
      let log := d.platform.restart s.durable
      ⟨log, none, some (Server.replay log), true⟩
  | .idle => s

def deployedRun (d : Deployment) (s : Server.State) (commands : List Server.Command) : Server.State :=
  commands.foldl (deployedStep d) s

theorem deployed_step_agreement (d : Deployment) (storage : durable d)
    (s : Server.State) (command : Server.Command) : deployedStep d s command = Server.step s command := by
  cases command <;> simp [deployedStep, Server.step, Server.commit, Server.recover, storage.1, storage.2]
  rfl

theorem deployed_run_agreement (d : Deployment) (storage : durable d)
    (s : Server.State) (commands : List Server.Command) : deployedRun d s commands = Server.run s commands := by
  unfold deployedRun Server.run
  have eq : deployedStep d = Server.step := funext fun s => funext fun command =>
    deployed_step_agreement d storage s command
  rw [eq]

def storageArgument : Verification.Argument Deployment premises where
  name := "deployment/auction-transition"
  description := "The actual platform append/restart operations implement the auction transition."
  dependencies := ["atomic-durable-storage"]
  known := by simp [premises]
  conclusion d := ∀ s request, Server.project (deployedExecute d s request) =
    transition (Server.project s) request.1 request.2
  proof d evidence := by
    have storage : durable d := evidence (premises[1]) (by simp [premises]) (by simp [premises])
    intro s request
    simpa [deployedExecute, storage.1, storage.2, Server.execute, Server.prepare, Server.recover,
      Server.commit] using Server.execute_projects s request

def authenticationArgument : Verification.Argument Deployment premises where
  name := "deployment/authenticated-delivery"
  description := "A routed request cannot overwrite another authenticated bidder's buffer slot."
  dependencies := ["authenticated-ports"]
  known := by simp [premises]
  conclusion d := ∀ buffer i j payload, j ≠ i →
    Server.deliver buffer (d.platform.route i payload).1 (d.platform.route i payload).2 j = buffer j
  proof d evidence := by
    have auth : authentic d := evidence (premises[0]) (by simp [premises]) (by simp [premises])
    intro buffer i j payload different
    rw [auth i payload]
    exact Server.port_isolation buffer i j different payload

def observationArgument : Verification.Argument Deployment premises where
  name := "deployment/observation-boundary"
  description := "The platform exports exactly the view used by the privacy simulation."
  dependencies := ["sealed-server-observations"]
  known := by simp [premises]
  conclusion d := ∀ s t i, view (Server.project s) i = view (Server.project t) i →
    d.platform.observe s i = d.platform.observe t i
  proof d evidence := by
    have secrecy : sealed d := evidence (premises[2]) (by simp [premises]) (by simp [premises])
    intro s t i same
    rw [secrecy s i, secrecy t i]
    exact same

def escrowArgument : Verification.Argument Deployment premises where
  name := "deployment/escrow-conservation"
  description := "The platform's escrow balances conserve all twelve funded units."
  dependencies := ["collectible-escrow"]
  known := by simp [premises]
  conclusion d := ∀ s : Server.State,
    (d.platform.balances (Server.replay s.durable)).seller +
      ∑ i, (d.platform.balances (Server.replay s.durable)).bidder i = 12
  proof d evidence := by
    have balances : escrow d := evidence (premises[3]) (by simp [premises]) (by simp [premises])
    intro s
    rw [balances]
    exact Server.ledger_conservation s

def deadlineArgument : Verification.Argument Deployment premises where
  name := "deployment/physical-deadline"
  description := "Settlement completes within the declared real-time delivery/recovery budget."
  dependencies := ["atomic-durable-storage", "bounded-service-windows"]
  known := by simp [premises]
  conclusion d :=
    (Server.project (deployedRun d Server.initial (Server.session d.faults d.actions))).clock = 3 ∧
      d.platform.elapsed (Server.session d.faults d.actions) ≤
        3 * (d.delayBound + 3) * d.slotDuration
  proof d evidence := by
    have bounds : available d := evidence (premises[4]) (by simp [premises]) (by simp [premises])
    have storage : durable d := evidence (premises[1]) (by simp [premises]) (by simp [premises])
    rw [deployed_run_agreement d storage]
    exact ⟨(Server.deadline d.faults d.actions d.delayBound bounds.1).1,
      bounds.2.trans (Server.physical_deadline d.faults d.actions d.delayBound d.slotDuration bounds.1)⟩


/-- A mathematical reference platform witnesses that the external contracts are
jointly satisfiable. It does not identify an installed physical storage/payment system. -/
def referencePlatform : Platform where
  append log request := log ++ [request]
  restart log := log
  route i payload := (i, payload)
  observe := Server.reply
  balances := Server.Snapshot.ledger
  elapsed := List.length

def referenceDeployment : Deployment :=
  ⟨referencePlatform, fun _ => [], fun _ _ => .silence, 0, 1⟩

theorem premises_satisfiable : ∀ premise ∈ premises, premise.holds referenceDeployment := by
  intro premise member
  simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ => rfl
  · exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · exact fun _ _ => rfl
  · exact fun _ => rfl
  · exact ⟨fun _ => le_rfl, by simp [referenceDeployment, referencePlatform]⟩

abbrev assurance : Verification.Assurance bundle where
  Subject := Deployment
  premises := premises
  established := [
    ⟨"local-program-semantics", "Independent bidder programs execute the proved honest auction.",
      ∀ values, Protocol.Processes.run arena values bidderProcess service processActivation 3 =
        PMF.pure (planHistory (recommendations values) 3, fun _ => ()), honest_process_execution⟩,
    ⟨"symbolic-auction-mechanism", "Truthful dominance is symbolic in bidder count and monetary units.",
      ∀ n (r : AuctionMechanism.Reports n) i value deviation,
      AuctionMechanism.utility value (Function.update r i deviation) i ≤
        AuctionMechanism.utility value (Function.update r i (some value)) i,
      fun _ => AuctionMechanism.truthful_dominant⟩,
    ⟨"durable-server-refinement", "Every interface program agrees with the abstract service.",
      ∀ p : Protocol.Program roundInterface Unit,
      (p.run Server.service).map (fun out => (Server.project out.1, out.2)) = p.run roundService,
      Server.all_programs⟩,
    ⟨"disclosure-simulation", "Full-lifetime observation and memory simulation for arbitrary coalitions.",
      fullPrivacy, fun _ _ values attack time => Disclosure.full_lifetime_simulation values attack time⟩,
    ⟨"crash-recovery-atomicity", "Crashes discard uncommitted work without changing the durable outcome.",
      ∀ s request, Server.project (Server.recover (Server.crash (Server.prepare s request))) = Server.project s,
      Server.crash_discards_uncommitted⟩]
  arguments := [storageArgument, authenticationArgument, observationArgument, escrowArgument, deadlineArgument]
  unique_premises := by decide
  unique_established := by decide
  unique_arguments := by decide
  disjoint_names := by decide
  inhabited := ⟨referenceDeployment, premises_satisfiable⟩
  -- keep: The model certificate is unconditional: its deployment guarantees themselves
  -- quantify over the necessary contracts. No physical installation is certified.
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate
end Dovetail.Examples.Auction.Complete
