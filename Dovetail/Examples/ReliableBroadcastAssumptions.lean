import Dovetail.Examples.ReliableBroadcast
import Dovetail.Consensus.ReliableBroadcast.Fairness
import Dovetail.Protocol.Assumptions

/-! Typed assumptions about a raw observed execution. The subject does NOT carry
an execution proof: conformance to authenticated links and persistent honest
local code is a separately registered, bannable premise. Fairness predicates talk
only about scheduled enabled tasks, never about the conclusions being proved. -/
noncomputable section
namespace Dovetail.Examples.ReliableBroadcast
set_option maxRecDepth 32768
open Consensus.ReliableBroadcast
open Verification

structure Subject where
  config : Config 4 Bool
  state : ℕ → State 4 Bool
  action : ℕ → Action 4 Bool

def conforms (s : Subject) : Prop :=
  s.state 0 = initial ∧ ∀ t, s.state (t + 1) = step s.config (s.state t) (s.action t)

def deliveryFair (s : Subject) : Prop := ∀ a t,
  (∀ u, t ≤ u → deliveryTask a = true ∧ Enabled s.config (s.state u) a) →
    ∃ u, t ≤ u ∧ s.action u = a

def processingFair (s : Subject) : Prop := ∀ a t,
  (∀ u, t ≤ u → localTask a = true ∧ Enabled s.config (s.state u) a) →
    ∃ u, t ≤ u ∧ s.action u = a

def Subject.execution (s : Subject) (laws : conforms s) : Run s.config :=
  ⟨s.state, s.action, laws.1, laws.2⟩

def premises : List (Premise Subject) := [
  ⟨"execution/authenticated-persistent-transitions",
    "The raw execution starts empty and follows the executable guards: one common configuration and session, authenticated identities, honest code and persistent local state. This is an implementation-conformance obligation, not a claim that a physical network has been verified.", conforms⟩,
  ⟨"membership/byzantine-bound", "The static faulty set has at most f identities and n > 3f.", fun s => Resilient s.config⟩,
  ⟨"network/eventual-honest-delivery", "Each continuously pending authenticated honest-to-honest message delivery task is eventually scheduled. Faulty senders have no delivery obligation.", deliveryFair⟩,
  ⟨"participants/fair-local-processing", "Each continuously enabled honest local task is eventually scheduled. No clock or upper delay bound is assumed.", processingFair⟩,
  ⟨"sender/honest", "The designated source is outside the static faulty set.", fun s => s.config.sender ∉ s.config.faults⟩,
  ⟨"input/public-validity", "The source input passes the common, deterministic, state-independent validation predicate.", fun s => s.config.valid s.config.input = true⟩]

def agreementArgument : Argument Subject premises where
  name := "broadcast/agreement"
  description := "Honest acceptances at any two times agree; no network or processor fairness is required."
  dependencies := ["execution/authenticated-persistent-transitions", "membership/byzantine-bound"]
  known := by simp [premises]
  conclusion s := Properties.Agreement (↑(honest s.config) : Set (Fin 4)) (fun state i => state.delivered i) s.state
  proof s evidence := by
    have laws : conforms s := evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have bound : Resilient s.config := evidence (premises[1]) (by simp [premises]) (by simp [premises])
    exact cross_time_agreement s.config bound (s.execution laws)

def totalityArgument : Argument Subject premises where
  name := "broadcast/totality"
  description := "One acceptance eventually propagates to every honest recipient, including with a faulty source."
  dependencies := ["execution/authenticated-persistent-transitions", "membership/byzantine-bound",
    "network/eventual-honest-delivery", "participants/fair-local-processing"]
  known := by simp [premises]
  conclusion s := ∀ t i v, (s.state t).delivered i = some v →
    ∃ u, t ≤ u ∧ ∀ j ∈ honest s.config, (s.state u).delivered j = some v
  proof s evidence := by
    have laws : conforms s := evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have bound : Resilient s.config := evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have network : deliveryFair s := evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have processors : processingFair s := evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have fair : Fair (s.execution laws) := (fair_iff_parts _).mpr ⟨network, processors⟩
    exact totality s.config bound (s.execution laws) fair

def validityArgument : Argument Subject premises where
  name := "broadcast/honest-source-validity"
  description := "A valid input from an honest source eventually reaches every honest recipient."
  dependencies := ["execution/authenticated-persistent-transitions", "membership/byzantine-bound",
    "network/eventual-honest-delivery", "participants/fair-local-processing", "sender/honest", "input/public-validity"]
  known := by simp [premises]
  conclusion s := ∃ t, ∀ i ∈ honest s.config, (s.state t).delivered i = some s.config.input
  proof s evidence := by
    have laws : conforms s := evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have bound : Resilient s.config := evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have network : deliveryFair s := evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have processors : processingFair s := evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have source : s.config.sender ∉ s.config.faults := evidence (premises[4]) (by simp [premises]) (by simp [premises])
    have input : s.config.valid s.config.input = true := evidence (premises[5]) (by simp [premises]) (by simp [premises])
    exact validity s.config bound (s.execution laws) ((fair_iff_parts _).mpr ⟨network, processors⟩) source input

def reference : Subject :=
  ⟨Scenarios.correct, (fairRun Scenarios.correct).state, (fairRun Scenarios.correct).action⟩

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"mathematics/reliable-broadcast-contract", "The full symbolic contract is proved in Lean for every resilient configuration.",
    ∀ (n : ℕ) (Value : Type) [DecidableEq Value] (C : Config n Value), Resilient C → Correct C,
    fun _ _ _ C bound => Consensus.ReliableBroadcast.correct C bound⟩]
  arguments := [agreementArgument, totalityArgument, validityArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨reference, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(fairRun Scenarios.correct).initial_eq, (fairRun Scenarios.correct).step_eq⟩
    · decide
    · exact ((fair_iff_parts (fairRun Scenarios.correct)).mp (fairRun_fair Scenarios.correct)).1
    · exact ((fair_iff_parts (fairRun Scenarios.correct)).mp (fairRun_fair Scenarios.correct)).2
    · decide
    · decide
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def machinePackage : AssumptionPackage premises where
  name := "authenticated-resilient-machine"
  description := "Execution follows the authenticated persistent transition rules with n > 3f and at most f faults."
  members := ["execution/authenticated-persistent-transitions", "membership/byzantine-bound"]
  unique_members := by decide
  known := by simp [premises]
def deliveryPackage : AssumptionPackage premises where
  name := "reliable-honest-channels"
  description := "Eventual delivery of honest multicasts, without deadlines or help from faulty parties."
  members := ["network/eventual-honest-delivery"]
  unique_members := by decide
  known := by simp [premises]
def processingPackage : AssumptionPackage premises where
  name := "responsive-honest-participants"
  description := "Weak fairness for honest local computation and processing."
  members := ["participants/fair-local-processing"]
  unique_members := by decide
  known := by simp [premises]
def sourcePackage : AssumptionPackage premises where
  name := "honest-valid-source"
  description := "Needed for unconditional eventual delivery; unnecessary for agreement or conditional totality."
  members := ["sender/honest", "input/public-validity"]
  unique_members := by decide
  known := by simp [premises]
def livePackage : AssumptionPackage premises :=
  AssumptionPackage.combine "asynchronous-progress" "Reliable honest channels and fair honest processing."
    deliveryPackage processingPackage (by decide)

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [machinePackage, deliveryPackage, processingPackage, sourcePackage, livePackage], by decide⟩
end Dovetail.Examples.ReliableBroadcast
