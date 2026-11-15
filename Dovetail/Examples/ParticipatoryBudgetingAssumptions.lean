import Dovetail.Examples.ParticipatoryBudgeting

/-! Raw implementation contracts, separate from proved voting and ledger properties.
The generic transfer theorem covers all finite elections; the report instantiates
these contracts at the concrete majority/minority fixture. -/
noncomputable section
namespace Dovetail.Examples.ParticipatoryBudgeting
open Institutions.ParticipatoryBudgeting Institutions.ParticipatoryBudgeting.Scenarios
open Protocol Verification
open scoped BigOperators

structure Platform (m : ℕ) where
  initial : State m
  handle : (c : Request m) → State m → State m × (api m).Reply c

abbrev Platform.service {m : ℕ} (p : Platform m) : Service (api m) :=
  Service.deterministic p.initial p.handle

def reference {n m : ℕ} (E : Election n m) : Platform m := ⟨E.initial, E.handle⟩

theorem platform_client_valid {n m : ℕ} (E : Election n m) (p : Platform m)
    (initial : p.initial = E.initial) (steps : ∀ c s, p.handle c s = E.handle c s)
    {X : Type} (client : Program (api m) X) :
    ∀ out ∈ (client.run p.service).support, E.Valid out.1 := by
  rcases p with ⟨start, handler⟩
  change start = E.initial at initial
  change ∀ c s, handler c s = E.handle c s at steps
  subst start
  have handlers : handler = E.handle := funext (fun c => funext (steps c))
  subst handler
  exact E.every_client_valid client

def premises : List (Premise (Platform 4)) := [
  ⟨"treasury/initial-state", "The actual initial outcome, ledger, cash and project credits equal the specified genesis state. Registry, costs and accepted scores are fixed model inputs.",
    fun p => p.initial = majority.initial⟩,
  ⟨"treasury/atomic-durable-steps", "Every actual call equals the specified atomic handler, including durable restart and fixed project credit accounts. This is raw operation conformance, not an assumption of fairness or ledger safety.",
    fun p => ∀ c s, p.handle c s = majority.handle c s⟩]

def conservationArgument : Argument (Platform 4) premises where
  name := "treasury/deployed-conservation"
  description := "Every adaptive randomized terminating client preserves cash plus actual credits on the supplied platform."
  dependencies := ["treasury/initial-state", "treasury/atomic-durable-steps"]
  known := by simp [premises]
  conclusion p := ∀ (X : Type) (client : Program (api 4) X),
    ∀ out ∈ (client.run p.service).support, out.1.cash + ∑ q, out.1.credit q = majority.budget
  proof p evidence := by
    have initial : p.initial = majority.initial := evidence premises[0] (by simp [premises]) (by simp [premises])
    have steps : ∀ c s, p.handle c s = majority.handle c s :=
      evidence premises[1] (by simp [premises]) (by simp [premises])
    intro X client out ho
    exact majority.ledger_conservation out.1 (platform_client_valid majority p initial steps client out ho)

def replayArgument : Argument (Platform 4) premises where
  name := "treasury/deployed-retry-rejection"
  description := "An already-paid project is rejected by the actual payment operation; this local property requires only step conformance."
  dependencies := ["treasury/atomic-durable-steps"]
  known := by simp [premises]
  conclusion p := ∀ (s : State 4) q, q ∈ s.paid → p.handle (.pay q) s = (s, false)
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = majority.handle c s :=
      evidence premises[1] (by simp [premises]) (by simp [premises])
    intro s q paid
    rw [steps]
    exact majority.replay_rejected q s paid

abbrev assurance : Assurance bundle where
  Subject := Platform 4
  premises := premises
  established := []
  arguments := [conservationArgument, replayArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨reference majority, ?_⟩
    intro p hp
    simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rfl
    · exact fun _ _ => rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def treasuryPackage : AssumptionPackage premises :=
  ⟨"atomic-durable-treasury", "Correct genesis and exact atomic durable operation conformance; no fairness conclusion is assumed.",
    ["treasury/initial-state", "treasury/atomic-durable-steps"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle := ⟨assurance, [treasuryPackage], by decide⟩
end Dovetail.Examples.ParticipatoryBudgeting
