import Dovetail.Examples.Bitcoin
import Dovetail.Protocol.Assumptions

noncomputable section
namespace Dovetail.Examples.Bitcoin
open Consensus.Bitcoin Verification
open scoped ENNReal

/-- Raw externally observed laws, without correctness proofs. Node primitives
and mining-race laws are deliberately separate; no node/race refinement is
smuggled into the subject. -/
structure Subject where
  primitives : Primitives
  nodeOutputs : ℕ → Protocol.Program api Unit → PMF Node
  raceOutcomes : (q : ℝ≥0∞) → q ≤ 1 → ℕ → ℕ → PMF ℕ

def premises : List (Premise Subject) := [
  ⟨"execution/verified-node-evaluator", "Actual final node-state laws agree with the typed evaluator, including rejection and complete replay, for every adaptive client at each fixed admission clock. This says nothing about completeness of Bitcoin rules or signature realization.",
    fun s => ∀ now program, s.nodeOutputs now program =
      (program.run (service s.primitives now)).map Prod.fst⟩,
  ⟨"mining/isolated-iid-fixed-difficulty-race", "Starting from a specified actual deficit, each discovery independently belongs to the pooled attacker with probability q; fixed difficulty, one common honest branch, ties count as success. The entire final-state law agrees with the absorbing walk. No mapping from observed confirmations or a delayed network is assumed proved.",
    fun s => ∀ q hq t z, s.raceOutcomes q hq t z = MiningRace.run q hq t z⟩]

def nodeArgument : Argument Subject premises where
  name := "deployment/utxo-supply-cap"
  description := "Every supported final state under every adaptive client satisfies the exact global satoshi bound, regardless of the script/hash parameter choices. No authorization theorem is claimed."
  dependencies := ["execution/verified-node-evaluator"]
  known := by simp [premises]
  conclusion s := ∀ now program out, out ∈ (s.nodeOutputs now program).support →
    balance out.state.utxo + initialSubsidy ≤ scheduledSupply
  proof s evidence := by
    have execution : ∀ now program, s.nodeOutputs now program =
        (program.run (service s.primitives now)).map Prod.fst :=
      evidence premises[0] (by simp [premises]) (by simp [premises])
    intro now program out h
    rw [execution] at h
    obtain ⟨result, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact every_program_supply_cap s.primitives now program result possible

def raceArgument : Argument Subject premises where
  name := "deployment/conditional-catchup-bound"
  description := "The actual race law satisfies the finite-horizon minority bound under its explicit execution-law premise and q < 1/2; this is not Bitcoin network common prefix."
  dependencies := ["mining/isolated-iid-fixed-difficulty-race"]
  known := by simp [premises]
  conclusion s := ∀ q (hq : q ≤ 1), q.toReal < 1 / 2 → ∀ t z,
    (s.raceOutcomes q hq t z 0).toReal ≤ (q.toReal / (1 - q.toReal)) ^ z
  proof s evidence := by
    have execution : ∀ q hq t z, s.raceOutcomes q hq t z = MiningRace.run q hq t z :=
      evidence premises[1] (by simp [premises]) (by simp [premises])
    intro q hq minority t z
    rw [execution]
    exact MiningRace.catchup_bound q hq minority t z

def reference : Subject where
  primitives := Scenarios.primitives
  nodeOutputs now program := (program.run (service Scenarios.primitives now)).map Prod.fst
  raceOutcomes := MiningRace.run

theorem reference_valid : ∀ p ∈ premises, p.holds reference := by
  intro p hp
  simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · intro now program; rfl
  · intro q hq t z; rfl

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"theory/supply-derived-from-schedule", "All branches accepted by the formal verifier obey the schedule; no economic, majority or collision-resistance premise is required for this monetary theorem.",
    ∀ p now blocks s, replay p now blocks = some s → balance s.utxo + initialSubsidy ≤ scheduledSupply,
    replay_supply_cap⟩]
  arguments := [nodeArgument, raceArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := ⟨reference, reference_valid⟩
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def nodePackage : AssumptionPackage premises :=
  ⟨"node-evaluator-realization", "Realization of the formal verifier's execution laws.",
    ["execution/verified-node-evaluator"], by decide, by simp [premises]⟩
def miningPackage : AssumptionPackage premises :=
  ⟨"isolated-minority-mining-model", "IID discoveries at fixed difficulty and known initial deficit. The q < 1/2 inequality remains explicit in the theorem.",
    ["mining/isolated-iid-fixed-difficulty-race"], by decide, by simp [premises]⟩
def assumptionAudit : AssumptionAudit bundle := ⟨assurance, [nodePackage, miningPackage], by decide⟩

end Dovetail.Examples.Bitcoin
