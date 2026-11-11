import Dovetail.Consensus.Bitcoin.MiningGrowth
import Dovetail.Consensus.Bitcoin.Scenarios
import Lean.Util.CollectAxioms
import Dovetail.Protocol.AuditBackend

/-! Positive finite coverage and failures of stronger claims. The network
fixtures use the explicitly synthetic Scenarios backend, not actual SHA mining. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace Dovetail.Tests.BitcoinMining
open Consensus.Bitcoin Mining
open scoped ENNReal

def start : Session 1 Unit := initialSession 1 ()

def growing (s : Session 1 Unit) : Plan 1 Unit Unit where
  before := []
  miner := 0
  candidate _ := Scenarios.makeBlock (s.views 0).state (UInt8.ofNat (s.views 0).state.headers.length)
  response _ _ := []
  remember _ _ := ()

def step := epoch Scenarios.primitives Scenarios.now growing
def s1 := (step start ()).1
def s2 := (step s1 ()).1
def s3 := (step s2 ()).1

theorem first_found : (step start ()).2 = true := by decide
theorem second_found : (step s1 ()).2 = true := by decide
theorem third_found : (step s2 ()).2 = true := by decide
theorem fourth_found : (step s3 ()).2 = true := by decide

/-- A nonzero finite horizon actually satisfies the local coverage premise. -/
theorem four_trials_covered : QueryCoverage Scenarios.primitives Scenarios.now growing 0 4 start := by
  change AdaptiveMining.FailureBound step 0 4 start
  refine ⟨?_, ?_⟩
  · rw [AdaptiveMining.failure_eq_zero step start (fun seed => by cases seed; exact first_found)]
  · intro seed
    cases seed
    change AdaptiveMining.FailureBound step 0 3 s1
    refine ⟨?_, ?_⟩
    · rw [AdaptiveMining.failure_eq_zero step s1 (fun seed => by cases seed; exact second_found)]
    · intro seed
      cases seed
      change AdaptiveMining.FailureBound step 0 2 s2
      refine ⟨?_, ?_⟩
      · rw [AdaptiveMining.failure_eq_zero step s2 (fun seed => by cases seed; exact third_found)]
      · intro seed
        cases seed
        change AdaptiveMining.FailureBound step 0 1 s3
        refine ⟨?_, fun _ => True.intro⟩
        rw [AdaptiveMining.failure_eq_zero step s3 (fun seed => by cases seed; exact fourth_found)]

def rejecting (_ : Session 1 Unit) : Plan 1 Unit Unit where
  before := []
  miner := 0
  candidate _ := Scenarios.overpaid
  response _ _ := []
  remember _ _ := ()

theorem invalid_candidate_is_not_a_discovery :
    (epoch Scenarios.primitives Scenarios.now rejecting start ()).2 = false := by decide

theorem rejected_trial_keeps_nodes :
    (epoch Scenarios.primitives Scenarios.now rejecting start ()).1.views = start.views := by
  funext i
  fin_cases i <;> decide

def rushing (_ : Session 1 Unit) : Plan 1 Unit Unit where
  before := []
  miner := 0
  candidate _ := Scenarios.blockA
  response _ _ := [(1, [Scenarios.blockB])]
  remember _ _ := ()

/-- Complete dissemination and increased work still permit competing tied tips. -/
theorem complete_delivery_does_not_force_tip_agreement :
    let out := (epoch Scenarios.primitives Scenarios.now rushing start ()).1
    (out.views 0).chain = [Scenarios.blockA] ∧
    (out.views 1).chain = [Scenarios.blockB] ∧
    (out.views 0).chain ≠ (out.views 1).chain := by decide

/-- A valid mined branch delivered only to its miner does not grow its peer. -/
theorem selective_delivery_misses_peer :
    let out := deliveries Scenarios.primitives Scenarios.now [(0, [Scenarios.blockA])] start.views
    (out 0).chain = [Scenarios.blockA] ∧ initialState.work < (out 0).state.work ∧
      (out 1).chain = [] ∧ (out 1).state.work = initialState.work := by decide

def fairTrial (n : ℕ) (seed : Bool) : ℕ × Bool :=
  (n + AdaptiveMining.indicator seed, seed)

theorem fair_trial_failure_fraction (n : ℕ) : AdaptiveMining.failure fairTrial n = 1 / 2 := by
  rw [AdaptiveMining.failure_fraction]
  have hc : Sampling.count (fun seed => (fairTrial n seed).2) false = 1 := by
    change Sampling.count (fun seed : Bool => seed) false = 1
    decide
  rw [hc]
  norm_num

theorem fair_trial_finite_coverage (t n : ℕ) :
    AdaptiveMining.FailureBound fairTrial (1 / 2) t n := by
  induction t generalizing n with
  | zero => trivial
  | succ t ih => exact ⟨by rw [fair_trial_failure_fraction], fun seed => ih _⟩

#print axioms Mining.chainwork_lower_tail
#print axioms Mining.quarter_rate
end Dovetail.Tests.BitcoinMining

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if (`Dovetail.Tests.BitcoinMining).isPrefixOf name && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected mining regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Bitcoin mining regression audit passed for {checked} declarations."
