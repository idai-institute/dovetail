import Dovetail.Mechanisms.Privacy
import Dovetail.Mechanisms.Supported
import Dovetail.Mechanisms.Execution
import Dovetail.Sampling

/-! Two observers receive a common binary signal, uniformly false or true. Each
is paid one unit if both submit the same signal. Truth is a best response on this
explicit perfectly correlated prior, but uninformative pooling also earns the
maximum reward. Agreement payments do not uniquely elicit information. -/
namespace Dovetail.Examples.UseCases.PeerPrediction
open Mechanisms
abbrev Player := Fin 2
abbrev Reports := Player → Option Bool

def agrees (r : Reports) : Bool := match r 0, r 1 with
  | some a, some b => a == b
  | _, _ => false

def reward (out : Bool) : ℚ := if out then 1 else 0
abbrev mechanism : Sealed 2 :=
  ⟨Bool, Bool, Bool, agrees, fun _ out _ => reward out, fun _ signal => .submit signal⟩
abbrev poolingMechanism : Sealed 2 :=
  ⟨Bool, Bool, Bool, agrees, fun _ out _ => reward out, fun _ _ => .submit false⟩

noncomputable def prior : PMF mechanism.arena.Types :=
  (PMF.uniformOfFintype Bool).map (fun signal => fun _ => signal)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem diagonal_best_response : ∀ signal : Bool, mechanism.ReportNashAt (fun _ => signal) := by
  change ∀ (signal : Bool) (i : Player) (d : Option Bool),
    reward (agrees (Function.update (fun _ => some signal) i d)) ≤ reward (agrees (fun _ => some signal))
  decide +kernel

theorem prior_best_response : ∀ values ∈ prior.support, mechanism.ReportNashAt values := by
  intro values supported
  obtain ⟨signal, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact diagonal_best_response signal

theorem pooling_nash : poolingMechanism.ReportNash := by
  change ∀ (_values : Player → Bool) (i : Player) (d : Option Bool),
    reward (agrees (Function.update (fun _ => some false) i d)) ≤ reward (agrees (fun _ => some false))
  decide +kernel

def sponsor (out : Bool) : ℕ := if out then 0 else 2
def credit (out : Bool) : ℕ := if out then 1 else 0

theorem funded_rewards : ∀ out : Bool, sponsor out + credit out + credit out = 2 := by decide +kernel

theorem reward_bound : ∀ out : Bool, |reward out| ≤ 1 := by decide +kernel

noncomputable def setup : mechanism.Setup where
  prior := prior
  bound := 1
  bound_nonnegative := by norm_num
  utility_bounded _ out _ := by
    change |(reward out : ℝ)| ≤ 1
    exact_mod_cast reward_bound out
  substrate := "Two authenticated observers see the same uniformly random bit; sponsor escrows 2; both matching submitted reports receive 1; trusted sealed collection and atomic payment; no independent ground truth or verification."

noncomputable def poolingSetup : poolingMechanism.Setup where
  prior := (PMF.uniformOfFintype Bool).map (fun signal => fun _ => signal)
  bound := 1
  bound_nonnegative := by norm_num
  utility_bounded _ out _ := by
    change |(reward out : ℝ)| ≤ 1
    exact_mod_cast reward_bound out
  substrate := setup.substrate

theorem pooling_actual_payoff (values : mechanism.arena.Types) (i : Player) :
    (mechanism.arena.run values (mechanism.fixedProfile (fun _ => .submit false)) mechanism.service 2).map
      (fun h => mechanism.terminalUtility values (History.current h) i) = PMF.pure 1 := by
  rw [mechanism.fixed_utility_law]
  rfl

/-- Truth is not an ex-post best response on the excluded opposite-signal types. -/
theorem correlation_matters :
    reward (agrees ![some false, some false]) > reward (agrees ![some true, some false]) := by decide +kernel

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/truth-best-response-on-prior-support", ∀ values ∈ prior.support, mechanism.ReportNashAt values⟩,
  ⟨"incentives/supported-arbitrary-memory-deviations", setup.SupportedMemoryIncentive⟩,
  ⟨"payments/sponsor-inclusive-accounting-identity", ∀ out : Bool, sponsor out + credit out + credit out = 2⟩,
  ⟨"boundary/uninformative-equilibrium", poolingMechanism.ReportNash⟩,
  ⟨"boundary/pooling-arbitrary-memory-stable", poolingSetup.MemoryIncentive⟩,
  ⟨"boundary/actual-pooling-maximum-reward", ∀ values i,
    (mechanism.arena.run values (mechanism.fixedProfile (fun _ => .submit false)) mechanism.service 2).map
      (fun h => mechanism.terminalUtility values (History.current h) i) = PMF.pure 1⟩,
  ⟨"boundary/correlation-assumption-essential",
    reward (agrees ![some false, some false]) > reward (agrees ![some true, some false])⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prior_best_response
  · exact setup.supported_memory_incentive prior_best_response
  · exact funded_rewards
  · exact pooling_nash
  · exact poolingSetup.nash_memory_incentive pooling_nash
  · exact pooling_actual_payoff
  · exact correlation_matters
end Dovetail.Examples.UseCases.PeerPrediction
