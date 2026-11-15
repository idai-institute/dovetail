import Dovetail.Mechanisms.Privacy
import Dovetail.Mechanisms.Equilibrium

/-! Three mandatory unit traffic demands choose road A or B. Road A has latency
k with k users; road B has constant latency 3. A marginal-externality toll k-1 on
A makes every pure equilibrium minimize aggregate latency. This is a simultaneous
routing game, not a convergence theorem for dynamic route selection. -/
namespace Dovetail.Examples.UseCases.CongestionRouting
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 3
abbrev Routes := Player → Bool

def countA (out : Routes) : ℕ := ∑ i, if out i then 1 else 0
def latency (out : Routes) (i : Player) : ℕ := if out i then countA out else 3
def toll (out : Routes) (i : Player) : ℕ := if out i then countA out - 1 else 0
def cost (priced : Bool) (out : Routes) (i : Player) : ℕ :=
  latency out i + if priced then toll out i else 0
def totalLatency (out : Routes) : ℕ := ∑ i, latency out i

def settle (r : Player → Option Bool) : Routes := fun i => (r i).getD false
def recommended : Routes := ![true, true, false]
abbrev mechanism : Sealed 3 :=
  ⟨Unit, Bool, Routes, settle, fun _ out i => -(cost true out i : ℚ),
    fun i _ => .submit (recommended i)⟩

abbrev PureNash (priced : Bool) (out : Routes) : Prop := ∀ i alternative,
  cost priced out i ≤ cost priced (Function.update out i alternative) i

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem recommended_nash : mechanism.ReportNash := by
  change ∀ (_values : Player → Unit) (i : Player) (d : Option Bool),
    -(cost true (settle (Function.update (fun j => some (recommended j)) i d)) i : ℚ) ≤
      -(cost true recommended i : ℚ)
  decide +kernel

theorem priced_equilibria_efficient : ∀ out : Routes, PureNash true out →
    ∀ alternative : Routes, totalLatency out ≤ totalLatency alternative := by decide +kernel

theorem optimum_cost : totalLatency recommended = 7 ∧ ∀ out : Routes, 7 ≤ totalLatency out := by
  decide +kernel

theorem untolled_congestion : PureNash false (fun _ => true) ∧
    totalLatency (fun _ => true) = 9 := by decide +kernel

def driverBalance (out : Routes) (i : Player) : ℕ := 5 - toll out i
def operatorBalance (out : Routes) : ℕ := ∑ i, toll out i

theorem accounting_identity : ∀ out : Routes, (∑ i, driverBalance out i) + operatorBalance out = 15 := by
  decide +kernel

theorem cost_bounded : ∀ (out : Routes) (i : Player), |(-(cost true out i : ℚ))| ≤ 5 := by
  decide +kernel

noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => ())
  bound := 5
  bound_nonnegative := by norm_num
  utility_bounded _ out i := by
    dsimp only [mechanism]
    exact_mod_cast cost_bounded out i
  substrate := "Three authenticated mandatory unit traffic demands; A latency equals load, B latency 3; default road B; trusted simultaneous routing and toll collection; drivers escrow 5 each; no extra fees."

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/recommended-pure-Nash", mechanism.ReportNash⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"welfare/all-priced-equilibria-optimal", ∀ out : Routes, PureNash true out →
    ∀ alternative : Routes, totalLatency out ≤ totalLatency alternative⟩,
  ⟨"welfare/minimum-latency-seven", totalLatency recommended = 7 ∧ ∀ out : Routes, 7 ≤ totalLatency out⟩,
  ⟨"payments/toll-accounting-identity", ∀ out : Routes,
    (∑ i, driverBalance out i) + operatorBalance out = 15⟩,
  ⟨"boundary/untolled-inefficient-equilibrium", PureNash false (fun _ => true) ∧
    totalLatency (fun _ => true) = 9⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact recommended_nash
  · exact setup.nash_memory_incentive recommended_nash
  · exact priced_equilibria_efficient
  · exact optimum_cost
  · exact accounting_identity
  · exact untolled_congestion
end Dovetail.Examples.UseCases.CongestionRouting
