import Dovetail.Mechanisms.Privacy
import Dovetail.Mechanisms.Equilibrium

/-! Two clients bid 0, 1 or 2 for one divisible bandwidth unit. Shares are
proportional to bids; zero demand leaves the unit idle. Each client values one
unit at 3 and pays its bid. Recommended bid 1 is Nash, not a value report.
This finite market explicitly excludes sybils and changes in demand value. -/
namespace Dovetail.Examples.UseCases.BandwidthMarket
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 2
abbrev Bid := Fin 3
abbrev Bids := Player → Bid

def settle (r : Player → Option Bid) : Bids := fun i => (r i).getD 0
def demand (out : Bids) : ℕ := ∑ i, (out i).val
def share (out : Bids) (i : Player) : ℚ := (out i).val / (demand out : ℚ)
def payoff (out : Bids) (i : Player) : ℚ := 3 * share out i - (out i).val

abbrev mechanism : Sealed 2 :=
  ⟨Unit, Bid, Bids, settle, fun _ out i => payoff out i, fun _ _ => .submit 1⟩

abbrev PureNash (out : Bids) : Prop := ∀ i alternative,
  payoff (Function.update out i alternative) i ≤ payoff out i

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Bidding the recommended amount is a Nash equilibrium of the bandwidth market. -/
theorem recommended_nash : mechanism.ReportNash := by
  change ∀ (_values : Player → Unit) (i : Player) (d : Option Bid),
    payoff (settle (Function.update (fun _ => some 1) i d)) i ≤ payoff (fun _ => 1) i
  decide +kernel

/-- Everyone bidding 1 is the unique pure Nash equilibrium. -/
theorem unique_pure_equilibrium : ∀ out : Bids, PureNash out ↔ out = fun _ => 1 := by decide +kernel

/-- Shares never exceed the unit capacity, and with positive total demand the whole unit is
allocated. -/
theorem capacity : ∀ out : Bids, (∑ i, share out i) ≤ 1 ∧
    (0 < demand out → ∑ i, share out i = 1) := by decide +kernel

/-- No client receives a negative share. -/
theorem no_negative_share : ∀ (out : Bids) (i : Player), 0 ≤ share out i := by decide +kernel

def wallet (out : Bids) (i : Player) : ℕ := 2 - (out i).val

/-- Money is conserved: wallets and revenue always hold 4 in total. -/
theorem accounting_identity : ∀ out : Bids, (∑ i, wallet out i) + demand out = 4 := by decide +kernel

/-- In the equilibrium where everyone bids 1, each client's utility is 1/2. -/
theorem equilibrium_participation : ∀ i : Player, payoff (fun _ => 1) i = 1 / 2 := by decide +kernel

/-- Raising both bids buys no extra bandwidth but burns more surplus. -/
theorem bid_escalation_hurts : ∀ i : Player,
    share (fun _ => 2) i = share (fun _ => 1) i ∧
      payoff (fun _ => 2) i < payoff (fun _ => 1) i := by decide +kernel

theorem payoff_bounded : ∀ (out : Bids) (i : Player), |payoff out i| ≤ 3 := by decide +kernel

noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => ())
  bound := 3
  bound_nonnegative := by norm_num
  utility_bounded _ out i := by
    change |(payoff out i : ℝ)| ≤ 3
    exact_mod_cast payoff_bounded out i
  substrate := "Two authenticated fixed-demand clients, each values a bandwidth unit at 3 and escrows 2; bids 0..2; absent bid zero; trusted divisible allocation and atomic debit; no sybils or fees."

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/recommended-pure-Nash", mechanism.ReportNash⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"incentives/unique-pure-equilibrium", ∀ out : Bids, PureNash out ↔ out = fun _ => 1⟩,
  ⟨"allocation/capacity-and-work-conservation", ∀ out : Bids, (∑ i, share out i) ≤ 1 ∧
    (0 < demand out → ∑ i, share out i = 1)⟩,
  ⟨"allocation/nonnegative-shares", ∀ (out : Bids) (i : Player), 0 ≤ share out i⟩,
  ⟨"payments/escrow-accounting-identity", ∀ out : Bids, (∑ i, wallet out i) + demand out = 4⟩,
  ⟨"participation/equilibrium-positive-surplus", ∀ i : Player, payoff (fun _ => 1) i = 1 / 2⟩,
  ⟨"boundary/bid-escalation-burns-surplus", ∀ i : Player,
    share (fun _ => 2) i = share (fun _ => 1) i ∧ payoff (fun _ => 2) i < payoff (fun _ => 1) i⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact recommended_nash
  · exact setup.nash_memory_incentive recommended_nash
  · exact unique_pure_equilibrium
  · exact capacity
  · exact no_negative_share
  · exact accounting_identity
  · exact equilibrium_participation
  · exact bid_escalation_hurts
end Dovetail.Examples.UseCases.BandwidthMarket
