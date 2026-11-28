import Dovetail.Mechanisms.Privacy
import Dovetail.Mechanisms.Sealed

/-! Fixed-price exchange between buyer 0 and seller 1. Both authenticate and
pre-escrow their asset (four currency units, respectively one item). The trusted
service exchanges at price 2 iff both accept. Missing messages reject trade.
The price is independent of reports. Midpoint pricing is included as a proved
counterexample, and the fixed-price mechanism deliberately sacrifices efficiency. -/
namespace Dovetail.Examples.UseCases.BilateralTrade
open Mechanisms
abbrev Player := Fin 2
abbrev Value := Fin 5
abbrev Reports := Player → Option Value

def trade (r : Reports) : Bool :=
  match r 0, r 1 with
  | some bid, some ask => decide (2 ≤ bid.val ∧ ask.val ≤ 2)
  | _, _ => false

def payoff (value : Value) (out : Bool) (i : Player) : ℚ :=
  if out then if i = 0 then (value.val : ℚ) - 2 else 2 - value.val else 0

abbrev mechanism : Sealed 2 :=
  ⟨Value, Value, Bool, trade, fun values out i => payoff (values i) out i,
    fun _ value => .submit value⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Reporting one's true value is a dominant strategy for buyer and seller: no alternative report,
including abstaining, gives more. -/
theorem local_dominance : ∀ (value : Value) (r : Reports) (i : Player) (d : Option Value),
    payoff value (trade (Function.update r i d)) i ≤
      payoff value (trade (Function.update r i (some value))) i := by decide +kernel

/-- The bilateral-trade mechanism is dominant-strategy truthful. -/
theorem dominant : mechanism.Dominant := fun values r i d => local_dominance (values i) r i d

/-- The bilateral-trade mechanism is individually rational: truthful traders never end with
negative utility. -/
theorem participation : mechanism.IndividuallyRational := by
  change ∀ (values : Player → Value) (i : Player),
    0 ≤ payoff (values i) (trade (fun j => some (values j))) i
  decide +kernel

def buyerMoney (out : Bool) : ℕ := if out then 2 else 4
def sellerMoney (out : Bool) : ℕ := if out then 2 else 0
def buyerItem (out : Bool) : ℕ := if out then 1 else 0
def sellerItem (out : Bool) : ℕ := if out then 0 else 1

/-- Money (4) and the item (1) are conserved between buyer and seller. -/
theorem accounting_identity : ∀ out : Bool,
    buyerMoney out + sellerMoney out = 4 ∧ buyerItem out + sellerItem out = 1 := by decide +kernel

/-- Trade happens only if both submit, the buyer bids at least 2 and the seller asks at most 2. -/
theorem voluntary : ∀ r : Reports, trade r = true →
    ∃ bid ask, r 0 = some bid ∧ r 1 = some ask ∧ ask.val ≤ 2 ∧ 2 ≤ bid.val := by decide +kernel

def midpointBuyer (value bid ask : Value) : ℚ :=
  if ask ≤ bid then (value.val : ℚ) - ((bid.val : ℚ) + ask.val) / 2 else 0

/-- A midpoint-price rule, which this mechanism does not use, would be manipulable: a buyer with
value 4 gains by bidding 1 instead of 4. -/
theorem midpoint_manipulable : midpointBuyer 4 1 0 > midpointBuyer 4 4 0 := by decide +kernel

def missedGains : Player → Value := ![1, 0]
/-- Some mutually beneficial trades are missed: on `missedGains` the buyer values the item above
the seller, yet no trade happens. -/
theorem inefficient : trade (fun i => some (missedGains i)) = false ∧
    (missedGains 1).val < (missedGains 0).val := by decide +kernel

theorem payoff_bounded : ∀ (value : Value) (out : Bool) (i : Player), |payoff value out i| ≤ 2 := by
  decide +kernel

noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Value))
  bound := 2
  bound_nonnegative := by norm_num
  utility_bounded values out i := by
    change |(payoff _ out i : ℝ)| ≤ 2
    exact_mod_cast payoff_bounded (values i) out i
  substrate := "Two authenticated traders; buyer escrows 4 and seller escrows one deliverable item; trusted atomic exchange at externally fixed price 2; values/costs 0..4; two enabled rounds; no fees."

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/posted-price-dominance", mechanism.Dominant⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"participation/both-traders-IR", mechanism.IndividuallyRational⟩,
  ⟨"settlement/money-and-item-accounting-identity", ∀ out : Bool,
    buyerMoney out + sellerMoney out = 4 ∧ buyerItem out + sellerItem out = 1⟩,
  ⟨"settlement/both-accept-price", ∀ r : Reports, trade r = true →
    ∃ bid ask, r 0 = some bid ∧ r 1 = some ask ∧ ask.val ≤ 2 ∧ 2 ≤ bid.val⟩,
  ⟨"boundary/midpoint-price-manipulation", midpointBuyer 4 1 0 > midpointBuyer 4 4 0⟩,
  ⟨"boundary/posted-price-misses-gains", trade (fun i => some (missedGains i)) = false ∧
    (missedGains 1).val < (missedGains 0).val⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dominant
  · exact setup.memory_incentive dominant
  · exact participation
  · exact accounting_identity
  · exact voluntary
  · exact midpoint_manipulable
  · exact inefficient
end Dovetail.Examples.UseCases.BilateralTrade
