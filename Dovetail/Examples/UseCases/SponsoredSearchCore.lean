import Dovetail.Mechanisms.Sealed

/-! Three enrolled advertisers compete for slots with click weights 2 and 1.
VCG payments are externalities: the top advertiser pays second bid + third bid,
the second pays third bid. GSP is a separate counterexample payment rule.
Silence means bid zero; zero bidders can receive a free slot. -/
namespace Dovetail.Examples.UseCases.SponsoredSearch
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 3
abbrev Value := Fin 5
abbrev Reports := Player → Option Value
abbrev Bids := Player → Value
abbrev Allocation := Player → Fin 3
abbrev Outcome := Allocation × (Player → Fin 9)

def otherA (i : Player) : Player := if i = 0 then 1 else 0
def otherB (i : Player) : Player := if i = 2 then 1 else 2

def ahead (b : Bids) (i j : Player) : Bool := decide (b j < b i ∨ (b j = b i ∧ i < j))
def clicks (b : Bids) (i : Player) : Fin 3 :=
  if ahead b i (otherA i) && ahead b i (otherB i) then 2
  else if ahead b i (otherA i) || ahead b i (otherB i) then 1 else 0

def charge (b : Bids) (i : Player) : ℕ :=
  if clicks b i = 2 then (b (otherA i)).val + (b (otherB i)).val
  else if clicks b i = 1 then min (b (otherA i)).val (b (otherB i)).val else 0

/-- Every advertiser's charge is below 9. -/
theorem charge_bounded (b : Bids) (i : Player) : charge b i < 9 := by
  have h := (b (otherA i)).isLt
  have h' := (b (otherB i)).isLt
  unfold charge
  split
  · omega
  · split <;> omega

def settleBids (b : Bids) : Outcome := (clicks b, fun i => ⟨charge b i, charge_bounded b i⟩)
def settle (r : Reports) : Outcome := settleBids (fun i => (r i).getD 0)
def payoff (value : Value) (out : Outcome) (i : Player) : ℚ :=
  value.val * ((out.1 i).val : ℚ) - (out.2 i).val

abbrev mechanism : Sealed 3 :=
  ⟨Value, Value, Outcome, settle, fun values out i => payoff (values i) out i,
    fun _ value => .submit value⟩

/-- Positive click weights identify occupied slots; arbitrarily many advertisers
may be unassigned (weight zero). A feasible alternative need not fill every slot. -/
abbrev Feasible (out : Allocation) : Prop := ∀ i j, out i ≠ 0 → out i = out j → i = j
def welfare (values : Bids) (out : Allocation) : ℕ := ∑ i, (values i).val * (out i).val

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Reporting one's true value per click is a dominant strategy: no alternative report, including
abstaining, gives an advertiser a higher payoff. -/
theorem local_dominance : ∀ (value : Value) (r : Reports) (i : Player) (d : Option Value),
    payoff value (settle (Function.update r i d)) i ≤
      payoff value (settle (Function.update r i (some value))) i := by
  intro value r i d
  fin_cases value <;> fin_cases i <;> revert r d <;> decide +kernel

/-- The sponsored-search mechanism is dominant-strategy truthful. -/
theorem dominant : mechanism.Dominant := fun values r i d => local_dominance (values i) r i d

/-- The sponsored-search mechanism is individually rational: truthful advertisers never end with
negative utility. -/
theorem participation : mechanism.IndividuallyRational := by
  change ∀ (values : Bids) (i : Player), 0 ≤ payoff (values i) (settleBids values) i
  decide +kernel

/-- The click assignment is feasible: each slot goes to at most one advertiser. -/
theorem feasible : ∀ b : Bids, Feasible (clicks b) := by decide +kernel

/-- The click assignment maximises the total value of clicks among all feasible allocations. -/
theorem efficient : ∀ (values : Bids) (alternative : Allocation), Feasible alternative →
    welfare values alternative ≤ welfare values (clicks values) := by decide +kernel

def wallet (out : Outcome) (i : Player) : ℕ := 8 - (out.2 i).val
def platform (out : Outcome) : ℕ := ∑ i, (out.2 i).val

/-- Money is conserved: wallets and the platform always hold 24 in total. -/
theorem accounting_identity (out : Outcome) : (∑ i, wallet out i) + platform out = 24 := by
  simp only [wallet, platform, Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty, add_zero]
  have h0 := (out.2 0).isLt
  have h1 := (out.2 1).isLt
  have h2 := (out.2 2).isLt
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.val_succ] at *
  omega

def gspCharge (b : Bids) (i : Player) : ℕ :=
  if clicks b i = 2 then 2 * max (b (otherA i)).val (b (otherB i)).val
  else if clicks b i = 1 then min (b (otherA i)).val (b (otherB i)).val else 0

def gspPayoff (values b : Bids) (i : Player) : ℚ :=
  (values i).val * ((clicks b i).val : ℚ) - gspCharge b i

def witnessValues : Bids := ![4,3,1]
def shadedBids : Bids := ![2,3,1]
/-- The generalized second-price rule is not truthful: on the witness values, shading the bid pays
bidder 0 more than bidding truthfully. -/
theorem GSP_not_truthful : gspPayoff witnessValues shadedBids 0 >
    gspPayoff witnessValues witnessValues 0 := by decide +kernel

theorem local_bound : ∀ (value : Value) (weight : Fin 3) (payment : Fin 9),
    |value.val * (weight.val : ℚ) - payment.val| ≤ 8 := by decide +kernel
end Dovetail.Examples.UseCases.SponsoredSearch
