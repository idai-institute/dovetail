import Dovetail.Mechanisms.Sealed

/-! Clarke-pivot funding of a public project costing four units. Three residents
have values 0..4; missing reports mean zero. A sponsor escrows four units to cover
the VCG deficit. This makes the funding obligation explicit instead of asserting
that truthful efficient public-good provision automatically balances its budget. -/
namespace Dovetail.Examples.UseCases.PublicProject
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 3
abbrev Value := Fin 5
abbrev Reports := Player → Option Value
abbrev Outcome := Bool × (Player → Value)

def total (r : Reports) : ℕ := ∑ i, ((r i).getD 0).val
def others (r : Reports) (i : Player) : ℕ := ∑ j, if j = i then 0 else ((r j).getD 0).val
def build (r : Reports) : Bool := decide (4 ≤ total r)
def charge (r : Reports) (i : Player) : ℕ := if build r then 4 - others r i else 0

/-- Every resident's charge is below 5. -/
theorem charge_bounded (r : Reports) (i : Player) : charge r i < 5 := by
  unfold charge
  split <;> omega

def settle (r : Reports) : Outcome := (build r, fun i => ⟨charge r i, charge_bounded r i⟩)
def payoff (value : Value) (out : Outcome) (i : Player) : ℚ :=
  if out.1 then (value.val : ℚ) - (out.2 i).val else 0

abbrev mechanism : Sealed 3 :=
  ⟨Value, Value, Outcome, settle, fun values out i => payoff (values i) out i, fun _ value => .submit value⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Reporting one's true value is a dominant strategy: no alternative report, including abstaining,
gives a resident a higher payoff. -/
theorem report_dominance : ∀ (value : Value) (r : Reports) (i : Player) (d : Option Value),
    payoff value (settle (Function.update r i d)) i ≤
      payoff value (settle (Function.update r i (some value))) i := by
  intro value r i d
  fin_cases value <;> fin_cases i <;> revert r d <;> decide +kernel

/-- The public-project mechanism is dominant-strategy truthful. -/
theorem dominant : mechanism.Dominant := fun values r i d => report_dominance (values i) r i d

/-- The public-project mechanism is individually rational: truthful residents never end with
negative utility. -/
theorem participation : mechanism.IndividuallyRational := by
  change ∀ (values : Player → Value) (i : Player),
    0 ≤ payoff (values i) (settle (fun j => some (values j))) i
  decide +kernel

def welfare (values : Player → Value) (selected : Bool) : ℤ :=
  if selected then (∑ i, ((values i).val : ℤ)) - 4 else 0

/-- Building on truthful reports maximises total welfare: no other build decision gives more. -/
theorem efficient : ∀ (values : Player → Value) (alternative : Bool),
    welfare values alternative ≤ welfare values (build (fun i => some (values i))) := by decide +kernel

def residents (out : Outcome) (i : Player) : ℕ := 4 - (out.2 i).val
def subsidy (out : Outcome) : ℕ := if out.1 then 4 - ∑ i, (out.2 i).val else 0
def sponsor (out : Outcome) : ℕ := 4 - subsidy out
def operator (out : Outcome) : ℕ := if out.1 then 4 else 0

/-- Money is conserved: residents, sponsor and operator always hold 16 in total. -/
theorem funded_accounting_identity : ∀ r : Reports,
    (∑ i, residents (settle r) i) + sponsor (settle r) + operator (settle r) = 16 := by decide +kernel

/-- Residents never pay more than the project cost of 4 in total. -/
theorem no_excess_tax : ∀ r : Reports, (∑ i, ((settle r).2 i).val) ≤ 4 := by decide +kernel

theorem local_bound : ∀ value payment : Value, |(value.val : ℚ) - payment.val| ≤ 4 := by decide +kernel

end Dovetail.Examples.UseCases.PublicProject
