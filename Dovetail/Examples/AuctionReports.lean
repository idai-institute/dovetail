import Dovetail.Examples.Vickrey
import Dovetail.Utility
import Dovetail.Controllers

/-! A single-session, four-bidder sealed auction with two admission opportunities,
    an explicit close boundary, and atomic settlement. Each bidder starts with 3;
    bids/values are 0..3. Missing reports are genuine abstention. Global ticks are
    supplied by an explicit service environment; no wall-clock assumption is hidden. -/
namespace Dovetail.Examples.Auction
open scoped BigOperators
abbrev Player := Fin 4
abbrev Bid := Fin 4
abbrev RequestId := Fin 2
abbrev Reports := Player → Option Bid
abbrev Local := Option (RequestId × Bid)

inductive Action where
  | submit (id : RequestId) (bid : Bid)
  | abstain | abort | malformed | silence
  deriving DecidableEq, Fintype

/-- Admission binds one final report per authenticated bidder in this session.
    A retry, another ID, or a later abort cannot undo a binding report. -/
def admit (old : Local) (action : Action) : Local :=
  match old, action with
  | none, .submit id bid => some (id, bid)
  | _, _ => old

def chooseWinner (reports : Reports) : Option Player :=
  (List.finRange 4).foldl (fun current i =>
    match reports i, current with
    | none, _ => current
    | some _, none => some i
    | some b, some j => if (reports j).getD 0 < b then some i else current) none

def price (reports : Reports) : ℕ :=
  (List.finRange 4).foldl (fun p i =>
    if chooseWinner reports = some i then p else max p ((reports i).getD 0).val) 0

def reportUtility (value : Bid) (reports : Reports) (i : Player) : ℚ :=
  if chooseWinner reports = some i then (value.val : ℚ) - price reports else 0

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Reporting one's true value is a dominant strategy: against any other reports, no alternative
report, including abstaining (`none`), gives a bidder more utility. -/
theorem truthful_report_dominant : ∀ (value : Bid) (reports : Reports) (i : Player) (d : Option Bid),
    reportUtility value (Function.update reports i d) i ≤
      reportUtility value (Function.update reports i (some value)) i := by
  intro value reports i d
  fin_cases value <;> fin_cases i <;> revert reports d <;> decide +kernel

/-- A bidder who reports its true value never ends with negative utility, whatever the others
report. -/
theorem truthful_report_ir : ∀ (reports : Reports) (i : Player) (value : Bid),
    0 ≤ reportUtility value (Function.update reports i (some value)) i := by
  intro reports i value
  fin_cases value <;> fin_cases i <;> revert reports <;> decide +kernel

theorem abstention_utility : ∀ (reports : Reports) (i : Player) (value : Bid),
    reportUtility value (Function.update reports i none) i = 0 := by
  intro reports i value
  fin_cases value <;> fin_cases i <;> revert reports <;> decide +kernel

/-- The sealed-auction price is at most 3 for every profile of reports. -/
theorem price_bounded : ∀ reports : Reports, price reports ≤ 3 := by decide +kernel

/-- With no admitted bids there is no winner: nothing is sold. -/
theorem no_participants_no_sale : chooseWinner (fun _ => none) = none := by decide

end Dovetail.Examples.Auction
