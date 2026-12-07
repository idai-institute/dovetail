import Dovetail.Examples.MarketMakerAssumptions
import Lean.Data.Json

open Dovetail.Finance.MarketMaker Dovetail.Examples.MarketMaker

/-! Runs the functions the proofs are about: the sandwich and its defeat on the
exact pool and on the pool that rounds, the attack on a lender that reads the
pool's price and the same attack against a fixed oracle, the rounded output
against the quotient of whole numbers, a swap too small to return anything, and
the reference deployment beside three that each break one premise. -/

def ratJson (x : ℚ) : Lean.Json := .str s!"{x.num}/{x.den}"

/-- The ordering player's results on the slack market, for a given pool. -/
def marketJson (profit : List Move × List Move → ℚ)
    (outcome : List Move × List Move → Ledger 2) : Lean.Json :=
  Lean.Json.mkObj [
    ("sandwich_profit", ratJson (profit sandwich)),
    ("backrun_profit", ratJson (profit backrun)),
    ("trader_receives_alone", ratJson ((outcome ([], [])).second 0)),
    ("trader_receives_sandwiched", ratJson ((outcome sandwich).second 0))]

/-- The same sandwich against a trader with a tight minimum. -/
def tightJson (profit : List Move × List Move → ℚ)
    (outcome : List Move × List Move → Ledger 2) : Lean.Json :=
  Lean.Json.mkObj [
    ("sandwich_profit", ratJson (profit sandwich)),
    ("trader_first", ratJson ((outcome sandwich).first 0)),
    ("trader_second", ratJson ((outcome sandwich).second 0))]

/-- The borrower's attack against a lender that reads the pool and one that does not. -/
def lendingJson (run : Venue → List Act → Ledger 2 → Ledger 2) : Lean.Json :=
  Lean.Json.mkObj [
    ("borrower_start", ratJson (worth 1 bank 0)),
    ("lender_start", ratJson (worth 1 bank 1)),
    ("spot_oracle_borrower", ratJson (worth 1 (run spotVenue attack bank) 0)),
    ("spot_oracle_lender", ratJson (worth 1 (run spotVenue attack bank) 1)),
    ("fixed_oracle_borrower", ratJson (worth 1 (run fixedVenue attack bank) 0)),
    ("fixed_oracle_lender", ratJson (worth 1 (run fixedVenue attack bank) 1))]

/-- The rounded output beside the quotient of whole numbers an integer pool computes. -/
def formulaRow (x y a : ℕ) : Lean.Json :=
  Lean.Json.mkObj [
    ("reserve_in", Lean.toJson x),
    ("reserve_out", Lean.toJson y),
    ("input", Lean.toJson a),
    ("rounded_output", ratJson (floorOut (997 / 1000) (x : ℚ) (y : ℚ) (a : ℚ))),
    ("whole_number_quotient", Lean.toJson (997 * a * y / (1000 * x + 997 * a)))]

/-- A sale of the first account's tokens, as submitted by the second principal. -/
def foreignCall : Request 2 := .swapFirst 0 100 0

def deploymentJson (p : Deployment) : Lean.Json :=
  Lean.Json.mkObj [
    ("passes_call_for_another_account", Lean.toJson (p.forwards 1 foreignCall)),
    ("quoted", ratJson (p.quoted 100)),
    ("received", ratJson (p.received 100 0)),
    ("borrower_start", ratJson (worth 1 p.initial 0)),
    ("borrower_after_attack", ratJson (worth 1 (p.run attack p.initial) 0))]

def main : IO Unit := do
  let report := Lean.Json.mkObj [
    ("protocol", .str "market-maker"),
    ("fee_kept", ratJson slack.keep),
    ("exact", Lean.Json.mkObj [
      ("slack", marketJson slack.profit slack.outcome),
      ("tight", tightJson tight.profit tight.outcome),
      ("lending", lendingJson Venue.run)]),
    ("rounding", Lean.Json.mkObj [
      ("slack", marketJson slack.roundedProfit slack.roundedOutcome),
      ("tight", tightJson tight.roundedProfit tight.roundedOutcome),
      ("lending", lendingJson Venue.roundedRun)]),
    ("whole_number_formula", Lean.toJson [formulaRow 1000 1000 100, formulaRow 1100 910 100,
      formulaRow 668 1500 332, formulaRow 1000 500 1]),
    ("dust", Lean.Json.mkObj [
      ("exact_output", ratJson (output (997 / 1000) 1000 500 1)),
      ("rounded_output", ratJson (floorOut (997 / 1000) 1000 500 1))]),
    ("deployments", Lean.Json.mkObj [
      ("reference", deploymentJson reference),
      ("open_port", deploymentJson openPort),
      ("front_run", deploymentJson frontRun),
      ("spot_oracle", deploymentJson spotOracle)])]
  IO.println report.compress
