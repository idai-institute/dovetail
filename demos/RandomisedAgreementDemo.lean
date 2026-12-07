import Dovetail.Examples.RandomisedAgreementAssumptions
import Lean.Data.Json

open Dovetail.Consensus.Randomised Dovetail.Examples.RandomisedAgreement

/-! Runs the round's two rules, the ones the proofs are about, on tables of
proposals for four processes with a bound of one. For each table it prints
what each process decides, if anything, and the bit each holds after the round
with the coin at false and at true. The tables are a unanimous round, the same
round with the proposals to the first process lost, two processes that do not
follow, the fourth process keeping the followers split against a coin at
false, the fourth process siding with the majority, and the fourth process
leaving every process to the coin. -/

def processes : List (Fin 4) := List.finRange 4

def roundJson (proposals : Table 4) : Lean.Json :=
  Lean.Json.mkObj [
    ("decides", Lean.toJson (processes.map fun j => majority 1 proposals j)),
    ("holds_if_coin_false", Lean.toJson (processes.map fun k => adopt 1 proposals k false)),
    ("holds_if_coin_true", Lean.toJson (processes.map fun k => adopt 1 proposals k true))]

/-- What each of the listed processes would propose from a table of reports. -/
def proposesJson (reports : Table 4) (senders : List (Fin 4)) : Lean.Json :=
  Lean.toJson (senders.map fun i => majority 1 reports i)

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "randomised-agreement"),
    ("processes", Lean.toJson (4 : Nat)),
    ("bound", Lean.toJson (1 : Nat)),
    ("unanimous", roundJson allTrue),
    ("lost_to_first", roundJson lostToFirst),
    ("two_deviators_propose", proposesJson dividedReports [0, 1]),
    ("two_deviators", roundJson dividedProposals),
    ("split_followers_propose", proposesJson (foreseenReports true) [0, 1, 2]),
    ("split_kept", roundJson (foreseenProposals true true)),
    ("siding", roundJson (sidingProposals true)),
    ("left_to_the_coin", roundJson silentProposals)]
  IO.println output.compress
