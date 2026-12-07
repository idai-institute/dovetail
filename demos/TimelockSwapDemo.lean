import Dovetail.Examples.TimelockSwapAssumptions
import Lean.Data.Json

open Dovetail.Finance.Swap Dovetail.Examples.TimelockSwap

/-! Two parts.

The first runs the arena's play along each of the four price paths, under
honest play and under the plan in which the initiator walks away after two
falls, and prints whether the participant locked, whether the secret was shown
and whether it was used. The prices are those of the market that moves by a
fifth either way, recomputed in whole numbers.

The second runs the two locks the proofs are about on lists of requests and
prints where the initiator's and the participant's lock stand at the end: on
the sample locks, on locks under different hashes, on locks whose deadlines
are the wrong way round, and with a secret the participant can find. The
figures for the collateral are recomputed in whole numbers: a rate of one
hundred, a posted collateral of twenty, a premium of one quarter and a lowest
price of sixty-four.

A third part runs the rational payoffs of two swaps on that market: the plan
with walking away at a rate of one hundred, and completing on every path at a
rate of ninety-two with a collateral of twelve and a pledge of five. It prints
the initiator's gain over keeping its tokens and what the participant ends
with, and what locking and keeping are worth to the participant after a rise
with the pledge collected and with it not. It then does the same for a
participant whose premium is three tenths, where a rate of ninety-four with a
collateral of fourteen needs no pledge. Each figure is a numerator and a
denominator. -/

def ratJson (q : ℚ) : Lean.Json := Lean.toJson [q.num, (q.den : Int)]

def paths : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

def phasesJson (move : Fin 2 → Sight → Bool) (x : Bool × Bool) : Lean.Json :=
  let o := outcomeOf (play move x)
  Lean.toJson [o.locked, o.revealed, o.claimed]

def pathJson (x : Bool × Bool) : Lean.Json :=
  Lean.Json.mkObj [
    ("rises", Lean.toJson [x.1, x.2]),
    ("price",
      Lean.toJson (100 * (if x.1 then 6 else 4) / 5 * (if x.2 then 6 else 4) / 5 : Nat)),
    ("honest", phasesJson honestMove x),
    ("walk_away_after_two_falls", phasesJson (planMove cautious) x)]

def statusName : Status → String
  | Status.empty => "empty"
  | Status.held => "held"
  | Status.claimed => "claimed"
  | Status.refunded => "refunded"

def standingJson (L : Locks Nat Nat) (requests : List (Ask Nat)) : Lean.Json :=
  Lean.toJson [statusName (standing L requests).1, statusName (standing L requests).2]

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "timelock-swap"),
    ("phases", Lean.toJson ["locked", "revealed", "claimed"]),
    ("paths", Lean.toJson (paths.map pathJson)),
    ("order", Lean.toJson ["initiator_lock", "participant_lock"]),
    ("complete", standingJson sampleLocks completeRequests),
    ("abandon", standingJson sampleLocks abandonRequests),
    ("late_claim", standingJson sampleLocks lateRequests),
    ("wrong_secret", standingJson sampleLocks wrongRequests),
    ("keep_both_same_hash", standingJson sampleLocks keepBothRequests),
    ("keep_both_different_hashes", standingJson mismatchedLocks keepBothRequests),
    ("refund_then_take_ordered", standingJson sampleLocks refundThenTakeRequests),
    ("refund_then_take_reversed", standingJson reversedLocks refundThenTakeRequests),
    ("candidate_secret_refused", standingJson sampleLocks (forgeRequests 0)),
    ("found_secret_accepted", standingJson sampleLocks (forgeRequests 7)),
    ("collateral", Lean.Json.mkObj [
      ("rate", Lean.toJson (100 : Nat)),
      ("posted", Lean.toJson (20 : Nat)),
      ("lowest_price", Lean.toJson (100 * 4 / 5 * 4 / 5 : Nat)),
      ("complete_at_lowest_price", Lean.toJson (100 * 4 / 5 * 4 / 5 * 5 / 4 : Nat)),
      ("walk_away_when_collected", Lean.toJson (100 - 20 : Nat)),
      ("walk_away_when_not_collected", Lean.toJson (100 - 0 : Nat))]),
    ("refinement", Lean.Json.mkObj [
      ("original_initiator_gain", ratJson (expectedOver
        (fun P e => originalDeal.initiator P e - originalDeal.rate) volatilePaths)),
      ("original_participant", ratJson (expectedOver originalDeal.participant volatilePaths)),
      ("settled_initiator_gain", ratJson (expectedOver
        (fun P e => settledDeal.initiator P e - settledDeal.rate) completedPaths)),
      ("settled_participant", ratJson (expectedOver settledDeal.participant completedPaths)),
      ("lock_after_a_rise", ratJson (settledDeal.participant 144 Ending.completed)),
      ("keep_after_a_rise_pledge_collected", ratJson (keepAfterRise settledDeal)),
      ("keep_after_a_rise_pledge_not_collected", ratJson (keepAfterRise unpledgedDeal))]),
    ("collateral_only", Lean.Json.mkObj [
      ("original_initiator_gain", ratJson (expectedOver
        (fun P e => keenDeal.initiator P e - keenDeal.rate) volatilePaths)),
      ("original_participant", ratJson (expectedOver keenDeal.participant volatilePaths)),
      ("secured_initiator_gain", ratJson (expectedOver
        (fun P e => keenSecuredDeal.initiator P e - keenSecuredDeal.rate) completedPaths)),
      ("secured_participant",
        ratJson (expectedOver keenSecuredDeal.participant completedPaths)),
      ("lock_after_a_rise", ratJson (keenSecuredDeal.participant 144 Ending.completed)),
      ("keep_after_a_rise", ratJson (keepAfterRise keenSecuredDeal))])]
  IO.println output.compress
