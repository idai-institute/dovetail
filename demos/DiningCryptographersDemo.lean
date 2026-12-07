import Dovetail.Examples.DiningCryptographersAssumptions
import Mathlib.Data.ZMod.Basic
import Lean.Data.Json

open Dovetail.Examples.DiningCryptographers

/-! Runs the functions the proofs are about: the three-party round on the
specified installation and on one that violates simultaneity, the counts behind
the anonymity statement and the biased-coin boundary, an undetectable false
announcement, and a four-client secure aggregation with one dropout. -/

def payers : List Payer := [.nobody, .first, .second, .third]

def payerName : Payer → String
  | .nobody => "nobody"
  | .first => "first"
  | .second => "second"
  | .third => "third"

def allCoins : List Coins := (List.range 8).map fun s => fun i : Fin 3 => s.testBit i.val

def bitsJson (f : Fin 3 → Bool) : Lean.Json := Lean.toJson ((List.finRange 3).map f)

def sameBits (f g : Fin 3 → Bool) : Bool := (List.finRange 3).all fun i => f i == g i

def sameObservation (x y : Bool × Bool × Bool × (Fin 3 → Bool)) : Bool :=
  x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && sameBits x.2.2.2 y.2.2.2

/-- One round on an installation: each party's code runs on what it can read. -/
def roundJson (s : Installation) (coins : Coins) (payer : Payer) : Lean.Json :=
  let said := s.announced (paid payer) coins
  Lean.Json.mkObj [
    ("payer", .str (payerName payer)),
    ("announcements", bitsJson said),
    ("parity_received", Lean.toJson ((List.finRange 3).map fun i => parity (s.delivered i said)))]

/-- Of the 32 combinations of payer and coins, those in which the parity is odd
exactly when someone paid. -/
def correctResults (s : Installation) : Nat :=
  (payers.flatMap fun a => allCoins.map fun coins =>
    parity (s.announced (paid a) coins) == decide (a ≠ Payer.nobody)).count true

/-- Of the 32 combinations, those in which the installation announces what the protocol says. -/
def conformingRuns (s : Installation) : Nat :=
  (payers.flatMap fun a => allCoins.map fun coins =>
    sameBits (s.announced (paid a) coins) (declares a coins)).count true

/-- Fair coins: how many of the 8 coin assignments give cryptographer 0 the witness observation. -/
def fairCount (a : Payer) : Nat :=
  (allCoins.filter fun coins => sameObservation (transcriptState 0 a coins) biasWitness).length

def biasedSeeds : List (Fin 4 × Bool × Bool) :=
  (List.finRange 4).flatMap fun k => [false, true].flatMap fun x => [false, true].map fun y => (k, x, y)

/-- Biased coin: how many of the 16 seeds give cryptographer 0 the witness observation. -/
def biasedCount (a : Payer) : Nat :=
  (biasedSeeds.filter fun seed => sameObservation (biasedTranscript 0 a seed) biasWitness).length

abbrev UpdateVector := Fin 2 → ZMod 17

def clientUpdates : Fin 4 → UpdateVector := ![![3, 5], ![1, 0], ![16, 2], ![4, 4]]

/-- Fixed masks, so that the run is reproducible; in use they are uniform and
secret. Chosen so that no client's masks cancel. -/
def pairMasks : Dovetail.Privacy.DiningCryptographers.Keys (Fin 4) UpdateVector :=
  fun i j c => ((5 * i.val * i.val + 3 * j.val + 7 * c.val * i.val + 1 : ℕ) : ZMod 17)

def vectorJson (v : UpdateVector) : Lean.Json := Lean.toJson ((List.finRange 2).map fun c => ZMod.val (v c))

def sumOver (clients : List (Fin 4)) (f : Fin 4 → UpdateVector) : UpdateVector :=
  fun c => clients.foldl (fun acc i => acc + f i c) 0

def main : IO Unit := do
  let coins : Coins := ![true, false, true]
  let honestRun := declares Payer.nobody coins
  let falsified : Fin 3 → Bool := fun i => if i = 2 then !honestRun i else honestRun i
  let sent := Dovetail.Privacy.DiningCryptographers.announce clientUpdates pairMasks
  let everyone := List.finRange 4
  let remaining := everyone.filter fun i => decide (i ≠ 3)
  let output := Lean.Json.mkObj [
    ("protocol", .str "dining-cryptographers"),
    ("coins", bitsJson coins),
    ("rounds", Lean.toJson (payers.map (roundJson specified coins))),
    ("specified_conforming_runs", Lean.toJson (conformingRuns specified)),
    ("specified_correct_results", Lean.toJson (correctResults specified)),
    ("last_speaker_cancels", roundJson rushing coins Payer.first),
    ("last_speaker_correct_results", Lean.toJson (correctResults rushing)),
    ("fair_counts", Lean.toJson [fairCount Payer.second, fairCount Payer.third]),
    ("biased_counts", Lean.toJson [biasedCount Payer.second, biasedCount Payer.third]),
    ("false_announcement", Lean.Json.mkObj [
      ("announcements", bitsJson falsified),
      ("parity", Lean.toJson (parity falsified)),
      ("same_as_honest_run_with_third_paying", Lean.toJson (sameBits falsified (declares Payer.third coins)))]),
    ("aggregation", Lean.Json.mkObj [
      ("modulus", Lean.toJson (17 : Nat)),
      ("updates", Lean.toJson (everyone.map fun i => vectorJson (clientUpdates i))),
      ("sent", Lean.toJson (everyone.map fun i => vectorJson (sent i))),
      ("server_sum", vectorJson (Dovetail.Privacy.DiningCryptographers.result sent)),
      ("sum_of_updates", vectorJson (sumOver everyone clientUpdates)),
      ("dropout_server_sum", vectorJson (sumOver remaining sent)),
      ("dropout_sum_of_updates", vectorJson (sumOver remaining clientUpdates))])]
  IO.println output.compress
