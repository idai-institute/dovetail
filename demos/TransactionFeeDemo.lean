import Dovetail.Examples.TransactionFeeAssumptions
import Lean.Data.Json

open Dovetail.Examples.TransactionFee

/-! Runs the installations the premises are about: one block with three users,
a block of two, a base fee of five and a cost of one. For the specified
installation, for one whose base fee is kept and for one whose bids do not
bind, it prints the honest bids, the block honest play prescribes, what each
user gains and what the producer nets, and the producer's margin on a bid of
the base fee, of the honest bid and of twenty. It prints the same for the
specified installation with three users who all want inclusion. -/

def valuesOf (demand : Fin 3 → Nat) : List Nat := (List.finRange 3).map demand

def honestBidsOf (s : Installation) (demand : Fin 3 → Nat) : List Nat :=
  (valuesOf demand).map s.honest

/-- Whether the prescribed block includes a transaction with this bid. -/
def taken (s : Installation) (bid : Nat) : Bool := decide (s.base + s.cost ≤ bid)

/-- The users the prescribed block includes under honest bids. -/
def chosen (s : Installation) (demand : Fin 3 → Nat) : List Nat :=
  ((List.finRange 3).filter fun i => taken s (s.honest (demand i))).map fun i => i.val

/-- The producer's margin on an included transaction with this bid. -/
def marginAt (s : Installation) (bid : Nat) : Int :=
  (s.charged bid : Int) - (s.burned : Int) - (s.cost : Int)

/-- What each user gains under honest bids and the prescribed block. -/
def userGains (s : Installation) (demand : Fin 3 → Nat) : List Int :=
  (valuesOf demand).map fun v =>
    if taken s (s.honest v) then (v : Int) - (s.charged (s.honest v) : Int) else 0

/-- What the producer nets from the prescribed block under honest bids. -/
def producerNet (s : Installation) (demand : Fin 3 → Nat) : Int :=
  ((honestBidsOf s demand).filter (taken s)).foldl (fun total bid => total + marginAt s bid) 0

def report (s : Installation) (demand : Fin 3 → Nat) : Lean.Json :=
  Lean.Json.mkObj [
    ("burned", Lean.toJson s.burned),
    ("values", Lean.toJson (valuesOf demand)),
    ("honest_bids", Lean.toJson (honestBidsOf s demand)),
    ("included", Lean.toJson (chosen s demand)),
    ("fits", Lean.toJson (decide ((chosen s demand).length ≤ s.capacity))),
    ("user_gains", Lean.toJson (userGains s demand)),
    ("producer_net", Lean.toJson (producerNet s demand)),
    ("margin_at_base_fee", Lean.toJson (marginAt s s.base)),
    ("margin_at_honest_bid", Lean.toJson (marginAt s (s.base + s.cost))),
    ("margin_at_twenty", Lean.toJson (marginAt s 20)),
    ("own_transaction", Lean.toJson (-((s.burned : Int) + (s.cost : Int))))]

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "transaction-fee"),
    ("users", Lean.toJson (3 : Nat)),
    ("capacity", Lean.toJson specified.capacity),
    ("base_fee", Lean.toJson specified.base),
    ("cost", Lean.toJson specified.cost),
    ("specified", report specified typicalDemand),
    ("kept", report kept typicalDemand),
    ("revocable", report revocable typicalDemand),
    ("crowded", report specified crowdedDemand)]
  IO.println output.compress
