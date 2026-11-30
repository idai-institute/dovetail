import Dovetail.Examples.CommitRevealAssumptions
import Mathlib.Data.ZMod.Basic
import Lean.Data.Json

open Dovetail.Examples.CommitReveal

/-! Runs the functions the proofs are about: one round of the beacon over the
group with three elements, on the specified installation and on three that each
break one premise. For every sum of the other values it prints the output under
revealing and under the rule that withholds when the sum already is the target,
and the last revealer's totals for a prize of two on the output zero. -/

def sums : List (ZMod 3) := [0, 1, 2]

def reveal : ZMod 3 → Bool := fun _ => false

/-- Withhold when the sum of the other values already is the target zero. -/
def greedyRule : ZMod 3 → Bool := fun h => h == 0

def outputs (s : Installation) (rule : ZMod 3 → Bool) : List Nat :=
  sums.map fun h => ZMod.val (s.emit rule h)

def targetHits (s : Installation) (rule : ZMod 3 → Bool) : Nat :=
  (sums.filter fun h => s.emit rule h == 0).length

/-- The last revealer's total over the three sums: a prize of two when the
output is zero, less what it forfeits when it withholds. -/
def total (s : Installation) (rule : ZMod 3 → Bool) : Int :=
  (sums.map fun h =>
    (if s.emit rule h == 0 then (2 : Int) else 0) -
      (if rule h then (s.forfeited : Int) else 0)).foldl (· + ·) 0

def installationJson (s : Installation) : Lean.Json :=
  Lean.Json.mkObj [
    ("posted", Lean.toJson s.posted),
    ("forfeited", Lean.toJson s.forfeited),
    ("reveal_outputs", Lean.toJson (outputs s reveal)),
    ("greedy_outputs", Lean.toJson (outputs s greedyRule)),
    ("reveal_target_hits", Lean.toJson (targetHits s reveal)),
    ("greedy_target_hits", Lean.toJson (targetHits s greedyRule)),
    ("reveal_total", Lean.toJson (total s reveal)),
    ("greedy_total", Lean.toJson (total s greedyRule))]

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "commit-reveal-beacon"),
    ("group_size", Lean.toJson (3 : Nat)),
    ("target", Lean.toJson (0 : Nat)),
    ("prize", Lean.toJson (2 : Nat)),
    ("specified", installationJson specified),
    ("leaky", installationJson leaky),
    ("unbound", installationJson unbound),
    ("unenforced", installationJson unenforced)]
  IO.println output.compress
