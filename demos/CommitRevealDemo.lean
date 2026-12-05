import Dovetail.Examples.CommitRevealAssumptions
import Mathlib.Data.ZMod.Basic
import Lean.Data.Json

open Dovetail.Examples.CommitReveal

/-! Runs the functions the proofs are about: one round of the beacon over the
group with three elements, on the specified installation and on three that each
break one premise. For every sum of the other values it prints the output under
revealing and under the rule that withholds when the sum already is the target,
and the last revealer's totals for a prize of two on the output zero. It then
runs the rule that drops a withholder and runs the round again: over every sum
and every output of the round run again, how often withholding on a miss
reaches the target with one rerun and with two, and the totals. A last
installation has a deposit of one, half the prize. -/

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

/-- Every sum of the other values with every output of a round run again. -/
def pairs : List (ZMod 3 × ZMod 3) := sums.flatMap fun h => sums.map fun fresh => (h, fresh)

/-- The same with the output of a second round run again. -/
def triples : List (ZMod 3 × ZMod 3 × ZMod 3) :=
  sums.flatMap fun h => sums.flatMap fun fresh => sums.map fun last => (h, fresh, last)

def rerunHits (s : Installation) : Nat :=
  (pairs.filter fun d => s.rerunEmit missRule d.1 d.2 == 0).length

def rerunTwiceHits (s : Installation) : Nat :=
  (triples.filter fun d => s.rerunEmitTwice missRule d.1 d.2.1 d.2.2 == 0).length

/-- The last revealer's total over the nine pairs when it withholds on a miss
with one rerun: a prize of two when the output is zero, less what it forfeits
when it withholds. -/
def rerunTotal (s : Installation) : Int :=
  (pairs.map fun d =>
    (if s.rerunEmit missRule d.1 d.2 == 0 then (2 : Int) else 0) -
      (if missRule (s.emit reveal d.1) then (s.forfeited : Int) else 0)).foldl (· + ·) 0

/-- Its total over the nine pairs when it never withholds. -/
def quietTotal (s : Installation) : Int :=
  (pairs.map fun d => if s.emit reveal d.1 == 0 then (2 : Int) else 0).foldl (· + ·) 0

def installationJson (s : Installation) : Lean.Json :=
  Lean.Json.mkObj [
    ("posted", Lean.toJson s.posted),
    ("forfeited", Lean.toJson s.forfeited),
    ("reveal_outputs", Lean.toJson (outputs s reveal)),
    ("greedy_outputs", Lean.toJson (outputs s greedyRule)),
    ("reveal_target_hits", Lean.toJson (targetHits s reveal)),
    ("greedy_target_hits", Lean.toJson (targetHits s greedyRule)),
    ("reveal_total", Lean.toJson (total s reveal)),
    ("greedy_total", Lean.toJson (total s greedyRule)),
    ("rerun_draws", Lean.toJson pairs.length),
    ("rerun_target_hits", Lean.toJson (rerunHits s)),
    ("rerun_twice_draws", Lean.toJson triples.length),
    ("rerun_twice_target_hits", Lean.toJson (rerunTwiceHits s)),
    ("rerun_quiet_total", Lean.toJson (quietTotal s)),
    ("rerun_total", Lean.toJson (rerunTotal s))]

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "commit-reveal-beacon"),
    ("group_size", Lean.toJson (3 : Nat)),
    ("target", Lean.toJson (0 : Nat)),
    ("prize", Lean.toJson (2 : Nat)),
    ("specified", installationJson specified),
    ("leaky", installationJson leaky),
    ("unbound", installationJson unbound),
    ("unenforced", installationJson unenforced),
    ("modest", installationJson modest)]
  IO.println output.compress
