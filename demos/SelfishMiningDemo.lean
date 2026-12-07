import Dovetail.Examples.SelfishMiningAssumptions
import Lean.Data.Json

open Dovetail.Examples.SelfishMining

/-! Two parts.

The first runs the three-discovery play the proofs are about on all sixteen
combinations of draws, with the chances recomputed in rationals, and prints the
exact expected excess of honest mining and of withholding the first block at
three settings and on the three deployments that each break one premise on the
draws.

The second is a simulation with explicit seeds of the patient pool over many
discoveries: it goes on withholding while ahead, publishes everything when the
honest miners come within one block, and publishes one block when further
ahead. It prints the pool's and the honest miners' blocks on the main chain.
The simulation is an illustration. Nothing is proved about it, and reading its
output as revenue relies on difficulty adjustment, which is not modelled. -/

abbrev Tape := Bool × Bool × Bool × Bool

def bools : List Bool := [true, false]

def tapes : List Tape :=
  bools.flatMap fun first => bools.flatMap fun second => bools.flatMap fun third =>
    bools.map fun tie => (first, second, third, tie)

def chanceOf (q : Rat) (b : Bool) : Rat := if b then q else 1 - q

/-- Independent draws. -/
def independentChances (power sway : Rat) : Tape → Rat
  | (first, second, third, tie) =>
    chanceOf power first * chanceOf power second * chanceOf power third * chanceOf sway tie

/-- Discoveries that all go the same way. -/
def burstChances (power : Rat) : Tape → Rat
  | (first, second, third, tie) =>
    if first && second && third && !tie then power
    else if !first && !second && !third && !tie then 1 - power
    else 0

/-- The expected excess of a policy over the three discoveries, measured
against a share. -/
def expectedExcess (chances : Tape → Rat) (share : Rat) (choose : Sight → Bool) : Rat :=
  tapes.foldl (fun total x =>
    let pool : Rat := ((play choose x).pool.val : Nat)
    let honest : Rat := ((play choose x).honest.val : Nat)
    total + chances x * (pool - share * (pool + honest))) 0

def ratJson (q : Rat) : Lean.Json := Lean.toJson [q.num, (q.den : Int)]

def settingJson (share tie : Rat) : Lean.Json :=
  Lean.Json.mkObj [
    ("share", ratJson share),
    ("tie", ratJson tie),
    ("honest_excess", ratJson (expectedExcess (independentChances share tie) share publish)),
    ("withhold_excess",
      ratJson (expectedExcess (independentChances share tie) share withholdFirst)),
    ("cycle_gain", ratJson (share * (1 - share) * (share * (2 - tie) - (1 - tie)))),
    ("above_withhold_threshold", Lean.toJson (decide (1 - tie < share * (2 - tie)))),
    ("above_lower_threshold", Lean.toJson (decide (1 - tie < share * (3 - 2 * tie))))]

/-- The state of the simulation: the seed, the pool's lead, whether two
branches of equal length compete, the blocks on the main chain, and the number
of discoveries the pool has made. -/
structure Race where
  seed : Nat
  lead : Nat
  racing : Bool
  pool : Nat
  honest : Nat
  found : Nat

def nextSeed (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- Whether the draw of a seed falls below `num / den`. -/
def drawBelow (x num den : Nat) : Bool := decide (x / 65536 * den < num * 32768)

/-- One discovery of the patient pool. -/
def patientStep (shareNum shareDen tieNum tieDen : Nat) (r : Race) : Race :=
  let first := nextSeed r.seed
  let second := nextSeed first
  let mine := drawBelow first shareNum shareDen
  let backed := drawBelow second tieNum tieDen
  let r := { r with seed := second, found := if mine then r.found + 1 else r.found }
  if r.racing then
    if mine then { r with racing := false, pool := r.pool + 2 }
    else if backed then { r with racing := false, pool := r.pool + 1, honest := r.honest + 1 }
    else { r with racing := false, honest := r.honest + 2 }
  else if mine then { r with lead := r.lead + 1 }
  else if r.lead = 0 then { r with honest := r.honest + 1 }
  else if r.lead = 1 then { r with lead := 0, racing := true }
  else if r.lead = 2 then { r with lead := 0, pool := r.pool + 2 }
  else { r with lead := r.lead - 1, pool := r.pool + 1 }

def runRace (step : Race → Race) : Nat → Race → Race
  | 0, r => r
  | n + 1, r => runRace step n (step r)

def discoveries : Nat := 200000

def raceJson (shareNum shareDen seed : Nat) : Lean.Json :=
  let r := runRace (patientStep shareNum shareDen 1 2) discoveries ⟨seed, 0, false, 0, 0, 0⟩
  Lean.Json.mkObj [
    ("seed", Lean.toJson seed),
    ("pool_discoveries", Lean.toJson r.found),
    ("patient_pool", Lean.toJson r.pool),
    ("patient_honest", Lean.toJson r.honest)]

def simulationJson (shareNum shareDen : Nat) : Lean.Json :=
  Lean.Json.mkObj [
    ("share", Lean.toJson [shareNum, shareDen]),
    ("runs", Lean.toJson ([1, 2, 3].map fun seed => raceJson shareNum shareDen seed))]

def main : IO Unit := do
  let share : Rat := (2 : Rat) / 5
  let half : Rat := (1 : Rat) / 2
  let output := Lean.Json.mkObj [
    ("protocol", .str "selfish-mining"),
    ("certified", settingJson share half),
    ("between_thresholds", settingJson ((3 : Rat) / 10) half),
    ("modest", settingJson ((1 : Rat) / 5) half),
    ("bursty_withhold_excess", ratJson (expectedExcess (burstChances share) share withholdFirst)),
    ("overstated_honest_excess",
      ratJson (expectedExcess (independentChances ((1 : Rat) / 5) half) share publish)),
    ("unsupported_withhold_excess",
      ratJson (expectedExcess (independentChances share 0) share withholdFirst)),
    ("discoveries", Lean.toJson discoveries),
    ("tie", Lean.toJson [(1 : Nat), 2]),
    ("simulations", Lean.toJson [simulationJson 2 5, simulationJson 3 10, simulationJson 1 5])]
  IO.println output.compress
