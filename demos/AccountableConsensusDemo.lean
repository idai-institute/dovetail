import Dovetail.Examples.AccountableConsensusAssumptions
import Lean.Data.Json

open Dovetail.Consensus.Accountable Dovetail.Examples.AccountableConsensus

/-! Reads the two slashing conditions off tables of votes for four validators
with a quorum of three: every validator on one chain, the certificate's table
with two conflicting final chains, and that table with a forged vote, with
nothing shown to the enforcer, and with the stake withdrawn. The tables are
those the premises are about; the conditions are recomputed here on lists,
since the certified ones are propositions and do not run. For each case it
prints how many validators voted for the tip of each chain, who broke the rule
in the votes cast, whom the votes shown convict, and the stake destroyed. -/

def validators : List (Fin 4) := List.finRange 4

/-- Votes for two different blocks of one epoch. -/
def equivocates (votes : List (Block Bool)) : Bool :=
  votes.any fun b => votes.any fun b' => b != b' && epochOf b == epochOf b'

/-- A vote in an earlier epoch and a vote for a strictly shorter block in a later one. -/
def retreats (votes : List (Block Bool)) : Bool :=
  votes.any fun b => votes.any fun b' =>
    decide (epochOf b < epochOf b') && decide (b'.length < b.length)

def convictedBy (rows : Fin 4 → List (Block Bool)) : List Bool :=
  validators.map fun i => equivocates (rows i) || retreats (rows i)

def votersFor (rows : Fin 4 → List (Block Bool)) (b : Block Bool) : Nat :=
  (validators.filter fun i => (rows i).contains b).length

def scenarioJson (cast shown : Fin 4 → List (Block Bool)) (bonded : Nat) : Lean.Json :=
  Lean.Json.mkObj [
    ("voters_first_chain", Lean.toJson (votersFor cast a3)),
    ("voters_second_chain", Lean.toJson (votersFor cast b3)),
    ("broke_the_rule", Lean.toJson (convictedBy cast)),
    ("convicted", Lean.toJson (convictedBy shown)),
    ("burned", Lean.toJson (((convictedBy shown).filter id).length * bonded))]

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "accountable-consensus"),
    ("validators", Lean.toJson (4 : Nat)),
    ("quorum", Lean.toJson (3 : Nat)),
    ("stake", Lean.toJson (10 : Nat)),
    ("bound", Lean.toJson (10 * (2 * 3 - 4) : Nat)),
    ("agreed", scenarioJson agreedRows agreedRows 10),
    ("fork", scenarioJson tableRows tableRows 10),
    ("framed", scenarioJson tableRows forgedRows 10),
    ("hidden", scenarioJson tableRows hiddenRows 10),
    ("drained", scenarioJson tableRows tableRows 0)]
  IO.println output.compress
