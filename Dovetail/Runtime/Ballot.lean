import Init

/-! Executable public ballot operations, proved in `Consensus.UnanimousBallot`. -/

namespace Dovetail.Consensus.UnanimousBallot

def score (ballots : List Nat) (choice : Nat) : Nat := ballots.count choice

def best (ballots : List Nat) : List Nat → Option Nat
  | [] => none
  | choice :: rest => match best ballots rest with
    | none => some choice
    | some other => some (if score ballots other > score ballots choice then other else choice)

def tally (choices : Nat) (ballots : List Nat) : Option Nat :=
  if choices ≥ 2 ∧ ballots.length = 3 ∧ ballots.all (· < choices) then
    best ballots (List.range choices)
  else none

def lockAllowed (previous : Option String) (proposed : String) : Bool :=
  match previous with
  | none => true
  | some root => root == proposed

def complete (signers : List Nat) : Bool :=
  signers.length == 3 && signers.contains 0 && signers.contains 1 && signers.contains 2

end Dovetail.Consensus.UnanimousBallot
