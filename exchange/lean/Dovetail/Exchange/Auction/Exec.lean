import Lean.Data.Json
import Dovetail.Exchange.Auction.Basic

/-! Trusted executor glue for auction packages. An entrypoint is
`def main : IO UInt32 := Dovetail.Exchange.Auction.Exec.serve Candidate.code`.
It reads one JSON object on stdin,
  {"others": [[v_0, ..., v_31], [..], [..]], "bid": [v_0, ..., v_31]}
where each list gives a whole-number value to the 32 bundles by bitmask (entry `k` is the bundle of
the goods whose bit is set in `k`), `others` are bidders 1..3 and `bid` is the client's (bidder 0).
It prints the client's outcome only: {"bundle": [goods...], "payment": "p"} with the payment as an
exact rational ("41" or "83/2"). Anything else is rejected with exit code 1. -/
namespace Dovetail.Exchange.Auction.Exec
open Lean

/-- The bitmask of a bundle. -/
def mask (s : Finset (Fin goods)) : ℕ := ∑ k ∈ s, 2 ^ k.val

def bidOfTable (table : Array ℕ) : Bid := fun s => table.getD (mask s) 0

def natOfJson : Json → Except String ℕ
  | .num n => if n.exponent = 0 ∧ 0 ≤ n.mantissa then pure n.mantissa.toNat
              else throw "bid values must be whole numbers ≥ 0"
  | _ => throw "bid values must be numbers"

def tableOfJson (j : Json) : Except String (Array ℕ) := do
  let values ← j.getArr?
  if values.size ≠ 2 ^ goods then throw s!"a bid must list {2 ^ goods} bundle values"
  values.mapM natOfJson

def profileOf (others : Array (Array ℕ)) (bid : Array ℕ) : Profile := fun i =>
  if i.val = 0 then bidOfTable bid else bidOfTable (others.getD (i.val - 1) #[])

def ratText (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

def process (code : Code) (input : Json) : Except String Json := do
  let others ← (← input.getObjVal? "others").getArr?
  if others.size ≠ bidders - 1 then throw s!"others must list {bidders - 1} bids"
  let others ← others.mapM tableOfJson
  let bid ← tableOfJson (← input.getObjVal? "bid")
  let out := code (profileOf others bid)
  let won := (List.finRange goods).filter (fun k => out.assignment k = some client)
  pure (Json.mkObj [("bundle", Json.arr (won.map (fun k => Json.num k.val)).toArray),
                    ("payment", Json.str (ratText (out.payments client)))])

partial def readAll (stream : IO.FS.Stream) (acc : String := "") : IO String := do
  let line ← stream.getLine
  if line.isEmpty then pure acc else readAll stream (acc ++ line)

def serve (code : Code) : IO UInt32 := do
  let text ← readAll (← IO.getStdin)
  match Json.parse text >>= process code with
  | .ok out =>
    IO.println out.compress
    pure 0
  | .error message =>
    IO.eprintln s!"error: {message}"
    pure 1

end Dovetail.Exchange.Auction.Exec
