import Lean.Data.Json
import Dovetail.Exchange.Auction.Basic

/-! Trusted executor glue for auction packages. An entrypoint is
`def main : IO UInt32 := Dovetail.Exchange.Auction.Exec.serve Candidate.code`.
It reads one JSON object on stdin,
  {"others": [[v_0, ..., v_31], [..], [..]], "bid": [v_0, ..., v_31]}
where each list gives a whole-number value to the 32 bundles by bitmask (entry `k` is the bundle of
the goods whose bit is set in `k`), `others` are bidders 1..3 and `bid` is the client's (bidder 0).
It prints the client's outcome: {"bundle": [goods...], "payment": "p"} with the payment as an exact
rational ("41" or "83/2"). `serveOpen` (an auction whose result is public) adds the whole outcome,
{"outcome": {"bundles": [[goods...] per bidder], "payments": ["p" per bidder], "welfare": "w"}}, with
the reported welfare of the chosen assignment. Anything else is rejected with exit code 1. -/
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

/-- The goods bidder `i` receives, as JSON numbers. -/
def goodsOf (out : Result) (i : Fin bidders) : Json :=
  Json.arr (((List.finRange goods).filter (fun k => out.assignment k = some i)).map (fun k => Json.num k.val)).toArray

/-- Every bidder's goods and payment, and the reported welfare of the assignment. -/
def outcome (p : Profile) (out : Result) : Json :=
  Json.mkObj [("bundles", Json.arr ((List.finRange bidders).map (goodsOf out)).toArray),
              ("payments", Json.arr ((List.finRange bidders).map (fun i => Json.str (ratText (out.payments i)))).toArray),
              ("welfare", Json.str (ratText (welfare p out.assignment)))]

/-- Run `code` on the input; with `whole`, the whole outcome is printed too. -/
def process (code : Code) (input : Json) (whole : Bool := false) : Except String Json := do
  let others ← (← input.getObjVal? "others").getArr?
  if others.size ≠ bidders - 1 then throw s!"others must list {bidders - 1} bids"
  let others ← others.mapM tableOfJson
  let bid ← tableOfJson (← input.getObjVal? "bid")
  let profile := profileOf others bid
  let out := code profile
  let mine := [("bundle", goodsOf out client), ("payment", Json.str (ratText (out.payments client)))]
  pure (Json.mkObj (if whole then mine ++ [("outcome", outcome profile out)] else mine))

partial def readAll (stream : IO.FS.Stream) (acc : String := "") : IO String := do
  let line ← stream.getLine
  if line.isEmpty then pure acc else readAll stream (acc ++ line)

def serveWith (code : Code) (whole : Bool) : IO UInt32 := do
  let text ← readAll (← IO.getStdin)
  match Json.parse text >>= (process code · whole) with
  | .ok out =>
    IO.println out.compress
    pure 0
  | .error message =>
    IO.eprintln s!"error: {message}"
    pure 1

/-- The client's outcome only (sealed-bid, the other bids and results stay private). -/
def serve (code : Code) : IO UInt32 := serveWith code false

/-- The client's outcome and the whole outcome (an auction whose result is public). -/
def serveOpen (code : Code) : IO UInt32 := serveWith code true

end Dovetail.Exchange.Auction.Exec
