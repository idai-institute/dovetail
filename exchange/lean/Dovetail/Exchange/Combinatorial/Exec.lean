import Lean.Data.Json
import Std.Data.TreeMap.Raw.Basic
import Dovetail.Exchange.Combinatorial.Basic

set_option autoImplicit false

/-! Trusted executor glue for combinatorial-auction packages. An entrypoint is
`def main : IO UInt32 := Dovetail.Exchange.Combinatorial.Exec.serve Candidate.code`; the size
(bidders, items, value bound) is the code's. It reads one JSON object on stdin,
  {"bids": [bid of bidder 1, ...], "bid": bid of bidder 0}
with lean2exec's bid forms: `null` (abstain), `{"wants": [items], "value": v}` (v for any bundle that
contains those items) or `{"bundles": [{"items": [...], "value": v}, ...]}` (exact bundles; unlisted
bundles are worth 0). Items are numbered from 0, values are whole numbers from 0 to the bound. It
prints the client's items and payment and, for both parties, the whole outcome:
  {"items": [...], "payment": "p", "outcome": {"assignment": [bidder or null per item],
   "bundles": [[items] per bidder], "payments": ["p" per bidder], "welfare": "w"}}
with exact rationals ("41" or "83/2"). Anything else is rejected with exit code 1. -/
namespace Dovetail.Exchange.Combinatorial.Exec
open Lean Dovetail.Mechanisms.Combinatorial
variable {n m bound : ℕ}

def natOfJson (what : String) : Json → Except String ℕ
  | .num v => if v.exponent = 0 ∧ 0 ≤ v.mantissa then pure v.mantissa.toNat
              else throw s!"{what}: expected a whole number ≥ 0"
  | j => throw s!"{what}: expected a number, got {j.compress}"

def finOfJson (k : ℕ) (what : String) (j : Json) : Except String (Fin k) := do
  let v ← natOfJson what j
  if h : v < k then pure ⟨v, h⟩ else throw s!"{what}: {v} is out of range (0 to {k - 1})"

def itemsOfJson (m : ℕ) (what : String) (j : Json) : Except String (Finset (Fin m)) := do
  let items ← (← j.getArr?).toList.mapM (finOfJson m s!"{what} item")
  pure items.toFinset

/-- Rejects an object with a key outside `allowed` (a misspelt key must not be silently ignored). -/
def onlyKeys (allowed : List String) (what : String) : Json → Except String Unit
  | .obj kvs => match kvs.keys.find? (fun k => !allowed.contains k) with
    | some k => throw s!"{what}: unknown key '{k}' (allowed: {allowed})"
    | none => pure ()
  | j => throw s!"{what}: expected an object, got {j.compress}"

/-- One bid in lean2exec's format; `none` abstains. -/
def bidOfJson (m bound : ℕ) (what : String) (j : Json) : Except String (Option (Bid m bound)) := do
  if j.isNull then return none
  match (j.getObjVal? "wants").toOption, (j.getObjVal? "bundles").toOption with
  | some w, none =>
    onlyKeys ["wants", "value"] what j
    let wanted ← itemsOfJson m s!"{what}.wants" w
    let v ← finOfJson (bound + 1) s!"{what}.value" (← j.getObjVal? "value")
    pure (some fun received => if wanted ⊆ received then v else 0)
  | none, some bs =>
    onlyKeys ["bundles"] what j
    let entries ← (← bs.getArr?).toList.mapM fun e => do
      onlyKeys ["items", "value"] s!"{what}.bundles" e
      let items ← itemsOfJson m s!"{what}.bundles" (← e.getObjVal? "items")
      let v ← finOfJson (bound + 1) s!"{what}.bundles value" (← e.getObjVal? "value")
      pure (items, v)
    if (entries.map (·.1)).eraseDups.length ≠ entries.length then
      throw s!"{what}.bundles: a bundle is listed twice"
    pure (some fun received => ((entries.find? (fun e => decide (e.1 = received))).map (·.2)).getD 0)
  | _, _ => throw s!"{what}: give null, 'wants' and 'value', or 'bundles'"

def ratText (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- The items bidder `i` receives, as JSON numbers. -/
def itemsOf (out : Result n m bound) (i : Fin n) : Json :=
  Json.arr (((List.finRange m).filter (fun k => out.assignment k = some i)).map (fun k => Json.num k.val)).toArray

/-- Every item's bidder, every bidder's items and payment, and the reported welfare. -/
def outcome (r : Profile n m bound) (out : Result n m bound) : Json :=
  Json.mkObj [("assignment", Json.arr ((List.finRange m).map fun k =>
                  match out.assignment k with
                  | some i => Json.num i.val
                  | none => Json.null).toArray),
              ("bundles", Json.arr ((List.finRange n).map (itemsOf out)).toArray),
              ("payments", Json.arr ((List.finRange n).map fun i => Json.str (ratText (out.payments i))).toArray),
              ("welfare", Json.str (ratText (welfare r out.assignment)))]

/-- Run `code` on the input: the client is bidder 0, `bids` are bidders 1 to n-1. -/
def process (code : Code n m bound) (input : Json) : Except String Json := do
  onlyKeys ["bids", "bid"] "input" input
  let client : Fin n ← if h : 0 < n then pure ⟨0, h⟩ else throw "the auction has no bidders"
  let others ← (← input.getObjVal? "bids").getArr?
  if others.size ≠ n - 1 then throw s!"bids must list {n - 1} bids (bidders 1 to {n - 1})"
  let others ← others.toList.mapIdxM fun k b => bidOfJson m bound s!"bid of bidder {k + 1}" b
  let mine ← bidOfJson m bound "bid" (← input.getObjVal? "bid")
  let profile : Profile n m bound := fun i => if i.val = 0 then mine else others.getD (i.val - 1) none
  let out := code profile
  pure (Json.mkObj [("items", itemsOf out client), ("payment", Json.str (ratText (out.payments client))),
                    ("outcome", outcome profile out)])

partial def readAll (stream : IO.FS.Stream) (acc : String := "") : IO String := do
  let line ← stream.getLine
  if line.isEmpty then pure acc else readAll stream (acc ++ line)

/-- Serve one auction: the client's items and payment, and the whole outcome for both parties. -/
def serve (code : Code n m bound) : IO UInt32 := do
  let text ← readAll (← IO.getStdin)
  match Json.parse text >>= process code with
  | .ok out =>
    IO.println out.compress
    pure 0
  | .error message =>
    IO.eprintln s!"error: {message}"
    pure 1

end Dovetail.Exchange.Combinatorial.Exec
