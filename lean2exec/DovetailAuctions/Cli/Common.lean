import Lean.Data.Json
import DovetailAuctions.Guarantees

/-! # Interface helpers (not proved)

Input parsing and range checks, and the `Report` record that a mechanism run
returns. Nothing here computes a mechanism result; results come from
`DovetailAuctions.Core`. -/

namespace DovetailAuctions.Cli
open Lean (Json toJson)

/-- Parsing and validation; an error is an invalid input (exit code 2). -/
abbrev Parse := Except String

/-- Mechanism inputs: the keys of the JSON input object, after command-line flags
have been merged in (flags take precedence). -/
abbrev Inputs := List (String × Json)

def Inputs.get? (ins : Inputs) (key : String) : Option Json :=
  (ins.find? (·.1 == key)).map (·.2)

/-- Rejects keys a mechanism does not use, so that typos are not silently ignored. -/
def Inputs.only (ins : Inputs) (allowed : List String) : Parse Unit := do
  for (k, _) in ins do
    unless allowed.contains k do
      throw s!"unknown input '{k}' (this mechanism accepts: {", ".intercalate allowed})"

/-- The result of running one mechanism. -/
structure Report where
  /-- Human-readable result lines. -/
  lines : List String
  /-- The same result as JSON fields. -/
  json : List (String × Json)
  /-- An internal consistency check on the printed numbers (for example, a money
  total equal to the proved constant). It should never fail; if it does, the
  program exits with status 1. -/
  consistent : Bool := true
  check : String := ""

/-! ## Reading values -/

/-- The key/value pairs of a JSON object. -/
def objInputs (j : Json) (what : String) : Parse Inputs :=
  match j with
  | .obj kvs => pure (Std.TreeMap.Raw.toList kvs)
  | _ => throw s!"{what}: expected an object, got {j.compress}"

/-- A whole number written as text. -/
def natOfStr (s what : String) : Parse Json :=
  match s.toNat? with
  | some n => pure (toJson n)
  | none => throw s!"{what}: expected a whole number, got '{s}'"

def getNat (j : Json) (what : String) : Parse Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"{what}: expected a whole number, got {j.compress}"

def getBool (j : Json) (what : String) : Parse Bool :=
  match j with
  | .bool b => pure b
  | _ => throw s!"{what}: expected true or false, got {j.compress}"

def getStr (j : Json) (what : String) : Parse String :=
  match j with
  | .str s => pure s
  | _ => throw s!"{what}: expected a string, got {j.compress}"

def getArr (j : Json) (what : String) : Parse (Array Json) :=
  match j with
  | .arr a => pure a
  | _ => throw s!"{what}: expected a list, got {j.compress}"

def required (ins : Inputs) (key : String) : Parse Json :=
  match ins.get? key with
  | some j => pure j
  | none => throw s!"missing input '{key}'"

/-- A whole number in `0..hi`, as `Fin (hi + 1)`. -/
def finUpTo (hi : Nat) (j : Json) (what : String) : Parse (Fin (hi + 1)) := do
  if j matches .null then
    throw s!"{what}: a value is required here (abstaining is not possible in this mechanism)"
  let n ← getNat j what
  if h : n < hi + 1 then pure ⟨n, h⟩
  else throw s!"{what}: {n} is out of range (allowed: 0 to {hi})"

/-- A whole number in `0..hi`, or `null` / `-` for abstaining. -/
def optFinUpTo (hi : Nat) (j : Json) (what : String) : Parse (Option (Fin (hi + 1))) :=
  match j with
  | .null => pure none
  | _ => some <$> finUpTo hi j what

/-- An index in `0..k-1`. -/
def index (k : Nat) (j : Json) (what : String) : Parse (Fin k) := do
  let n ← getNat j what
  if h : n < k then pure ⟨n, h⟩
  else throw s!"{what}: {n} is out of range (allowed: 0 to {k - 1})"

/-- A list of exactly `len` entries. -/
def exactly (len : Nat) (j : Json) (what : String) : Parse (Array Json) := do
  let a ← getArr j what
  unless a.size == len do
    throw s!"{what}: expected exactly {len} entries, got {a.size}"
  pure a

/-- A function on `Fin len` read from a list of exactly `len` entries. `label i`
names entry `i` in error messages (for example "bid of bidder 0"); by default it is
the JSON path `what[i]`. -/
def vector {α : Type} [Inhabited α] (len : Nat) (j : Json) (what : String)
    (entry : Json → String → Parse α) (label : Nat → String := fun i => s!"{what}[{i}]") :
    Parse (Fin len → α) := do
  let a ← exactly len j what
  let values ← a.mapIdxM fun i x => entry x (label i)
  pure fun i => values[i.val]!

/-! ## Writing values -/

def ratToJson (q : ℚ) : Json := .str (toString q)

def optionToJson {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

def listOf {n : Nat} {α : Type} (f : Fin n → α) : List α := (List.finRange n).map f

def showList {α : Type} [ToString α] (xs : List α) : String :=
  ", ".intercalate (xs.map toString)

def plural (n : Nat) (word : String) : String :=
  s!"{n} {word}{if n == 1 then "" else "s"}"

def showItems (items : List Nat) : String :=
  if items.isEmpty then "nothing" else s!"item{if items.length == 1 then "" else "s"} {showList items}"

def showBid {k : Nat} : Option (Fin k) → String
  | none => "abstained"
  | some b => toString b.val

end DovetailAuctions.Cli
