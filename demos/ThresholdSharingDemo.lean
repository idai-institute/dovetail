import Dovetail.Examples.ThresholdSharingAssumptions
import Lean.Data.Json

open Dovetail.Privacy.SecretSharing Dovetail.Examples.ThresholdSharing

/-! Deals the secret three among five shareholders over the field with seven
elements, with degree two, and reconstructs it. The shares are computed by the
scheme's own share function. Reconstruction is recomputed here by
interpolation at zero, since the certified one is stated with polynomials and
does not run. It prints the shares, the reconstruction from two sets of three
and from all five, and, for each candidate secret, the number of coefficient
pairs under which two shareholders, and three, would hold what they hold. It
also prints what a changed share, zero coefficients, a point at zero and two
equal points give. -/

def holders : List (Fin 5) := List.finRange 5

def elements : List (ZMod 7) := (List.range 7).map fun k => (k : ZMod 7)

def coefficients (first second : ZMod 7) : Fin 2 → ZMod 7 :=
  fun m => if m = 0 then first else second

def sharesOf (point : Fin 5 → ZMod 7) (secret : ZMod 7) (a : Fin 2 → ZMod 7) :
    Fin 5 → ZMod 7 :=
  (shamir 2 point).share secret a

/-- The interpolation weight at zero of a shareholder within a list. -/
def weightIn (point : Fin 5 → ZMod 7) (S : List (Fin 5)) (i : Fin 5) : ZMod 7 :=
  (S.filter fun j => j != i).foldl (fun w j => w * point j * (point j - point i)⁻¹) 1

def reconstructFrom (point : Fin 5 → ZMod 7) (S : List (Fin 5)) (y : Fin 5 → ZMod 7) :
    ZMod 7 :=
  S.foldl (fun total i => total + weightIn point S i * y i) 0

/-- The number of coefficient pairs under which the shareholders of a list hold
the given values, for a candidate secret. -/
def ways (S : List (Fin 5)) (held : Fin 5 → ZMod 7) (secret : ZMod 7) : Nat :=
  ((elements.flatMap fun first => elements.map fun second => coefficients first second).filter
    fun a => S.all fun i => sharesOf typicalPoint secret a i == held i).length

def valuesJson (y : Fin 5 → ZMod 7) : Lean.Json :=
  Lean.toJson (holders.map fun i => (y i).val)

def main : IO Unit := do
  let secret : ZMod 7 := 3
  let a := coefficients 2 5
  let shares := sharesOf typicalPoint secret a
  let changed : Fin 5 → ZMod 7 := fun i => if i = 0 then shares 0 + 1 else shares i
  let output := Lean.Json.mkObj [
    ("protocol", .str "threshold-sharing"),
    ("field", Lean.toJson (7 : Nat)),
    ("degree", Lean.toJson (2 : Nat)),
    ("points", valuesJson typicalPoint),
    ("secret", Lean.toJson secret.val),
    ("coefficients", Lean.toJson [(2 : Nat), 5]),
    ("shares", valuesJson shares),
    ("reconstruct_first_three",
      Lean.toJson (reconstructFrom typicalPoint [0, 1, 2] shares).val),
    ("reconstruct_last_three",
      Lean.toJson (reconstructFrom typicalPoint [2, 3, 4] shares).val),
    ("reconstruct_all", Lean.toJson (reconstructFrom typicalPoint holders shares).val),
    ("ways_for_two_holders", Lean.toJson (elements.map fun s => ways [0, 1] shares s)),
    ("ways_for_three_holders", Lean.toJson (elements.map fun s => ways [0, 1, 2] shares s)),
    ("changed_share_reconstruction",
      Lean.toJson (reconstructFrom typicalPoint [0, 1, 2] changed).val),
    ("zero_coefficient_shares", valuesJson (sharesOf typicalPoint secret (coefficients 0 0))),
    ("zero_point_share", Lean.toJson (sharesOf zeroedPoint secret a 0).val),
    ("equal_point_shares", valuesJson (sharesOf clashPoint secret a))]
  IO.println output.compress
