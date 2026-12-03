import Dovetail.Privacy.SecretSharing.Linear
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! Additive sharing as a linear scheme.

The dealer draws one random value for each shareholder but one. Those
shareholders hold their random values; the remaining one holds the secret minus
their sum. All the shares add up to the secret.

This is the sharing behind the dining cryptographers, and the opposite extreme
from a low threshold: the set of all shareholders is qualified, and every set
that misses even one shareholder is blind. So every shareholder is needed, and
one that stays silent leaves the others with nothing. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators

/-- Only the shareholder `none` has the secret in its share. -/
def additiveScale (F κ : Type) [CommRing F] : Option κ → F
  | none => 1
  | some _ => 0

/-- Shareholder `some m` holds the random value `m`; shareholder `none` holds
minus every random value. -/
def additiveMix (F : Type) {κ : Type} [CommRing F] [DecidableEq κ] : Option κ → κ → F
  | none, _ => -1
  | some held, m => if held = m then 1 else 0

/-- Additive sharing among the shareholders `Option κ`. -/
def additive (F κ : Type) [CommRing F] [DecidableEq κ] : Scheme F (Option κ) κ :=
  ⟨additiveScale F κ, additiveMix F⟩

variable {F κ : Type} [CommRing F] [Fintype κ] [DecidableEq κ]

/-- Summing over the index type the indicator of a single index gives one. -/
theorem sum_hit (t : κ) : ∑ m : κ, (if m = t then (1 : F) else 0) = 1 := by
  have single : ∑ m : κ, (if m = t then (1 : F) else 0) = (if t = t then (1 : F) else 0) := by
    refine Finset.sum_eq_single t ?_ ?_
    · intro j _ other
      exact ite_eq_right other
    · intro absent
      exact absurd (Finset.mem_univ t) absent
  exact single.trans (ite_eq_left rfl)

/-- Summing a function against the indicator of a single index gives the function's value at that
index. -/
theorem sum_pick (f : κ → F) (t : κ) : ∑ m : κ, (if t = m then (1 : F) else 0) * f m = f t := by
  have single : ∑ m : κ, (if t = m then (1 : F) else 0) * f m =
      (if t = t then (1 : F) else 0) * f t := by
    refine Finset.sum_eq_single t ?_ ?_
    · intro j _ other
      have off : (if t = j then (1 : F) else 0) = 0 := ite_eq_right (Ne.symm other)
      exact (congrArg (fun z => z * f j) off).trans (zero_mul _)
    · intro absent
      exact absurd (Finset.mem_univ t) absent
  have on : (if t = t then (1 : F) else 0) = 1 := ite_eq_left rfl
  exact single.trans ((congrArg (fun z => z * f t) on).trans (one_mul _))

/-- A shareholder that holds a random value holds exactly that. -/
theorem additive_share_some (s : F) (a : κ → F) (held : κ) :
    (additive F κ).share s a (some held) = a held := by
  show (0 : F) * s + ∑ m : κ, (if held = m then (1 : F) else 0) * a m = a held
  rw [zero_mul, zero_add]
  exact sum_pick a held

/-- The remaining shareholder holds the secret minus the random values. -/
theorem additive_share_none (s : F) (a : κ → F) :
    (additive F κ).share s a none = s - ∑ m : κ, a m := by
  show (1 : F) * s + ∑ m : κ, (-1 : F) * a m = s - ∑ m : κ, a m
  rw [one_mul, ← Finset.mul_sum]
  ring

/-- All the shareholders together are qualified: the shares add up to the secret. -/
theorem additive_all_qualified (F κ : Type) [CommRing F] [Fintype κ] [DecidableEq κ] :
    (additive F κ).Qualified Finset.univ := by
  have unit : ∑ i : Option κ, (1 : F) * additiveScale F κ i = 1 := by
    have whole : ∑ i : Option κ, (1 : F) * additiveScale F κ i =
        (1 : F) * additiveScale F κ none + ∑ m : κ, (1 : F) * additiveScale F κ (some m) :=
      Fintype.sum_option (fun i : Option κ => (1 : F) * additiveScale F κ i)
    have first : (1 : F) * additiveScale F κ none = 1 := mul_one _
    have others : ∑ m : κ, (1 : F) * additiveScale F κ (some m) = 0 :=
      Finset.sum_eq_zero (fun m _ => mul_zero _)
    rw [whole, first, others, add_zero]
  have cancel : ∀ m : κ, ∑ i : Option κ, (1 : F) * additiveMix F i m = 0 := by
    intro m
    have whole : ∑ i : Option κ, (1 : F) * additiveMix F i m =
        (1 : F) * additiveMix F none m + ∑ held : κ, (1 : F) * additiveMix F (some held) m :=
      Fintype.sum_option (fun i : Option κ => (1 : F) * additiveMix F i m)
    have first : (1 : F) * additiveMix F none m = -1 := one_mul _
    have plain : ∑ held : κ, (1 : F) * additiveMix F (some held) m =
        ∑ held : κ, (if held = m then (1 : F) else 0) :=
      Finset.sum_congr rfl (fun held _ => one_mul _)
    have others : ∑ held : κ, (1 : F) * additiveMix F (some held) m = 1 :=
      plain.trans (sum_hit m)
    rw [whole, first, others]
    ring
  exact ⟨fun _ => 1, unit, cancel⟩

/-- Any set that misses a shareholder is blind. -/
theorem additive_proper_blind (S : Finset (Option κ)) (out : Option κ) (missing : out ∉ S) :
    (additive F κ).Blind S := by
  cases out with
  | none =>
    refine ⟨fun _ => 0, fun i member => ?_⟩
    cases i with
    | none => exact absurd member missing
    | some held =>
      show ∑ m : κ, additiveMix F (some held) m * (0 : F) = 0
      exact Finset.sum_eq_zero (fun m _ => mul_zero _)
  | some gone =>
    refine ⟨fun m => if m = gone then -1 else 0, fun i member => ?_⟩
    cases i with
    | none =>
      show ∑ m : κ, (-1 : F) * (if m = gone then (-1 : F) else 0) = 1
      have each : ∀ m ∈ (Finset.univ : Finset κ),
          (-1 : F) * (if m = gone then (-1 : F) else 0) = (if m = gone then (1 : F) else 0) := by
        intro m _
        by_cases hit : m = gone
        · have before : (if m = gone then (-1 : F) else 0) = -1 := ite_eq_left hit
          have after : (if m = gone then (1 : F) else 0) = 1 := ite_eq_left hit
          rw [before, after]
          ring
        · have before : (if m = gone then (-1 : F) else 0) = 0 := ite_eq_right hit
          have after : (if m = gone then (1 : F) else 0) = 0 := ite_eq_right hit
          rw [before, after, mul_zero]
      exact (Finset.sum_congr rfl each).trans (sum_hit gone)
    | some held =>
      have apart : held ≠ gone := by
        intro same
        rw [same] at member
        exact missing member
      show ∑ m : κ, (if held = m then (1 : F) else 0) * (if m = gone then (-1 : F) else 0) = 0
      have picked := sum_pick (fun m : κ => if m = gone then (-1 : F) else 0) held
      exact picked.trans (ite_eq_right apart)

/-- Any set that misses a shareholder sees the same law for every secret. -/
theorem additive_private [Fintype F] [DecidableEq F] (S : Finset (Option κ)) (out : Option κ)
    (missing : out ∉ S) (s s' : F) :
    (additive F κ).viewLaw S s = (additive F κ).viewLaw S s' :=
  (additive F κ).blind_private S (additive_proper_blind S out missing) s s'

end Dovetail.Privacy.SecretSharing
