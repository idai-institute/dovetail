import Dovetail.Privacy.DiningCryptographers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Linear secret sharing.

A dealer holds a secret, an element of a commutative ring, and draws some
random values. Each shareholder receives a fixed multiple of the secret plus a
fixed linear combination of the random values. Shamir's threshold scheme and
additive sharing are both of this kind.

Two properties of a set of shareholders are defined from the coefficients alone.

* The set is *qualified* if some weights on it pick up the secret exactly once
  and cancel every random value. The weighted sum of its shares is then the
  secret, so its shares determine the secret.
* The set is *blind* if some choice of the random values adds to each of its
  shares exactly what a unit of the secret would add. Shifting the random
  values by a multiple of that choice turns a sharing of one secret into a
  sharing of any other without changing any share in the set. So for uniform
  random values the shares of the set have the same law for every secret.

No set is both. A qualified set's shares have different laws for different
secrets. Shares add: the sum of two sharings is a sharing of the sum.

That every set is one or the other holds over a field and is not shown here. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators

/-- A linear scheme: how much of the secret, and how much of each random value,
enters each shareholder's share. -/
structure Scheme (F ι κ : Type) where
  scale : ι → F
  mix : ι → κ → F

namespace Scheme

section Algebra
variable {F ι κ : Type} [CommRing F] [Fintype κ] (L : Scheme F ι κ)

/-- The share of shareholder `i` for secret `s` and random values `a`. -/
def share (s : F) (a : κ → F) (i : ι) : F := L.scale i * s + ∑ m, L.mix i m * a m

/-- Some weights on the set pick up the secret once and cancel the randomness. -/
def Qualified (S : Finset ι) : Prop :=
  ∃ w : ι → F, ∑ i ∈ S, w i * L.scale i = 1 ∧ ∀ m, ∑ i ∈ S, w i * L.mix i m = 0

/-- Some random values add to each share in the set what a unit of the secret adds. -/
def Blind (S : Finset ι) : Prop :=
  ∃ a₀ : κ → F, ∀ i ∈ S, ∑ m, L.mix i m * a₀ m = L.scale i

/-- With such weights, the weighted sum of the shares is the secret. -/
theorem recombine (S : Finset ι) (w : ι → F) (unit : ∑ i ∈ S, w i * L.scale i = 1)
    (cancel : ∀ m, ∑ i ∈ S, w i * L.mix i m = 0) (s : F) (a : κ → F) :
    ∑ i ∈ S, w i * L.share s a i = s := by
  have split : ∀ i ∈ S, w i * L.share s a i =
      w i * L.scale i * s + ∑ m, w i * L.mix i m * a m := by
    intro i _
    simp only [share, mul_add, Finset.mul_sum, mul_assoc]
  have secret : ∑ i ∈ S, w i * L.scale i * s = s := by
    rw [← Finset.sum_mul, unit, one_mul]
  have noise : ∑ i ∈ S, ∑ m, w i * L.mix i m * a m = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun m _ => by rw [← Finset.sum_mul, cancel m, zero_mul])
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, secret, noise, add_zero]

/-- The shares of a qualified set determine the secret. -/
theorem qualified_determines (S : Finset ι) (qualified : L.Qualified S) (s s' : F)
    (a a' : κ → F) (same : ∀ i ∈ S, L.share s a i = L.share s' a' i) : s = s' := by
  obtain ⟨w, unit, cancel⟩ := qualified
  have left := L.recombine S w unit cancel s a
  have right := L.recombine S w unit cancel s' a'
  have equal : ∑ i ∈ S, w i * L.share s a i = ∑ i ∈ S, w i * L.share s' a' i :=
    Finset.sum_congr rfl (fun i member => by rw [same i member])
  exact left.symm.trans (equal.trans right)

/-- Shifting the random values by a multiple of a blinding choice moves the
secret and leaves the share as it was. -/
theorem share_shift (i : ι) (a₀ : κ → F) (fits : ∑ m, L.mix i m * a₀ m = L.scale i)
    (s δ : F) (a : κ → F) :
    L.share s (fun m => a m + δ * a₀ m) i = L.share (s + δ) a i := by
  have expand : ∑ m, L.mix i m * (a m + δ * a₀ m) =
      ∑ m, L.mix i m * a m + δ * ∑ m, L.mix i m * a₀ m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  show L.scale i * s + ∑ m, L.mix i m * (a m + δ * a₀ m) =
    L.scale i * (s + δ) + ∑ m, L.mix i m * a m
  rw [expand, fits]
  ring

/-- Shares add: the sum of two sharings is a sharing of the sum of the secrets. -/
theorem share_add (s s' : F) (a a' : κ → F) (i : ι) :
    L.share (s + s') (fun m => a m + a' m) i = L.share s a i + L.share s' a' i := by
  have split : ∑ m, L.mix i m * (a m + a' m) =
      ∑ m, L.mix i m * a m + ∑ m, L.mix i m * a' m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => mul_add _ _ _)
  show L.scale i * (s + s') + ∑ m, L.mix i m * (a m + a' m) =
    (L.scale i * s + ∑ m, L.mix i m * a m) + (L.scale i * s' + ∑ m, L.mix i m * a' m)
  rw [split]
  ring

/-- No set is both qualified and blind. -/
theorem not_qualified_and_blind [Nontrivial F] (S : Finset ι) (qualified : L.Qualified S)
    (blind : L.Blind S) : False := by
  obtain ⟨w, unit, cancel⟩ := qualified
  obtain ⟨a₀, fits⟩ := blind
  have isOne : ∑ i ∈ S, w i * ∑ m, L.mix i m * a₀ m = 1 := by
    have same : ∑ i ∈ S, w i * ∑ m, L.mix i m * a₀ m = ∑ i ∈ S, w i * L.scale i :=
      Finset.sum_congr rfl (fun i member => by rw [fits i member])
    exact same.trans unit
  have isZero : ∑ i ∈ S, w i * ∑ m, L.mix i m * a₀ m = 0 := by
    have inner : ∀ i ∈ S, w i * ∑ m, L.mix i m * a₀ m = ∑ m, w i * L.mix i m * a₀ m := by
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => (mul_assoc _ _ _).symm)
    have swap : ∑ i ∈ S, ∑ m, w i * L.mix i m * a₀ m =
        ∑ m, ∑ i ∈ S, w i * L.mix i m * a₀ m := Finset.sum_comm
    have each : ∑ m, ∑ i ∈ S, w i * L.mix i m * a₀ m = 0 :=
      Finset.sum_eq_zero (fun m _ => by rw [← Finset.sum_mul, cancel m, zero_mul])
    exact (Finset.sum_congr rfl inner).trans (swap.trans each)
  exact one_ne_zero (isOne.symm.trans isZero)

end Algebra

section Law
variable {F ι κ : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (L : Scheme F ι κ)

/-- What a set of shareholders sees: its own shares, and nothing of the others'. -/
def view (S : Finset ι) (s : F) (a : κ → F) : ι → F :=
  fun i => if i ∈ S then L.share s a i else 0

/-- The law of what a set sees when the random values are uniform. -/
def viewLaw (S : Finset ι) (s : F) : PMF (ι → F) := Sampling.law (L.view S s)

/-- Perfect privacy: what a blind set sees has the same law for every secret. -/
theorem blind_private (S : Finset ι) (blind : L.Blind S) (s s' : F) :
    L.viewLaw S s = L.viewLaw S s' := by
  obtain ⟨a₀, fits⟩ := blind
  have moved : L.view S s' =
      fun a => L.view S s ((Equiv.addRight (fun m : κ => (s' - s) * a₀ m)) a) := by
    funext a i
    show (if i ∈ S then L.share s' a i else 0) =
      (if i ∈ S then L.share s (fun m => a m + (s' - s) * a₀ m) i else 0)
    by_cases member : i ∈ S
    · have left : (if i ∈ S then L.share s' a i else 0) = L.share s' a i :=
        ite_eq_left member
      have right : (if i ∈ S then L.share s (fun m => a m + (s' - s) * a₀ m) i else 0) =
          L.share s (fun m => a m + (s' - s) * a₀ m) i := ite_eq_left member
      have shifted := L.share_shift i a₀ (fits i member) s (s' - s) a
      have target : s + (s' - s) = s' := by ring
      rw [left, right, shifted, target]
    · have left : (if i ∈ S then L.share s' a i else 0) = 0 := ite_eq_right member
      have right : (if i ∈ S then L.share s (fun m => a m + (s' - s) * a₀ m) i else 0) = 0 :=
        ite_eq_right member
      rw [left, right]
  show Sampling.law (L.view S s) = Sampling.law (L.view S s')
  rw [moved]
  exact (Sampling.law_comp_equiv (Equiv.addRight (fun m : κ => (s' - s) * a₀ m))
    (L.view S s)).symm

/-- What a qualified set sees does not have the same law for two different
secrets: no value it can see under one secret can be seen under the other. -/
theorem qualified_reveals (S : Finset ι) (qualified : L.Qualified S) (s s' : F)
    (differ : s ≠ s') : L.viewLaw S s ≠ L.viewLaw S s' := by
  intro equal
  have here : L.view S s (fun _ : κ => (0 : F)) ∈ (L.viewLaw S s).support := by
    show L.view S s (fun _ : κ => (0 : F)) ∈
      ((PMF.uniformOfFintype (κ → F)).map (L.view S s)).support
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [equal] at here
  have there : L.view S s (fun _ : κ => (0 : F)) ∈
      ((PMF.uniformOfFintype (κ → F)).map (L.view S s')).support := here
  obtain ⟨a', _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp there
  refine differ (L.qualified_determines S qualified s s' (fun _ => 0) a' (fun i member => ?_))
  have seen : L.view S s' a' i = L.view S s (fun _ : κ => (0 : F)) i := congrFun same i
  have left : L.view S s' a' i = L.share s' a' i := ite_eq_left member
  have right : L.view S s (fun _ : κ => (0 : F)) i = L.share s (fun _ => 0) i :=
    ite_eq_left member
  exact right.symm.trans (seen.symm.trans left)

end Law
end Scheme
end Dovetail.Privacy.SecretSharing
