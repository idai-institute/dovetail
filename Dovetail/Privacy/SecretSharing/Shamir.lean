import Dovetail.Privacy.SecretSharing.Linear
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Shamir's threshold scheme over any field.

There are `n` shareholders, each with a point of the field; the points are
distinct and none is zero. The dealer holds a secret `s` and draws `d`
coefficients. Shareholder `i` receives the value at its point of the polynomial
with constant term `s` and those coefficients. This is a linear scheme, and in
Shamir's notation a `(d + 1, n)` threshold scheme.

* Any set of at least `d + 1` shareholders is qualified: the interpolation
  weights at zero recombine its shares into the secret.
* Any set of at most `d` shareholders is blind, so over a finite field its
  shares have the same law for every secret.
* The threshold is sharp: the shares of `d + 1` shareholders have different laws
  for different secrets.
* Shares add, so reconstruction from summed shares gives the sum of the secrets.
* Reconstruction does not authenticate. Any values at all, on at most `d + 1`
  shareholders, are the honest shares of some secret; and with exactly `d + 1`
  shareholders every one of them moves the result by changing its value.

Shamir argues privacy for exactly `d` shares by counting one polynomial for each
candidate secret. Here a set of any size up to `d` is handled at once, by
shifting the coefficients by those of a polynomial that is one at each of the
set's points and zero at zero. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators
open Polynomial

/-- The shareholders' points with zero added as the point of the secret. -/
def anchored {F : Type} [Field F] {n : ℕ} (point : Fin n → F) : Option (Fin n) → F
  | none => 0
  | some i => point i

/-- Zero at the secret's point and one at every shareholder's. -/
def mark (F : Type) [Field F] (n : ℕ) : Option (Fin n) → F
  | none => 0
  | some _ => 1

variable {F : Type} [Field F] {n : ℕ}

/-- Shamir's scheme of degree `d`: the share is the value at the shareholder's
point of the polynomial with constant term the secret. -/
def shamir (d : ℕ) (point : Fin n → F) : Scheme F (Fin n) (Fin d) where
  scale := fun _ => 1
  mix := fun i m => point i ^ (m.val + 1)

/-- In Shamir's scheme of degree `d`, a shareholder's share is the value at its point of the
polynomial whose constant term is the secret and whose other coefficients are the random values. -/
theorem shamir_share (d : ℕ) (point : Fin n → F) (s : F) (a : Fin d → F) (i : Fin n) :
    (shamir d point).share s a i = s + ∑ m : Fin d, a m * point i ^ (m.val + 1) := by
  show 1 * s + ∑ m : Fin d, point i ^ (m.val + 1) * a m =
    s + ∑ m : Fin d, a m * point i ^ (m.val + 1)
  rw [one_mul]
  exact congrArg (fun z => s + z) (Finset.sum_congr rfl (fun m _ => mul_comm _ _))

/-- The interpolation weight of shareholder `i` in the set `S`, at zero. -/
def weight (point : Fin n → F) (S : Finset (Fin n)) (i : Fin n) : F :=
  (Lagrange.basis S point i).eval 0

/-- Reconstruction: the value at zero of the polynomial through the set's
points and the given values. -/
def reconstruct (point : Fin n → F) (S : Finset (Fin n)) (y : Fin n → F) : F :=
  ∑ i ∈ S, weight point S i * y i

/-- The weights of a non-empty set sum to one. -/
theorem weights_unit (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (nonempty : S.Nonempty) :
    ∑ i ∈ S, weight point S i * (1 : F) = 1 := by
  have whole := congrArg (eval (0 : F))
    (Lagrange.sum_basis (s := S) (v := point) inj.injOn nonempty)
  rw [eval_finsetSum, eval_one] at whole
  exact (Finset.sum_congr rfl (fun i _ => mul_one _)).trans whole

/-- The weights of a set of more than `d` shareholders cancel every power of the
points from one to `d`. -/
theorem weights_cancel (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (large : d + 1 ≤ S.card) (m : Fin d) :
    ∑ i ∈ S, weight point S i * point i ^ (m.val + 1) = 0 := by
  have deg : ((X : F[X]) ^ (m.val + 1)).degree < (S.card : WithBot ℕ) := by
    rw [degree_X_pow]
    have small : m.val + 1 < S.card := by
      have bound := m.isLt
      omega
    exact_mod_cast small
  have raw := Lagrange.eq_interpolate (s := S) (v := point) (f := (X : F[X]) ^ (m.val + 1))
    inj.injOn deg
  have atNodes : (fun i => eval (point i) ((X : F[X]) ^ (m.val + 1))) =
      fun i => point i ^ (m.val + 1) :=
    funext (fun i => by rw [eval_pow, eval_X])
  have same : (X : F[X]) ^ (m.val + 1) =
      Lagrange.interpolate S point (fun i => point i ^ (m.val + 1)) :=
    raw.trans (congrArg (fun r => Lagrange.interpolate S point r) atNodes)
  have power : (0 : F) ^ (m.val + 1) = 0 := zero_pow (Nat.succ_ne_zero m.val)
  have left : eval 0 ((X : F[X]) ^ (m.val + 1)) = 0 := by
    rw [eval_pow, eval_X, power]
  have right : eval 0 (Lagrange.interpolate S point (fun i => point i ^ (m.val + 1))) =
      ∑ i ∈ S, weight point S i * point i ^ (m.val + 1) := by
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [eval_mul, eval_C]
    exact mul_comm _ _
  exact right.symm.trans ((congrArg (eval (0 : F)) same).symm.trans left)

/-- Any set of at least `d + 1` shareholders is qualified. -/
theorem shamir_qualified (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (large : d + 1 ≤ S.card) : (shamir d point).Qualified S :=
  ⟨weight point S, weights_unit point inj S (Finset.card_pos.mp (by omega)),
    fun m => weights_cancel d point inj S large m⟩

/-- Reconstruction from the honest shares of any `d + 1` or more shareholders
gives the secret, whatever the dealer's coefficients. -/
theorem reconstruct_shares (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (large : d + 1 ≤ S.card) (s : F) (a : Fin d → F) :
    reconstruct point S ((shamir d point).share s a) = s :=
  (shamir d point).recombine S (weight point S)
    (weights_unit point inj S (Finset.card_pos.mp (by omega)))
    (fun m => weights_cancel d point inj S large m) s a

/-- Reconstruction is additive in the values. -/
theorem reconstruct_add (point : Fin n → F) (S : Finset (Fin n)) (y y' : Fin n → F) :
    reconstruct point S (fun i => y i + y' i) =
      reconstruct point S y + reconstruct point S y' := by
  show ∑ i ∈ S, weight point S i * (y i + y' i) =
    ∑ i ∈ S, weight point S i * y i + ∑ i ∈ S, weight point S i * y' i
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => mul_add _ _ _)

/-- Reconstruction from shares added shareholder by shareholder gives the sum of
the secrets. -/
theorem reconstruct_summed (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (large : d + 1 ≤ S.card) (s s' : F) (a a' : Fin d → F) :
    reconstruct point S
      (fun i => (shamir d point).share s a i + (shamir d point).share s' a' i) = s + s' := by
  have joined : (fun i => (shamir d point).share s a i + (shamir d point).share s' a' i) =
      (shamir d point).share (s + s') (fun m => a m + a' m) :=
    funext (fun i => ((shamir d point).share_add s s' a a' i).symm)
  exact (congrArg (reconstruct point S) joined).trans
    (reconstruct_shares d point inj S large (s + s') (fun m => a m + a' m))

/-- A polynomial through at most `k + 1` distinct nodes has degree at most `k`. -/
theorem interpolate_natDegree_lt {ι : Type} [DecidableEq ι] (T : Finset ι) (v : ι → F)
    (r : ι → F) (vinj : Set.InjOn v (T : Set ι)) (k : ℕ) (bound : T.card ≤ k + 1) :
    (Lagrange.interpolate T v r).natDegree < k + 1 := by
  by_cases vanishes : Lagrange.interpolate T v r = 0
  · rw [vanishes, natDegree_zero]
    exact Nat.succ_pos k
  · have below : (Lagrange.interpolate T v r).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le (Lagrange.degree_interpolate_lt r vinj) (by exact_mod_cast bound)
    exact (natDegree_lt_iff_degree_lt vanishes).mpr below

/-- The value of a polynomial of degree at most `d` is its value at zero plus
the powers from one to `d` with its coefficients. -/
theorem eval_split (r : F[X]) (d : ℕ) (small : r.natDegree < d + 1) (x : F) :
    r.eval x = r.eval 0 + ∑ m : Fin d, x ^ (m.val + 1) * r.coeff (m.val + 1) := by
  have spread : r.eval x = ∑ k ∈ Finset.range (d + 1), r.coeff k * x ^ k :=
    eval_eq_sum_range' small x
  have peel : ∑ k ∈ Finset.range (d + 1), r.coeff k * x ^ k =
      ∑ k ∈ Finset.range d, r.coeff (k + 1) * x ^ (k + 1) + r.coeff 0 * x ^ 0 :=
    Finset.sum_range_succ' (fun k => r.coeff k * x ^ k) d
  have indexed : ∑ k ∈ Finset.range d, r.coeff (k + 1) * x ^ (k + 1) =
      ∑ m : Fin d, r.coeff (m.val + 1) * x ^ (m.val + 1) :=
    Finset.sum_range (fun k => r.coeff (k + 1) * x ^ (k + 1))
  have constant : r.coeff 0 * x ^ 0 = r.eval 0 := by
    rw [pow_zero, mul_one, coeff_zero_eq_eval_zero]
  have swap : ∑ m : Fin d, r.coeff (m.val + 1) * x ^ (m.val + 1) =
      ∑ m : Fin d, x ^ (m.val + 1) * r.coeff (m.val + 1) :=
    Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  rw [spread, peel, indexed, constant, swap]
  exact add_comm _ _

/-- If the shareholders' points are distinct and none of them is zero, the points stay distinct
when zero is added as the point of the secret. -/
theorem anchored_injective (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) : Function.Injective (anchored point) := by
  intro a b same
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact absurd same.symm (nonzero j)
  | some i =>
    cases b with
    | none => exact absurd same (nonzero i)
    | some j => exact congrArg some (inj same)

/-- The nodes used to blind a set: its shareholders' points and zero. -/
def nodes (S : Finset (Fin n)) : Finset (Option (Fin n)) := insert none (S.image some)

/-- The polynomial that is one at each point of the set and zero at zero. -/
def blinder (point : Fin n → F) (S : Finset (Fin n)) : F[X] :=
  Lagrange.interpolate (nodes S) (anchored point) (mark F n)

/-- Any set of at most `d` shareholders is blind. -/
theorem shamir_blind (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (S : Finset (Fin n)) (small : S.card ≤ d) :
    (shamir d point).Blind S := by
  have vinj : Set.InjOn (anchored point) (nodes S : Set (Option (Fin n))) :=
    (anchored_injective point inj nonzero).injOn
  have rawZero := Lagrange.eval_interpolate_at_node (mark F n) vinj
    (Finset.mem_insert_self none (S.image some))
  have atZero : (blinder point S).eval 0 = 0 := rawZero
  have atPoint : ∀ i ∈ S, (blinder point S).eval (point i) = 1 := by
    intro i member
    have rawPoint := Lagrange.eval_interpolate_at_node (mark F n) vinj
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some member))
    exact rawPoint
  have count : (nodes S).card ≤ d + 1 :=
    (Finset.card_insert_le none (S.image some)).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans small) 1)
  have low : (blinder point S).natDegree < d + 1 :=
    interpolate_natDegree_lt (nodes S) (anchored point) (mark F n) vinj d count
  refine ⟨fun m => (blinder point S).coeff (m.val + 1), fun i member => ?_⟩
  have split := eval_split (blinder point S) d low (point i)
  rw [atZero, zero_add, atPoint i member] at split
  exact split.symm

/-- Any values on at most `d + 1` shareholders are the honest shares of some
secret under some coefficients. -/
theorem any_values_are_shares (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (bound : S.card ≤ d + 1) (y : Fin n → F) :
    ∃ (s : F) (a : Fin d → F), ∀ i ∈ S, (shamir d point).share s a i = y i := by
  have vinj : Set.InjOn point (S : Set (Fin n)) := inj.injOn
  have low : (Lagrange.interpolate S point y).natDegree < d + 1 :=
    interpolate_natDegree_lt S point y vinj d bound
  refine ⟨(Lagrange.interpolate S point y).eval 0,
    fun m => (Lagrange.interpolate S point y).coeff (m.val + 1), fun i member => ?_⟩
  have split := eval_split (Lagrange.interpolate S point y) d low (point i)
  have node : eval (point i) (Lagrange.interpolate S point y) = y i :=
    Lagrange.eval_interpolate_at_node y vinj member
  show 1 * (Lagrange.interpolate S point y).eval 0 +
    ∑ m : Fin d, point i ^ (m.val + 1) * (Lagrange.interpolate S point y).coeff (m.val + 1) =
      y i
  rw [one_mul]
  exact split.symm.trans node

/-- With exactly `d + 1` shareholders, every one of them carries a non-zero
weight: none can be left out. -/
theorem weight_ne_zero (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (S : Finset (Fin n)) (full : S.card = d + 1)
    (j : Fin n) (member : j ∈ S) : weight point S j ≠ 0 := by
  intro vanishes
  have large : d + 1 ≤ S.card := le_of_eq full.symm
  have unit := weights_unit point inj S ⟨j, member⟩
  have unitSplit : weight point S j * (1 : F) + ∑ i ∈ S.erase j, weight point S i * (1 : F) =
      ∑ i ∈ S, weight point S i * (1 : F) :=
    Finset.add_sum_erase S (fun i => weight point S i * (1 : F)) member
  rw [vanishes, zero_mul, zero_add] at unitSplit
  have cancelRest : ∀ m : Fin d,
      ∑ i ∈ S.erase j, weight point S i * point i ^ (m.val + 1) = 0 := by
    intro m
    have cancelSplit : weight point S j * point j ^ (m.val + 1) +
        ∑ i ∈ S.erase j, weight point S i * point i ^ (m.val + 1) =
        ∑ i ∈ S, weight point S i * point i ^ (m.val + 1) :=
      Finset.add_sum_erase S (fun i => weight point S i * point i ^ (m.val + 1)) member
    rw [vanishes, zero_mul, zero_add] at cancelSplit
    exact cancelSplit.trans (weights_cancel d point inj S large m)
  have fewer : (S.erase j).card ≤ d := by
    have dropped := Finset.card_erase_of_mem member
    omega
  exact (shamir d point).not_qualified_and_blind (S.erase j)
    ⟨weight point S, unitSplit.trans unit, cancelRest⟩
    (shamir_blind d point inj nonzero (S.erase j) fewer)

/-- Changing one shareholder's value moves the result by that shareholder's
weight times the change. -/
theorem reconstruct_tampered (point : Fin n → F) (S : Finset (Fin n)) (y : Fin n → F)
    (j : Fin n) (member : j ∈ S) (δ : F) :
    reconstruct point S (Function.update y j (y j + δ)) =
      reconstruct point S y + weight point S j * δ := by
  have rest : ∑ i ∈ S.erase j, weight point S i * Function.update y j (y j + δ) i =
      ∑ i ∈ S.erase j, weight point S i * y i :=
    Finset.sum_congr rfl (fun i other => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase other)])
  have changed : weight point S j * Function.update y j (y j + δ) j +
      ∑ i ∈ S.erase j, weight point S i * Function.update y j (y j + δ) i =
      ∑ i ∈ S, weight point S i * Function.update y j (y j + δ) i :=
    Finset.add_sum_erase S (fun i => weight point S i * Function.update y j (y j + δ) i) member
  have original : weight point S j * y j + ∑ i ∈ S.erase j, weight point S i * y i =
      ∑ i ∈ S, weight point S i * y i :=
    Finset.add_sum_erase S (fun i => weight point S i * y i) member
  show ∑ i ∈ S, weight point S i * Function.update y j (y j + δ) i =
    ∑ i ∈ S, weight point S i * y i + weight point S j * δ
  rw [← changed, ← original, rest, Function.update_self]
  ring

/-- Reconstruction does not authenticate. With exactly `d + 1` shareholders, a
non-zero change to one value changes the result. -/
theorem tampering_changes_result (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (S : Finset (Fin n)) (full : S.card = d + 1)
    (y : Fin n → F) (j : Fin n) (member : j ∈ S) (δ : F) (changed : δ ≠ 0) :
    reconstruct point S (Function.update y j (y j + δ)) ≠ reconstruct point S y := by
  rw [reconstruct_tampered point S y j member δ]
  intro same
  have noEffect : weight point S j * δ = 0 := by
    have moved : reconstruct point S y + weight point S j * δ = reconstruct point S y + 0 := by
      rw [add_zero]
      exact same
    exact add_left_cancel moved
  rcases mul_eq_zero.mp noEffect with noWeight | noChange
  · exact weight_ne_zero d point inj nonzero S full j member noWeight
  · exact changed noChange

section Law
variable [Fintype F] [DecidableEq F]

/-- Perfect privacy: the shares of any set of at most `d` shareholders have the
same law for every secret. -/
theorem shamir_private (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (S : Finset (Fin n)) (small : S.card ≤ d) (s s' : F) :
    (shamir d point).viewLaw S s = (shamir d point).viewLaw S s' :=
  (shamir d point).blind_private S (shamir_blind d point inj nonzero S small) s s'

/-- The threshold is sharp: the shares of any set of at least `d + 1`
shareholders have different laws for different secrets. -/
theorem shamir_reveals (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (S : Finset (Fin n)) (large : d + 1 ≤ S.card) (s s' : F) (differ : s ≠ s') :
    (shamir d point).viewLaw S s ≠ (shamir d point).viewLaw S s' :=
  (shamir d point).qualified_reveals S (shamir_qualified d point inj S large) s s' differ

end Law
end Dovetail.Privacy.SecretSharing
