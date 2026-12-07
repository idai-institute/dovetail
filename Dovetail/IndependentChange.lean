import Dovetail.IndependentLaws
import Dovetail.TapeExpectation
import Mathlib.Data.Fintype.Pi

/-! Changing one player's distribution in an independent draw.

Players draw their actions independently. If one player's distribution is
replaced by another, the joint law is what one gets by drawing everyone from
the old distributions, drawing that player's action afresh from the new one,
and overwriting. So the others' actions have the same law as before, and they
are independent of the new action.

Two consequences for expected values over finitely many actions:

* the expected value under the changed draw is a mixture, over the changed
  player's action, of expected values under the old draw with that action
  written in;
* if one action of a player is at least as good as any other whatever the
  others do, then putting all of that player's weight on it is at least as
  good as any distribution for that player, whatever distributions the others
  have. -/
noncomputable section
namespace Dovetail
open scoped BigOperators

/-- Changing player `j`'s distribution to `q`: draw `j`'s action from `q`, draw
everyone from the old distributions, and overwrite `j`'s action. -/
theorem independent_update {n : ℕ} {A : Fin n → Type} (p : (i : Fin n) → PMF (A i))
    (j : Fin n) (q : PMF (A j)) :
    independent (Function.update p j q) =
      q.bind fun x => (independent p).map (fun a : (i : Fin n) → A i => Function.update a j x) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    revert q
    refine Fin.cases ?_ (fun k => ?_) j
    · intro q
      have head : Function.update p 0 q 0 = q := Function.update_self 0 q p
      have tail : (fun i : Fin n => Function.update p 0 q i.succ) = fun i : Fin n => p i.succ :=
        funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) q p
      have inner : ∀ (x a : A 0),
          ((independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) a)).map
              (fun b : (i : Fin (n + 1)) → A i => Function.update b 0 x) =
            (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) x) := by
        intro x a
        rw [PMF.map_comp]
        exact congrArg (fun g => PMF.map g (independent (fun i : Fin n => p i.succ)))
          (funext fun r => Fin.update_cons_zero a r x)
      have right : ∀ x : A 0,
          (independent p).map (fun b : (i : Fin (n + 1)) → A i => Function.update b 0 x) =
            (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) x) := by
        intro x
        calc (independent p).map (fun b : (i : Fin (n + 1)) → A i => Function.update b 0 x)
            = ((p 0).bind fun a =>
                (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) a)).map
                  (fun b : (i : Fin (n + 1)) → A i => Function.update b 0 x) := rfl
          _ = (p 0).bind fun a =>
                ((independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) a)).map
                  (fun b : (i : Fin (n + 1)) → A i => Function.update b 0 x) :=
              PMF.map_bind _ _ _
          _ = (p 0).bind fun _ =>
                (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) x) :=
              congrArg (PMF.bind (p 0)) (funext (inner x))
          _ = (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) x) :=
              PMF.bind_const _ _
      calc independent (Function.update p 0 q)
          = (Function.update p 0 q 0).bind fun a =>
              (independent (fun i : Fin n => Function.update p 0 q i.succ)).map
                (Fin.cons (α := A) a) := rfl
        _ = q.bind fun a =>
              (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) a) := by
            rw [head, tail]
        _ = q.bind fun x =>
              (independent p).map
                (fun b : (i : Fin (n + 1)) → A i => Function.update b 0 x) :=
            congrArg (PMF.bind q) (funext fun x => (right x).symm)
    · intro q
      have head : Function.update p k.succ q 0 = p 0 :=
        Function.update_of_ne (Fin.succ_ne_zero k).symm q p
      have tail : (fun i : Fin n => Function.update p k.succ q i.succ) =
          Function.update (fun i : Fin n => p i.succ) k q := by
        funext i
        by_cases same : i = k
        · rw [same]
          exact (Function.update_self k.succ q p).trans
            (Function.update_self k q (fun i : Fin n => p i.succ)).symm
        · have apart : i.succ ≠ k.succ := fun h => same (Fin.succ_inj.mp h)
          exact (Function.update_of_ne apart q p).trans
            (Function.update_of_ne same q (fun i : Fin n => p i.succ)).symm
      have step1 : ∀ a : A 0,
          (q.bind fun x => (independent (fun i : Fin n => p i.succ)).map
              (fun r : (i : Fin n) → A i.succ => Function.update r k x)).map
                (Fin.cons (α := A) a) =
            q.bind fun x => (independent (fun i : Fin n => p i.succ)).map
              (fun r : (i : Fin n) → A i.succ =>
                Fin.cons (α := A) a (Function.update r k x)) := by
        intro a
        rw [PMF.map_bind]
        refine congrArg (PMF.bind q) (funext fun x => ?_)
        exact PMF.map_comp _ _ _
      have step2 : ∀ x : A k.succ,
          (independent p).map
              (fun b : (i : Fin (n + 1)) → A i => Function.update b k.succ x) =
            (p 0).bind fun a => (independent (fun i : Fin n => p i.succ)).map
              (fun r : (i : Fin n) → A i.succ =>
                Fin.cons (α := A) a (Function.update r k x)) := by
        intro x
        calc (independent p).map
                (fun b : (i : Fin (n + 1)) → A i => Function.update b k.succ x)
            = ((p 0).bind fun a =>
                (independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) a)).map
                  (fun b : (i : Fin (n + 1)) → A i => Function.update b k.succ x) := rfl
          _ = (p 0).bind fun a =>
                ((independent (fun i : Fin n => p i.succ)).map (Fin.cons (α := A) a)).map
                  (fun b : (i : Fin (n + 1)) → A i => Function.update b k.succ x) :=
              PMF.map_bind _ _ _
          _ = (p 0).bind fun a => (independent (fun i : Fin n => p i.succ)).map
                (fun r : (i : Fin n) → A i.succ =>
                  Fin.cons (α := A) a (Function.update r k x)) :=
              congrArg (PMF.bind (p 0)) (funext fun a =>
                (PMF.map_comp _ _ _).trans
                  (congrArg (fun g => PMF.map g (independent (fun i : Fin n => p i.succ)))
                    (funext fun r => (Fin.cons_update a r k x).symm)))
      calc independent (Function.update p k.succ q)
          = (Function.update p k.succ q 0).bind fun a =>
              (independent (fun i : Fin n => Function.update p k.succ q i.succ)).map
                (Fin.cons (α := A) a) := rfl
        _ = (p 0).bind fun a =>
              (independent (Function.update (fun i : Fin n => p i.succ) k q)).map
                (Fin.cons (α := A) a) := by
            rw [head, tail]
        _ = (p 0).bind fun a =>
              (q.bind fun x => (independent (fun i : Fin n => p i.succ)).map
                (fun r : (i : Fin n) → A i.succ => Function.update r k x)).map
                  (Fin.cons (α := A) a) := by
            rw [ih (fun i : Fin n => p i.succ) k q]
        _ = (p 0).bind fun a => q.bind fun x =>
              (independent (fun i : Fin n => p i.succ)).map
                (fun r : (i : Fin n) → A i.succ =>
                  Fin.cons (α := A) a (Function.update r k x)) :=
            congrArg (PMF.bind (p 0)) (funext step1)
        _ = q.bind fun x => (p 0).bind fun a =>
              (independent (fun i : Fin n => p i.succ)).map
                (fun r : (i : Fin n) → A i.succ =>
                  Fin.cons (α := A) a (Function.update r k x)) :=
            PMF.bind_comm _ _ _
        _ = q.bind fun x =>
              (independent p).map
                (fun b : (i : Fin (n + 1)) → A i => Function.update b k.succ x) :=
            congrArg (PMF.bind q) (funext fun x => (step2 x).symm)

/-- Fixing player `j`'s action at `x`: draw everyone from the old distributions
and overwrite `j`'s action with `x`. -/
theorem independent_update_pure {n : ℕ} {A : Fin n → Type} (p : (i : Fin n) → PMF (A i))
    (j : Fin n) (x : A j) :
    independent (Function.update p j (PMF.pure x)) =
      (independent p).map (fun a : (i : Fin n) → A i => Function.update a j x) :=
  (independent_update p j (PMF.pure x)).trans (PMF.pure_bind x _)

/-- The expected value under the changed draw is a mixture, over the changed
player's action, of expected values under the old draw with that action
written in. -/
theorem independent_update_sum {n : ℕ} {A : Fin n → Type} [∀ i, Fintype (A i)]
    (p : (i : Fin n) → PMF (A i)) (j : Fin n) (q : PMF (A j))
    (u : ((i : Fin n) → A i) → ℝ) :
    ∑ a : (i : Fin n) → A i, ((independent (Function.update p j q)) a).toReal * u a =
      ∑ x : A j, (q x).toReal *
        ∑ a : (i : Fin n) → A i, ((independent p) a).toReal * u (Function.update a j x) := by
  have mixed : HasSum
      (fun a : (i : Fin n) → A i => ((independent (Function.update p j q)) a).toReal * u a)
      (∑ x : A j, (q x).toReal *
        ∑ a : (i : Fin n) → A i, ((independent p) a).toReal * u (Function.update a j x)) := by
    rw [independent_update p j q]
    exact Probability.bind_fintype_hasSum q
      (fun x => (independent p).map (fun a : (i : Fin n) → A i => Function.update a j x)) u
      (fun x => ∑ a : (i : Fin n) → A i,
        ((independent p) a).toReal * u (Function.update a j x))
      (fun x => Probability.map_fintype_hasSum (independent p)
        (fun a : (i : Fin n) → A i => Function.update a j x) u)
  have total := mixed.tsum_eq
  rw [tsum_fintype] at total
  exact total

/-- The expected value when player `j`'s action is fixed at `x` is the expected
value under the old draw with `x` written in. -/
theorem independent_update_pure_sum {n : ℕ} {A : Fin n → Type} [∀ i, Fintype (A i)]
    (p : (i : Fin n) → PMF (A i)) (j : Fin n) (x : A j) (u : ((i : Fin n) → A i) → ℝ) :
    ∑ a : (i : Fin n) → A i,
        ((independent (Function.update p j (PMF.pure x))) a).toReal * u a =
      ∑ a : (i : Fin n) → A i, ((independent p) a).toReal * u (Function.update a j x) := by
  have pushed : HasSum
      (fun a : (i : Fin n) → A i =>
        ((independent (Function.update p j (PMF.pure x))) a).toReal * u a)
      (∑ a : (i : Fin n) → A i, ((independent p) a).toReal * u (Function.update a j x)) := by
    rw [independent_update_pure p j x]
    exact Probability.map_fintype_hasSum (independent p)
      (fun a : (i : Fin n) → A i => Function.update a j x) u
  have total := pushed.tsum_eq
  rw [tsum_fintype] at total
  exact total

/-- If one action of player `j` is at least as good as any other whatever the
others do, then putting all of `j`'s weight on it is at least as good as any
distribution for `j`, whatever distributions the others have. -/
theorem independent_best_action {n : ℕ} {A : Fin n → Type} [∀ i, Fintype (A i)]
    (p : (i : Fin n) → PMF (A i)) (j : Fin n) (q : PMF (A j)) (best : A j)
    (u : ((i : Fin n) → A i) → ℝ)
    (better : ∀ (a : (i : Fin n) → A i) (x : A j),
      u (Function.update a j x) ≤ u (Function.update a j best)) :
    ∑ a : (i : Fin n) → A i, ((independent (Function.update p j q)) a).toReal * u a ≤
      ∑ a : (i : Fin n) → A i,
        ((independent (Function.update p j (PMF.pure best))) a).toReal * u a := by
  have each : ∀ x : A j,
      ∑ a : (i : Fin n) → A i, ((independent p) a).toReal * u (Function.update a j x) ≤
        ∑ a : (i : Fin n) → A i,
          ((independent p) a).toReal * u (Function.update a j best) :=
    fun x => Finset.sum_le_sum (fun a _ =>
      mul_le_mul_of_nonneg_left (better a x) ENNReal.toReal_nonneg)
  have weights : ∑ x : A j, (q x).toReal = 1 := FiniteUtility.weights_sum q
  calc ∑ a : (i : Fin n) → A i, ((independent (Function.update p j q)) a).toReal * u a
      = ∑ x : A j, (q x).toReal *
          ∑ a : (i : Fin n) → A i,
            ((independent p) a).toReal * u (Function.update a j x) :=
        independent_update_sum p j q u
    _ ≤ ∑ x : A j, (q x).toReal *
          ∑ a : (i : Fin n) → A i,
            ((independent p) a).toReal * u (Function.update a j best) :=
        Finset.sum_le_sum (fun x _ =>
          mul_le_mul_of_nonneg_left (each x) ENNReal.toReal_nonneg)
    _ = (∑ x : A j, (q x).toReal) *
          ∑ a : (i : Fin n) → A i,
            ((independent p) a).toReal * u (Function.update a j best) := by
        rw [Finset.sum_mul]
    _ = ∑ a : (i : Fin n) → A i,
          ((independent p) a).toReal * u (Function.update a j best) := by
        rw [weights, one_mul]
    _ = ∑ a : (i : Fin n) → A i,
          ((independent (Function.update p j (PMF.pure best))) a).toReal * u a :=
        (independent_update_pure_sum p j best u).symm

end Dovetail
