import Dovetail.Privacy.SecretSharing.Shamir

/-! Shareholders that announce false values.

With exactly `d + 1` announcements nothing can be checked: any values are the
honest shares of some secret. With more announcements than that, false ones
show. Two sharings that agree on `d + 1` shareholders have the same secret, and
everything here follows from that.

* Detection. Among `d + 1 + e` announcements of which at most `e` are false, if
  the announcements are the shares of some sharing then that sharing has the
  true secret, and reconstruction from all of them gives it. So either the
  announcements fit no polynomial, which shows, or the result is right.
* This is sharp. Any sharing agrees on any `d` shareholders with a sharing of
  any other secret. So among `d + e` announcements, `e` false ones can make
  everything fit a wrong secret.
* Correction. Among `d + 1 + 2e` announcements, two sharings that each differ
  from the announcements in at most `e` places have the same secret. So the
  secret is determined.
* This is sharp too. For any `d` shareholders and any further set, there are
  announcements that differ from a sharing of one secret only on that set and
  from a sharing of another only outside both. With `d + 2e` announcements
  both secrets fit with `e` false values each.

That the secret is determined does not say how to find it. No decoding
procedure is given. The second bound is the one for Reed–Solomon codes, which
was taken from secondary notes; the statements here are proved directly. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators

/-- A set covered by three others is no larger than the three together. -/
theorem card_le_three {α : Type} [DecidableEq α] (S G W W' : Finset α)
    (cover : S ⊆ (G ∪ W) ∪ W') : S.card ≤ G.card + W.card + W'.card :=
  (Finset.card_le_card cover).trans
    ((Finset.card_union_le (G ∪ W) W').trans
      (Nat.add_le_add_right (Finset.card_union_le G W) W'.card))

variable {F : Type} [Field F] {n : ℕ}

/-- The announcements in the set that are not the shares of the given sharing. -/
def wrong [DecidableEq F] (d : ℕ) (point : Fin n → F) (S : Finset (Fin n)) (y : Fin n → F) (s : F)
    (a : Fin d → F) : Finset (Fin n) :=
  S.filter (fun i => y i ≠ (shamir d point).share s a i)

/-- Correction: among `d + 1 + e + e'` announcements, a sharing that differs
from them in at most `e` places and one that differs in at most `e'` places
have the same secret. -/
theorem close_sharings_agree [DecidableEq F] (d e e' : ℕ) (point : Fin n → F)
    (inj : Function.Injective point) (S : Finset (Fin n))
    (enough : d + 1 + e + e' ≤ S.card) (y : Fin n → F) (s s' : F) (a a' : Fin d → F)
    (few : (wrong d point S y s a).card ≤ e) (few' : (wrong d point S y s' a').card ≤ e') :
    s = s' := by
  have cover : S ⊆ (S.filter (fun i => (shamir d point).share s a i =
      (shamir d point).share s' a' i) ∪ wrong d point S y s a) ∪ wrong d point S y s' a' := by
    intro i member
    by_cases fitsOne : y i = (shamir d point).share s a i
    · by_cases fitsOther : y i = (shamir d point).share s' a' i
      · have agreed : i ∈ S.filter (fun i => (shamir d point).share s a i =
            (shamir d point).share s' a' i) :=
          Finset.mem_filter.mpr ⟨member, fitsOne.symm.trans fitsOther⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ agreed)
      · have off : i ∈ S.filter (fun i => y i ≠ (shamir d point).share s' a' i) :=
          Finset.mem_filter.mpr ⟨member, fitsOther⟩
        exact Finset.mem_union_right _ off
    · have off : i ∈ S.filter (fun i => y i ≠ (shamir d point).share s a i) :=
        Finset.mem_filter.mpr ⟨member, fitsOne⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ off)
  have counted := card_le_three S _ _ _ cover
  have large : d + 1 ≤ (S.filter (fun i => (shamir d point).share s a i =
      (shamir d point).share s' a' i)).card := by omega
  exact (shamir d point).qualified_determines _ (shamir_qualified d point inj _ large)
    s s' a a' (fun i member => (Finset.mem_filter.mp member).2)

/-- Correction with the usual count: among `d + 1 + 2e` announcements of which
at most `e` are false, the secret is determined. -/
theorem secret_determined [DecidableEq F] (d e : ℕ) (point : Fin n → F)
    (inj : Function.Injective point)
    (S : Finset (Fin n)) (enough : d + 1 + 2 * e ≤ S.card) (y : Fin n → F) (s s' : F)
    (a a' : Fin d → F) (few : (wrong d point S y s a).card ≤ e)
    (few' : (wrong d point S y s' a').card ≤ e) : s = s' :=
  close_sharings_agree d e e point inj S (by omega) y s s' a a' few few'

/-- Detection: among `d + 1 + e` announcements of which at most `e` are false,
announcements that are the shares of some sharing are shares of the true secret. -/
theorem fitting_is_right [DecidableEq F] (d e : ℕ) (point : Fin n → F)
    (inj : Function.Injective point)
    (S : Finset (Fin n)) (enough : d + 1 + e ≤ S.card) (y : Fin n → F) (s : F)
    (a : Fin d → F) (few : (wrong d point S y s a).card ≤ e) (s' : F) (a' : Fin d → F)
    (fits : ∀ i ∈ S, (shamir d point).share s' a' i = y i) : s' = s := by
  have cover : S ⊆ S.filter (fun i => (shamir d point).share s' a' i =
      (shamir d point).share s a i) ∪ wrong d point S y s a := by
    intro i member
    by_cases fitsOne : y i = (shamir d point).share s a i
    · have agreed : i ∈ S.filter (fun i => (shamir d point).share s' a' i =
          (shamir d point).share s a i) :=
        Finset.mem_filter.mpr ⟨member, (fits i member).trans fitsOne⟩
      exact Finset.mem_union_left _ agreed
    · have off : i ∈ S.filter (fun i => y i ≠ (shamir d point).share s a i) :=
        Finset.mem_filter.mpr ⟨member, fitsOne⟩
      exact Finset.mem_union_right _ off
  have counted := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have large : d + 1 ≤ (S.filter (fun i => (shamir d point).share s' a' i =
      (shamir d point).share s a i)).card := by omega
  exact (shamir d point).qualified_determines _ (shamir_qualified d point inj _ large)
    s' s a' a (fun i member => (Finset.mem_filter.mp member).2)

/-- Detection, as a statement about the result: among `d + 1 + e` announcements
of which at most `e` are false, if they fit one polynomial then reconstruction
from all of them gives the secret. -/
theorem fitting_reconstructs [DecidableEq F] (d e : ℕ) (point : Fin n → F)
    (inj : Function.Injective point)
    (S : Finset (Fin n)) (enough : d + 1 + e ≤ S.card) (y : Fin n → F) (s : F)
    (a : Fin d → F) (few : (wrong d point S y s a).card ≤ e) (s' : F) (a' : Fin d → F)
    (fits : ∀ i ∈ S, (shamir d point).share s' a' i = y i) : reconstruct point S y = s := by
  have correct := fitting_is_right d e point inj S enough y s a few s' a' fits
  have large : d + 1 ≤ S.card := by omega
  have same : reconstruct point S y = reconstruct point S ((shamir d point).share s' a') :=
    Finset.sum_congr rfl
      (fun i member => congrArg (fun z => weight point S i * z) (fits i member).symm)
  exact same.trans ((reconstruct_shares d point inj S large s' a').trans correct)

/-- Any sharing agrees on any `d` shareholders with a sharing of any other
secret. So `d` honest announcements and any number of false ones can fit a
wrong secret with nothing to show it. -/
theorem matching_sharing (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (T : Finset (Fin n)) (small : T.card ≤ d) (s : F)
    (a : Fin d → F) (δ : F) :
    ∃ a' : Fin d → F,
      ∀ i ∈ T, (shamir d point).share (s + δ) a' i = (shamir d point).share s a i := by
  obtain ⟨a₀, fits⟩ := shamir_blind d point inj nonzero T small
  refine ⟨fun m => a m - δ * a₀ m, fun i member => ?_⟩
  have shifted := (shamir d point).share_shift i a₀ (fits i member) s δ
    (fun m => a m - δ * a₀ m)
  have back : (fun m => a m - δ * a₀ m + δ * a₀ m) = a := funext (fun m => by ring)
  exact shifted.symm.trans (congrArg (fun r => (shamir d point).share s r i) back)

/-- Correction is sharp. For any `d` shareholders `T` and any set `E`, there
are announcements that differ from a sharing of one secret only on `E`, and
from a sharing of any other secret only outside `T` and `E`. -/
theorem two_secrets_fit (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (T E : Finset (Fin n)) (small : T.card ≤ d) (s : F)
    (a : Fin d → F) (δ : F) :
    ∃ (a' : Fin d → F) (y : Fin n → F),
      (∀ i, i ∉ E → y i = (shamir d point).share s a i) ∧
        (∀ i, i ∈ T ∪ E → y i = (shamir d point).share (s + δ) a' i) := by
  obtain ⟨a', matched⟩ := matching_sharing d point inj nonzero T small s a δ
  refine ⟨a', fun i => if i ∈ E then (shamir d point).share (s + δ) a' i
    else (shamir d point).share s a i, fun i outside => ?_, fun i inside => ?_⟩
  · exact ite_eq_right outside
  · by_cases forged : i ∈ E
    · exact ite_eq_left forged
    · have kept : (if i ∈ E then (shamir d point).share (s + δ) a' i
          else (shamir d point).share s a i) = (shamir d point).share s a i :=
        ite_eq_right forged
      have inT : i ∈ T := (Finset.mem_union.mp inside).resolve_right forged
      exact kept.trans (matched i inT).symm

end Dovetail.Privacy.SecretSharing
