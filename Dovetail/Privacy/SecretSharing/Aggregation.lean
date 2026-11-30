import Dovetail.Privacy.SecretSharing.Shamir

/-! Aggregation that survives dropouts.

Each client holds an update, an element of the field, and shares it among the
parties with random values of its own. Each party adds the shares it received.
The parties' totals are then a sharing of the sum of the updates, under the sum
of the clients' random values. This holds for every linear scheme.

For Shamir's scheme of degree `d` among `n` parties:

* The totals of any `d + 1` parties reconstruct the sum of the updates. So up
  to `n - d - 1` parties may be missing.
* Any `d` parties learn nothing beyond the sum. What they see is every share
  each of them received and, once the sum has been reconstructed, every
  party's total. The law of all this is the same for any two lists of updates
  with the same sum.
* Before any total is made public, what any `d` parties received has the same
  law for every list of updates, whatever the sums.

The dining cryptographers' aggregation needs every party's announcement. Here
any `d + 1` of the parties suffice, and the price is that `d + 1` parties who
pool their shares learn every update.

This is sharing and adding. It is not the protocol of Bonawitz and others,
which was not read. Clients are assumed to deliver a share to every party: a
client that drops out part of the way is not modelled. The link to the
existing result on a server's observation is not made. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators

namespace Scheme

section Algebra
variable {F ι κ C : Type} [CommRing F] [Fintype κ] [Fintype C] (L : Scheme F ι κ)

/-- What a party holds once it has added the shares it received, one from each client. -/
def held (u : C → F) (a : C → κ → F) (i : ι) : F := ∑ c, L.share (u c) (a c) i

/-- The parties' totals are a sharing of the sum of the updates, under the sum
of the clients' random values. -/
theorem held_share (u : C → F) (a : C → κ → F) (i : ι) :
    L.held u a i = L.share (∑ c, u c) (fun m => ∑ c, a c m) i := by
  have spread : ∀ m ∈ (Finset.univ : Finset κ),
      L.mix i m * ∑ c, a c m = ∑ c, L.mix i m * a c m :=
    fun m _ => Finset.mul_sum _ _ _
  have inner : ∑ m, L.mix i m * ∑ c, a c m = ∑ c, ∑ m, L.mix i m * a c m := by
    rw [Finset.sum_congr rfl spread]
    exact Finset.sum_comm
  have outer : ∑ c, L.scale i * u c = L.scale i * ∑ c, u c := (Finset.mul_sum _ _ _).symm
  show ∑ c, (L.scale i * u c + ∑ m, L.mix i m * a c m) =
    L.scale i * ∑ c, u c + ∑ m, L.mix i m * ∑ c, a c m
  rw [Finset.sum_add_distrib, outer, inner]

end Algebra

section Shift
variable {F ι κ : Type} [CommRing F] [DecidableEq ι] [Fintype κ] (L : Scheme F ι κ)

/-- Shifting the random values by a multiple of a blinding choice turns what the
set sees of one secret into what it sees of another. -/
theorem view_shift (S : Finset ι) (a₀ : κ → F)
    (fits : ∀ i ∈ S, ∑ m, L.mix i m * a₀ m = L.scale i) (s s' : F) (a : κ → F) :
    L.view S s' a = L.view S s (fun m => a m + (s' - s) * a₀ m) := by
  funext i
  show (if i ∈ S then L.share s' a i else 0) =
    (if i ∈ S then L.share s (fun m => a m + (s' - s) * a₀ m) i else 0)
  by_cases member : i ∈ S
  · have lhs : (if i ∈ S then L.share s' a i else 0) = L.share s' a i :=
      ite_eq_left member
    have rhs : (if i ∈ S then L.share s (fun m => a m + (s' - s) * a₀ m) i else 0) =
        L.share s (fun m => a m + (s' - s) * a₀ m) i := ite_eq_left member
    have shifted := L.share_shift i a₀ (fits i member) s (s' - s) a
    have target : s + (s' - s) = s' := by ring
    rw [lhs, rhs, shifted, target]
  · have lhs : (if i ∈ S then L.share s' a i else 0) = 0 := ite_eq_right member
    have rhs : (if i ∈ S then L.share s (fun m => a m + (s' - s) * a₀ m) i else 0) = 0 :=
      ite_eq_right member
    rw [lhs, rhs]

end Shift

section Law
variable {F ι κ C : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C] (L : Scheme F ι κ)

/-- What a set of parties received: the share each of them was sent by each client. -/
def receivedView (S : Finset ι) (u : C → F) (a : C → κ → F) : C → ι → F :=
  fun c => L.view S (u c) (a c)

/-- The law of what a set of parties received, the clients' random values being
uniform and independent. -/
def receivedLaw (S : Finset ι) (u : C → F) : PMF (C → ι → F) :=
  Sampling.law (L.receivedView S u)

/-- What a set of parties sees once the sum is reconstructed: what it received,
and every party's total. -/
def aggregateView (S : Finset ι) (u : C → F) (a : C → κ → F) : (C → ι → F) × (ι → F) :=
  (fun c => L.view S (u c) (a c), fun i => L.held u a i)

/-- The law of what a set of parties sees once the sum is reconstructed. -/
def aggregateLaw (S : Finset ι) (u : C → F) : PMF ((C → ι → F) × (ι → F)) :=
  Sampling.law (L.aggregateView S u)

/-- Before any total is public, what a blind set received has the same law for
every list of updates. -/
theorem received_private (S : Finset ι) (blind : L.Blind S) (u u' : C → F) :
    L.receivedLaw S u = L.receivedLaw S u' := by
  obtain ⟨a₀, fits⟩ := blind
  have moved : L.receivedView S u' = fun a => L.receivedView S u
      ((Equiv.addRight (fun (c : C) (m : κ) => (u' c - u c) * a₀ m)) a) := by
    funext a
    show (fun c => L.view S (u' c) (a c)) =
      (fun c => L.view S (u c) (fun m => a c m + (u' c - u c) * a₀ m))
    exact funext (fun c => L.view_shift S a₀ fits (u c) (u' c) (a c))
  show Sampling.law (L.receivedView S u) = Sampling.law (L.receivedView S u')
  rw [moved]
  exact (Sampling.law_comp_equiv
    (Equiv.addRight (fun (c : C) (m : κ) => (u' c - u c) * a₀ m)) (L.receivedView S u)).symm

/-- A blind set learns nothing beyond the sum. What it received together with
every party's total has the same law for any two lists of updates with the same
sum. -/
theorem aggregate_private (S : Finset ι) (blind : L.Blind S) (u u' : C → F)
    (sameSum : ∑ c, u c = ∑ c, u' c) : L.aggregateLaw S u = L.aggregateLaw S u' := by
  obtain ⟨a₀, fits⟩ := blind
  have nothing : ∑ c, (u' c - u c) = 0 := by
    rw [Finset.sum_sub_distrib, sameSum, sub_self]
  have moved : L.aggregateView S u' = fun a => L.aggregateView S u
      ((Equiv.addRight (fun (c : C) (m : κ) => (u' c - u c) * a₀ m)) a) := by
    funext a
    have coeffs : ∀ m, ∑ c, (a c m + (u' c - u c) * a₀ m) = ∑ c, a c m := by
      intro m
      have scaled : ∑ c, (u' c - u c) * a₀ m = (∑ c, (u' c - u c)) * a₀ m :=
        (Finset.sum_mul _ _ _).symm
      rw [Finset.sum_add_distrib, scaled, nothing, zero_mul, add_zero]
    have totals : ∀ i, L.held u' a i =
        L.held u (fun c m => a c m + (u' c - u c) * a₀ m) i := by
      intro i
      have lhs := L.held_share u' a i
      have rhs := L.held_share u (fun c m => a c m + (u' c - u c) * a₀ m) i
      have bridge : L.share (∑ c, u' c) (fun m => ∑ c, a c m) i =
          L.share (∑ c, u c) (fun m => ∑ c, (a c m + (u' c - u c) * a₀ m)) i := by
        rw [← sameSum]
        exact congrArg (fun r => L.share (∑ c, u c) r i)
          (funext (fun m => (coeffs m).symm))
      exact lhs.trans (bridge.trans rhs.symm)
    have firsts : (fun c => L.view S (u' c) (a c)) =
        (fun c => L.view S (u c) (fun m => a c m + (u' c - u c) * a₀ m)) :=
      funext (fun c => L.view_shift S a₀ fits (u c) (u' c) (a c))
    have seconds : (fun i => L.held u' a i) =
        (fun i => L.held u (fun c m => a c m + (u' c - u c) * a₀ m) i) := funext totals
    show ((fun c => L.view S (u' c) (a c)), (fun i => L.held u' a i)) =
      ((fun c => L.view S (u c) (fun m => a c m + (u' c - u c) * a₀ m)),
        (fun i => L.held u (fun c m => a c m + (u' c - u c) * a₀ m) i))
    exact congrArg₂ Prod.mk firsts seconds
  show Sampling.law (L.aggregateView S u) = Sampling.law (L.aggregateView S u')
  rw [moved]
  exact (Sampling.law_comp_equiv
    (Equiv.addRight (fun (c : C) (m : κ) => (u' c - u c) * a₀ m)) (L.aggregateView S u)).symm

end Law
end Scheme

variable {F : Type} [Field F] {n : ℕ}

/-- Aggregation survives dropouts: the totals of any `d + 1` parties reconstruct
the sum of the updates, whatever the others do with theirs. -/
theorem aggregate_reconstruct {C : Type} [Fintype C] (d : ℕ) (point : Fin n → F)
    (inj : Function.Injective point) (S : Finset (Fin n)) (large : d + 1 ≤ S.card)
    (u : C → F) (a : C → Fin d → F) :
    reconstruct point S ((shamir d point).held u a) = ∑ c, u c := by
  have same : (shamir d point).held u a =
      (shamir d point).share (∑ c, u c) (fun m => ∑ c, a c m) :=
    funext (fun i => (shamir d point).held_share u a i)
  rw [same]
  exact reconstruct_shares d point inj S large (∑ c, u c) (fun m => ∑ c, a c m)

section Law
variable [Fintype F] [DecidableEq F] {C : Type} [Fintype C] [DecidableEq C]

/-- Any `d` parties learn nothing beyond the sum. -/
theorem shamir_aggregate_private (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (S : Finset (Fin n)) (small : S.card ≤ d) (u u' : C → F)
    (sameSum : ∑ c, u c = ∑ c, u' c) :
    (shamir d point).aggregateLaw S u = (shamir d point).aggregateLaw S u' :=
  (shamir d point).aggregate_private S (shamir_blind d point inj nonzero S small) u u' sameSum

/-- Before any total is public, what any `d` parties received has the same law
for every list of updates. -/
theorem shamir_received_private (d : ℕ) (point : Fin n → F) (inj : Function.Injective point)
    (nonzero : ∀ i, point i ≠ 0) (S : Finset (Fin n)) (small : S.card ≤ d) (u u' : C → F) :
    (shamir d point).receivedLaw S u = (shamir d point).receivedLaw S u' :=
  (shamir d point).received_private S (shamir_blind d point inj nonzero S small) u u'

end Law
end Dovetail.Privacy.SecretSharing
