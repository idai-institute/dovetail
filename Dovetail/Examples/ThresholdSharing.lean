import Dovetail.Privacy.SecretSharing.Arena
import Dovetail.Privacy.SecretSharing.Additive
import Dovetail.Protocol.Verification
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Certificate for threshold secret sharing.

The certified model is Shamir's scheme over the field with seven elements:
five shareholders at the points one to five, a polynomial of degree two, so
that any three shareholders reconstruct and any two learn nothing. The
requirements quantify over every field, every number of shareholders, every
set of distinct non-zero points and every degree.

Reconstruction from the honest shares of any `d + 1` shareholders gives the
secret, and in the arena it does so whatever the remaining shareholders
announce. The shares of any `d` shareholders have the same law for every
secret, and the shares of `d + 1` do not: the threshold is sharp. Shares add,
so summed shares reconstruct the sum of the secrets.

The scheme is one of a family. For any linear scheme a qualified set
reconstructs, a blind set sees the same law for every secret, and no set is
both. Additive sharing is the member of the family in which every shareholder
is needed.

Boundaries: reconstruction does not authenticate. Any values on at most
`d + 1` shareholders are the honest shares of some secret, and with exactly
`d + 1` shareholders one false announcement gives a wrong secret with nothing
to show it.

The dealer is honest, each share reaches only its holder, and the coefficients
are uniform. Shareholders have no utilities here, so nothing is claimed about
shareholders who act in their own interest. -/
noncomputable section
namespace Dovetail.Examples.ThresholdSharing
open Privacy.SecretSharing
open scoped BigOperators
set_option maxRecDepth 16384

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The certified points: shareholder `i` has the point `i + 1`. -/
def typicalPoint (i : Fin 5) : ZMod 7 := ((i.val + 1 : ℕ) : ZMod 7)

theorem typical_distinct : ∀ i j : Fin 5, typicalPoint i = typicalPoint j → i = j := by
  decide +kernel

theorem typical_injective : Function.Injective typicalPoint :=
  fun i j same => typical_distinct i j same

theorem typical_nonzero : ∀ i : Fin 5, typicalPoint i ≠ 0 := by
  decide +kernel

/-- The certified dealing: degree two, the points one to five, and the secret three. -/
def typical : Deal (ZMod 7) 5 := ⟨2, typicalPoint, 3⟩

abbrev model : Verification.Model 5 := ⟨arena typical, context typical, honest typical,
  "Shamir's threshold scheme with a trusted dealer. The dealer holds a secret in the field with seven elements, draws two coefficients uniformly, and gives each of five shareholders the value at its point of the polynomial of degree two whose constant term is the secret; the points are one to five. Each share reaches its holder and nobody else. In one round every shareholder announces a field element or nothing, on a channel all can read; the honest shareholder announces its share. Reconstruction interpolates the announced values of a chosen set of shareholders at zero. Any three shareholders reconstruct and any two learn nothing. Shareholders have no utilities in this model. Requirements that quantify over fields, numbers of shareholders, points and degrees hold for all of them."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/what-a-coalition-sees-after-dealing-has-the-law-of-the-scheme",
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (D : Deal F n)
      (C : Finset (Fin n)) (θ : (arena D).Types) (σ : (arena D).Profile),
      ((arena D).run θ σ (environment D) 0).map (seen D C) =
        (shamir D.degree D.point).viewLaw C D.secret⟩,
  ⟨"correctness/any-d-plus-one-shares-reconstruct-the-secret",
    ∀ (F : Type) [Field F] (n d : ℕ) (point : Fin n → F), Function.Injective point →
      ∀ S : Finset (Fin n), d + 1 ≤ S.card → ∀ (s : F) (a : Fin d → F),
        reconstruct point S ((shamir d point).share s a) = s⟩,
  ⟨"correctness/honest-announcements-reconstruct-whatever-the-others-do",
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (D : Deal F n),
      Function.Injective D.point → ∀ S : Finset (Fin n), D.degree + 1 ≤ S.card →
      ∀ (θ : (arena D).Types) (σ : (arena D).Profile), (∀ j ∈ S, σ j = honest D j) →
      ∀ h : (arena D).Hist, h ∈ ((arena D).run θ σ (environment D) 1).support →
        ∃ said : Fin n → Option F,
          (History.current h).2 = some said ∧ recover D S said = D.secret⟩,
  ⟨"privacy/any-d-shareholders-see-the-same-law-for-every-secret",
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (point : Fin n → F),
      Function.Injective point → (∀ i, point i ≠ 0) → ∀ S : Finset (Fin n), S.card ≤ d →
      ∀ s s' : F, (shamir d point).viewLaw S s = (shamir d point).viewLaw S s'⟩,
  ⟨"privacy/threshold-is-sharp",
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (point : Fin n → F),
      Function.Injective point → ∀ S : Finset (Fin n), d + 1 ≤ S.card →
      ∀ s s' : F, s ≠ s' → (shamir d point).viewLaw S s ≠ (shamir d point).viewLaw S s'⟩,
  ⟨"structure/no-set-is-both-qualified-and-blind",
    ∀ (F ι κ : Type) [CommRing F] [Nontrivial F] [Fintype κ] (L : Scheme F ι κ)
      (S : Finset ι), ¬ (L.Qualified S ∧ L.Blind S)⟩,
  ⟨"structure/blind-set-of-any-linear-scheme-sees-the-same-law-for-every-secret",
    ∀ (F ι κ : Type) [CommRing F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
      [Fintype κ] [DecidableEq κ] (L : Scheme F ι κ) (S : Finset ι), L.Blind S →
      ∀ s s' : F, L.viewLaw S s = L.viewLaw S s'⟩,
  ⟨"structure/additive-sharing-needs-every-shareholder",
    ∀ (F κ : Type) [CommRing F] [Fintype κ] [DecidableEq κ],
      (additive F κ).Qualified Finset.univ ∧
        ∀ (S : Finset (Option κ)) (out : Option κ), out ∉ S → (additive F κ).Blind S⟩,
  ⟨"aggregation/summed-shares-reconstruct-the-sum-of-the-secrets",
    ∀ (F : Type) [Field F] (n d : ℕ) (point : Fin n → F), Function.Injective point →
      ∀ S : Finset (Fin n), d + 1 ≤ S.card → ∀ (s s' : F) (a a' : Fin d → F),
        reconstruct point S
          (fun i => (shamir d point).share s a i + (shamir d point).share s' a' i) =
            s + s'⟩,
  ⟨"boundary/any-values-on-d-plus-one-shareholders-are-honest-shares",
    ∀ (F : Type) [Field F] (n d : ℕ) (point : Fin n → F), Function.Injective point →
      ∀ S : Finset (Fin n), S.card ≤ d + 1 → ∀ y : Fin n → F,
        ∃ (s : F) (a : Fin d → F), ∀ i ∈ S, (shamir d point).share s a i = y i⟩,
  ⟨"boundary/one-changed-value-among-d-plus-one-changes-the-result",
    ∀ (F : Type) [Field F] (n d : ℕ) (point : Fin n → F), Function.Injective point →
      (∀ i, point i ≠ 0) → ∀ S : Finset (Fin n), S.card = d + 1 →
      ∀ (y : Fin n → F) (j : Fin n), j ∈ S → ∀ δ : F, δ ≠ 0 →
        reconstruct point S (Function.update y j (y j + δ)) ≠ reconstruct point S y⟩,
  ⟨"boundary/one-false-announcement-gives-a-wrong-secret",
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (D : Deal F n),
      Function.Injective D.point → (∀ i, D.point i ≠ 0) →
      ∀ S : Finset (Fin n), S.card = D.degree + 1 → ∀ j : Fin n, j ∈ S →
      ∀ δ : F, δ ≠ 0 → ∀ (θ : (arena D).Types) (σ : (arena D).Profile),
      σ j = liar D j δ → (∀ i ∈ S, i ≠ j → σ i = honest D i) →
      ∀ h : (arena D).Hist, h ∈ ((arena D).run θ σ (environment D) 1).support →
        ∃ said : Fin n → Option F,
          (History.current h).2 = some said ∧ recover D S said ≠ D.secret⟩,
  ⟨"instance/certified-scheme-two-shareholders-learn-nothing",
    ∀ C : Finset (Fin 5), C.card ≤ 2 → ∀ s s' : ZMod 7,
      (shamir 2 typicalPoint).viewLaw C s = (shamir 2 typicalPoint).viewLaw C s'⟩,
  ⟨"instance/certified-scheme-three-honest-announcements-reconstruct",
    ∀ S : Finset (Fin 5), 3 ≤ S.card →
      ∀ (θ : (arena typical).Types) (σ : (arena typical).Profile),
      (∀ j ∈ S, σ j = honest typical j) →
      ∀ h : (arena typical).Hist,
        h ∈ ((arena typical).run θ σ (environment typical) 1).support →
        ∃ said : Fin 5 → Option (ZMod 7),
          (History.current h).2 = some said ∧ recover typical S said = 3⟩]

abbrev bundle : Verification.Bundle 5 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact fun _ _ _ _ _ D C θ σ => dealt_law D C θ σ
  · exact fun _ _ _ d point inj S large s a => reconstruct_shares d point inj S large s a
  · exact fun _ _ _ _ _ D inj S large θ σ follow h reached =>
      honest_reconstructs D inj S large θ σ follow h reached
  · exact fun _ _ _ _ _ d point inj nonzero S small s s' =>
      shamir_private d point inj nonzero S small s s'
  · exact fun _ _ _ _ _ d point inj S large s s' differ =>
      shamir_reveals d point inj S large s s' differ
  · exact fun _ _ _ _ _ _ L S both => L.not_qualified_and_blind S both.1 both.2
  · exact fun _ _ _ _ _ _ _ _ _ _ L S blind s s' => L.blind_private S blind s s'
  · exact fun F κ _ _ _ => ⟨additive_all_qualified F κ,
      fun S out missing => additive_proper_blind S out missing⟩
  · exact fun _ _ _ d point inj S large s s' a a' =>
      reconstruct_summed d point inj S large s s' a a'
  · exact fun _ _ _ d point inj S bound y => any_values_are_shares d point inj S bound y
  · exact fun _ _ _ d point inj nonzero S full y j member δ changed =>
      tampering_changes_result d point inj nonzero S full y j member δ changed
  · exact fun _ _ _ _ _ D inj nonzero S full j member δ changed θ σ lies follow h reached =>
      false_announcement D inj nonzero S full j member δ changed θ σ lies follow h reached
  · exact fun C small s s' =>
      shamir_private 2 typicalPoint typical_injective typical_nonzero C small s s'
  · exact fun S large θ σ follow h reached =>
      honest_reconstructs typical typical_injective S large θ σ follow h reached

end Dovetail.Examples.ThresholdSharing
