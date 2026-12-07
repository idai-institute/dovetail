import Dovetail.Examples.ThresholdSharing
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of threshold secret sharing.

The certificate is about a model: the shareholders' points are distinct and
none is zero, the dealer gives every shareholder the scheme's share for
uniform coefficients, and each share reaches its holder and nobody else. Here
those are premises about a deployment, and each deployment-level conclusion
names the premises it uses.

A deployment is over the field with seven elements, with five shareholders and
degree two. It consists of the shareholders' points, the law of the dealer's
two coefficients, the share handed to each holder as a function of the secret
and the coefficients, and, for each set of shareholders, the set of
shareholders whose shares it gets to see.

* With distinct points and a dealer whose shares follow the scheme, any three
  or more shareholders reconstruct the secret, whatever the coefficients are.
  Nothing about the points being non-zero, the law of the coefficients or who
  sees which share is needed.
* With all five premises, what any two shareholders get to see has the same
  law for every secret.

Five deployments show that the premises are not redundant: two shareholders at
the same point hold the same share; a shareholder at the point zero holds the
secret; a dealer that adds one to a share makes the reconstruction wrong; a
dealer whose coefficients are zero gives every shareholder the secret; and
shareholders that see every share have different laws for different secrets.

The premises are obligations on a deployment. Nothing here shows that a dealer
or a channel meets them, and shares carry no proof of their own correctness. -/
namespace Dovetail.Examples.ThresholdSharing
open Verification
open Privacy.SecretSharing
open scoped BigOperators
set_option maxRecDepth 16384

/-- The certified points with the first shareholder moved to the point two,
which the second already has. -/
def clashPoint (i : Fin 5) : ZMod 7 := if i = 0 then 2 else typicalPoint i

/-- The certified points with the first shareholder moved to the point zero. -/
def zeroedPoint (i : Fin 5) : ZMod 7 := if i = 0 then 0 else typicalPoint i

/-- The first three shareholders. -/
def firstThree : Finset (Fin 5) := {0, 1, 2}

noncomputable section

section
variable {F : Type} [Field F] {n : ℕ}

/-- Two shareholders at the same point hold the same share. -/
theorem equal_points_equal_shares (d : ℕ) (point : Fin n → F) (i j : Fin n)
    (same : point i = point j) (s : F) (a : Fin d → F) :
    (shamir d point).share s a i = (shamir d point).share s a j := by
  rw [shamir_share, shamir_share, same]

/-- A shareholder whose point is zero holds the secret. -/
theorem zero_point_holds_secret (d : ℕ) (point : Fin n → F) (i : Fin n)
    (zero : point i = 0) (s : F) (a : Fin d → F) : (shamir d point).share s a i = s := by
  have vanish : ∑ m : Fin d, a m * point i ^ (m.val + 1) = 0 :=
    Finset.sum_eq_zero (fun m _ => by
      have power : (0 : F) ^ (m.val + 1) = 0 := zero_pow (Nat.succ_ne_zero m.val)
      rw [zero, power, mul_zero])
  rw [shamir_share, vanish, add_zero]

/-- With all coefficients zero every share is the secret. -/
theorem zero_coefficients_share (d : ℕ) (point : Fin n → F) (s : F) (i : Fin n) :
    (shamir d point).share s (fun _ => 0) i = s := by
  have vanish : ∑ m : Fin d, (0 : F) * point i ^ (m.val + 1) = 0 :=
    Finset.sum_eq_zero (fun m _ => zero_mul _)
  rw [shamir_share]
  show s + ∑ m : Fin d, (0 : F) * point i ^ (m.val + 1) = s
  rw [vanish, add_zero]

end

/-- A dealer that adds one to the first shareholder's share. -/
def tampered (s : ZMod 7) (a : Fin 2 → ZMod 7) : Fin 5 → ZMod 7 :=
  Function.update ((shamir 2 typicalPoint).share s a) 0
    ((shamir 2 typicalPoint).share s a 0 + 1)

/-- With the first shareholder moved to the point two, the first two shareholders have the same
point. -/
theorem clash_same : clashPoint 0 = clashPoint 1 := by
  decide +kernel

/-- With the first shareholder moved to the point zero, its point is the point of the secret. -/
theorem zeroed_zero : zeroedPoint 0 = 0 := by
  show (if (0 : Fin 5) = 0 then (0 : ZMod 7) else typicalPoint 0) = 0
  rw [if_pos rfl]

/-- With a share that has had one added to it, the first three shareholders
reconstruct something other than the secret. -/
theorem tampered_wrong (s : ZMod 7) (a : Fin 2 → ZMod 7) :
    reconstruct typicalPoint firstThree (tampered s a) ≠ s := by
  have large : 2 + 1 ≤ firstThree.card := by decide +kernel
  have full : firstThree.card = 2 + 1 := by decide +kernel
  have member : (0 : Fin 5) ∈ firstThree := by decide +kernel
  have changed : (1 : ZMod 7) ≠ 0 := by decide +kernel
  have sound := reconstruct_shares 2 typicalPoint typical_injective firstThree large s a
  have moved := tampering_changes_result 2 typicalPoint typical_injective typical_nonzero
    firstThree full ((shamir 2 typicalPoint).share s a) 0 member 1 changed
  rw [sound] at moved
  exact moved

/-- A deployment. -/
structure Platform where
  /-- The shareholders' points. -/
  point : Fin 5 → ZMod 7
  /-- The law of the dealer's two coefficients. -/
  coins : PMF (Fin 2 → ZMod 7)
  /-- The share handed to each holder, for a secret and coefficients. -/
  delivered : ZMod 7 → (Fin 2 → ZMod 7) → Fin 5 → ZMod 7
  /-- The shareholders whose shares a set of shareholders gets to see. -/
  exposed : Finset (Fin 5) → Finset (Fin 5)

namespace Platform

/-- The law of what a set of shareholders gets to see, for a secret. -/
def viewLaw (p : Platform) (C : Finset (Fin 5)) (s : ZMod 7) : PMF (Fin 5 → ZMod 7) :=
  p.coins.map (fun a i => if i ∈ p.exposed C then p.delivered s a i else 0)

/-- With a dealer whose shares follow the scheme and whose coefficients are
uniform, a set of shareholders has the scheme's view of the shares it gets to
see. -/
theorem viewLaw_exposed (p : Platform)
    (faithful : ∀ s a, p.delivered s a = (shamir 2 p.point).share s a)
    (uniform : p.coins = PMF.uniformOfFintype (Fin 2 → ZMod 7))
    (C : Finset (Fin 5)) (s : ZMod 7) :
    p.viewLaw C s = (shamir 2 p.point).viewLaw (p.exposed C) s := by
  have same : (fun (a : Fin 2 → ZMod 7) (i : Fin 5) =>
      if i ∈ p.exposed C then p.delivered s a i else 0) =
      (shamir 2 p.point).view (p.exposed C) s :=
    funext (fun a => funext (fun i => by
      show (if i ∈ p.exposed C then p.delivered s a i else 0) =
        (if i ∈ p.exposed C then (shamir 2 p.point).share s a i else 0)
      rw [faithful s a]))
  show p.coins.map (fun a i => if i ∈ p.exposed C then p.delivered s a i else 0) =
    (PMF.uniformOfFintype (Fin 2 → ZMod 7)).map ((shamir 2 p.point).view (p.exposed C) s)
  rw [uniform, same]

/-- With distinct points and a dealer whose shares follow the scheme, any three
or more shareholders reconstruct the secret. -/
theorem reconstructs (p : Platform) (distinct : Function.Injective p.point)
    (faithful : ∀ s a, p.delivered s a = (shamir 2 p.point).share s a)
    (S : Finset (Fin 5)) (large : 2 + 1 ≤ S.card) (s : ZMod 7) (a : Fin 2 → ZMod 7) :
    reconstruct p.point S (p.delivered s a) = s := by
  rw [faithful s a]
  exact reconstruct_shares 2 p.point distinct S large s a

/-- With all five premises, what any two shareholders get to see has the same
law for every secret. -/
theorem hides_secret (p : Platform) (distinct : Function.Injective p.point)
    (nonzero : ∀ i, p.point i ≠ 0)
    (faithful : ∀ s a, p.delivered s a = (shamir 2 p.point).share s a)
    (uniform : p.coins = PMF.uniformOfFintype (Fin 2 → ZMod 7))
    (closed : ∀ C, p.exposed C = C)
    (C : Finset (Fin 5)) (small : C.card ≤ 2) (s s' : ZMod 7) :
    p.viewLaw C s = p.viewLaw C s' := by
  rw [p.viewLaw_exposed faithful uniform C s, p.viewLaw_exposed faithful uniform C s',
    closed C]
  exact shamir_private 2 p.point distinct nonzero C small s s'

end Platform

/-- The certified dealing: the points one to five, uniform coefficients, the
scheme's shares, and each share seen by its holder only. -/
def ideal : Platform :=
  ⟨typicalPoint, PMF.uniformOfFintype (Fin 2 → ZMod 7),
    fun s a => (shamir 2 typicalPoint).share s a, fun C => C⟩

/-- The same with every share seen by everybody. -/
def overheard : Platform :=
  ⟨typicalPoint, PMF.uniformOfFintype (Fin 2 → ZMod 7),
    fun s a => (shamir 2 typicalPoint).share s a, fun _ => Finset.univ⟩

/-- With every share seen by everybody, even the empty set of shareholders has
different laws for the secrets three and four. -/
theorem overheard_reveals : overheard.viewLaw ∅ 3 ≠ overheard.viewLaw ∅ 4 := by
  have large : 2 + 1 ≤ (Finset.univ : Finset (Fin 5)).card := by decide +kernel
  have differ : (3 : ZMod 7) ≠ 4 := by decide +kernel
  rw [overheard.viewLaw_exposed (fun _ _ => rfl) rfl ∅ 3,
    overheard.viewLaw_exposed (fun _ _ => rfl) rfl ∅ 4]
  exact shamir_reveals 2 typicalPoint typical_injective Finset.univ large 3 4 differ

def premises : List (Premise Platform) := [
  ⟨"points/distinct",
    "No two shareholders have the same point.",
    fun p => Function.Injective p.point⟩,
  ⟨"points/nonzero",
    "No shareholder has the point zero, at which the polynomial is the secret.",
    fun p => ∀ i, p.point i ≠ 0⟩,
  ⟨"dealer/shares-follow-the-scheme",
    "The share the dealer hands each holder is the value at its point of the polynomial with constant term the secret and the dealer's coefficients. A dealer that hands out inconsistent shares is not detected by anything here.",
    fun p => ∀ s a, p.delivered s a = (shamir 2 p.point).share s a⟩,
  ⟨"dealer/uniform-coefficients",
    "The dealer's coefficients are uniform and independent. Biased or reused randomness breaks this.",
    fun p => p.coins = PMF.uniformOfFintype (Fin 2 → ZMod 7)⟩,
  ⟨"channels/each-share-reaches-only-its-holder",
    "A set of shareholders gets to see its own shares and no others. That the channels from the dealer are private is an obligation on the surrounding system.",
    fun p => ∀ C, p.exposed C = C⟩]

def reconstructArgument : Argument Platform premises where
  name := "deployment/any-three-shareholders-reconstruct-the-secret"
  description := "From the shares handed to any set of three or more shareholders, interpolation at zero gives the secret, whatever the dealer's coefficients are. Nothing about the points being non-zero, the law of the coefficients or who sees which share is needed."
  dependencies := ["points/distinct", "dealer/shares-follow-the-scheme"]
  known := by simp [premises]
  conclusion p := ∀ (S : Finset (Fin 5)), 2 + 1 ≤ S.card →
    ∀ (s : ZMod 7) (a : Fin 2 → ZMod 7), reconstruct p.point S (p.delivered s a) = s
  proof p evidence := by
    have distinct : Function.Injective p.point :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have faithful : ∀ s a, p.delivered s a = (shamir 2 p.point).share s a :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact fun S large s a => p.reconstructs distinct faithful S large s a

def privacyArgument : Argument Platform premises where
  name := "deployment/any-two-shareholders-learn-nothing"
  description := "What any set of at most two shareholders gets to see has the same law for every secret. This is perfect privacy before anything is announced; after a public reconstruction everyone who heard three shares knows the secret."
  dependencies := ["points/distinct", "points/nonzero", "dealer/shares-follow-the-scheme",
    "dealer/uniform-coefficients", "channels/each-share-reaches-only-its-holder"]
  known := by simp [premises]
  conclusion p := ∀ (C : Finset (Fin 5)), C.card ≤ 2 →
    ∀ s s' : ZMod 7, p.viewLaw C s = p.viewLaw C s'
  proof p evidence := by
    have distinct : Function.Injective p.point :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have nonzero : ∀ i, p.point i ≠ 0 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have faithful : ∀ s a, p.delivered s a = (shamir 2 p.point).share s a :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have uniform : p.coins = PMF.uniformOfFintype (Fin 2 → ZMod 7) :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have closed : ∀ C, p.exposed C = C :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    exact fun C small s s' =>
      p.hides_secret distinct nonzero faithful uniform closed C small s s'

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/two-shareholders-at-one-point-hold-one-share",
      "With the first shareholder moved to the second's point, the two hold the same share for every secret and all coefficients, so a set of three that contains both has only two values to interpolate from. The premise that the points are distinct is not redundant.",
      ∀ (s : ZMod 7) (a : Fin 2 → ZMod 7),
        (shamir 2 clashPoint).share s a 0 = (shamir 2 clashPoint).share s a 1,
      fun s a => equal_points_equal_shares 2 clashPoint 0 1 clash_same s a⟩,
    ⟨"boundary/a-shareholder-at-the-point-zero-holds-the-secret",
      "With the first shareholder moved to the point zero, its share is the secret for all coefficients. The premise that no point is zero is not redundant.",
      ∀ (s : ZMod 7) (a : Fin 2 → ZMod 7), (shamir 2 zeroedPoint).share s a 0 = s,
      fun s a => zero_point_holds_secret 2 zeroedPoint 0 zeroed_zero s a⟩,
    ⟨"boundary/a-dealer-that-changes-a-share-makes-the-reconstruction-wrong",
      "With one added to the first shareholder's share, the first three shareholders reconstruct something other than the secret, for every secret and all coefficients, and nothing shows it. The premise that the dealer's shares follow the scheme is not redundant.",
      ∀ (s : ZMod 7) (a : Fin 2 → ZMod 7),
        reconstruct typicalPoint firstThree (tampered s a) ≠ s,
      tampered_wrong⟩,
    ⟨"boundary/a-dealer-with-zero-coefficients-gives-everyone-the-secret",
      "With both coefficients zero every shareholder's share is the secret. The premise that the coefficients are uniform is not redundant.",
      ∀ (s : ZMod 7) (i : Fin 5), (shamir 2 typicalPoint).share s (fun _ => 0) i = s,
      fun s i => zero_coefficients_share 2 typicalPoint s i⟩,
    ⟨"boundary/shares-seen-by-everybody-reveal-the-secret",
      "With every share seen by everybody, what even the empty set of shareholders gets to see has different laws for the secrets three and four. The premise on the channels is not redundant.",
      overheard.viewLaw ∅ 3 ≠ overheard.viewLaw ∅ 4, overheard_reveals⟩]
  arguments := [reconstructArgument, privacyArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact typical_injective
    · exact typical_nonzero
    · exact fun _ _ => rfl
    · rfl
    · exact fun _ => rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def pointsPackage : AssumptionPackage premises :=
  ⟨"sound-points", "The shareholders' points are distinct and none is zero.",
    ["points/distinct", "points/nonzero"], by decide, by simp [premises]⟩

def dealerPackage : AssumptionPackage premises :=
  ⟨"trusted-dealer",
    "The dealer hands out the scheme's shares for uniform coefficients.",
    ["dealer/shares-follow-the-scheme", "dealer/uniform-coefficients"], by decide,
    by simp [premises]⟩

def channelPackage : AssumptionPackage premises :=
  ⟨"private-channels", "Each share reaches its holder and nobody else.",
    ["channels/each-share-reaches-only-its-holder"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [pointsPackage, dealerPackage, channelPackage], by decide⟩

end
end Dovetail.Examples.ThresholdSharing
