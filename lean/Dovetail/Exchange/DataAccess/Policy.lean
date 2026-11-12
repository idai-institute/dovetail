import Dovetail.Exchange.DataAccess.Capability

/-! # Release ceilings: the most a provider's owner ever lets out

A client's request is `entitles f` for an entitlement `f : Dataset → K`, and a package proves
`OnlyLearns f`. Whether `f` itself is acceptable to the provider used to be the provider model's
judgement. A *release ceiling* takes that judgement away from the model: the provider's human owner
states once, in Lean, the most that may ever be released, `g : Dataset → C`, and the provider's
gateway refuses to propose any package whose served code is not proved to reveal at most `g`
(`RespectsCeiling g code`). Whatever the model accepts, the client learns at most `g`.

* `Within f g`: `f` reveals no more than `g` (equal `g` forces equal `f`).
* `onlyLearns_of_within`: a proof for the client's entitlement is a proof for any ceiling above it.
  This is how a package usually discharges the ceiling.
* `not_within_of_witness`: two datasets with equal `g` and different `f` show that a request
  exceeds the ceiling, so no package for it can satisfy both (`exceeds_ceiling`).
* `RespectsCeiling g code`: what the gateway checks, for the very `code` the executor serves.
  With `onlyLearns_seq`, it bounds every later call of the agreement, over every version of the
  dataset, by `List.map g`.
-/
noncomputable section
namespace Dovetail.Exchange.DataAccess
open Dovetail.Protocol

/-! ## Comparing what two functions of the data reveal -/

/-- `f` reveals no more than `g`: datasets that `g` cannot tell apart, `f` cannot either. -/
def Within {Data K C : Type} (f : Data → K) (g : Data → C) : Prop :=
  ∀ D D', g D = g D' → f D = f D'

theorem within_refl {Data K : Type} (f : Data → K) : Within f f :=
  fun _ _ h => h

theorem within_trans {Data K C E : Type} {f : Data → K} {g : Data → C} {h : Data → E}
    (fg : Within f g) (gh : Within g h) : Within f h :=
  fun D D' same => fg D D' (gh D D' same)

/-- If `f` is computed from `g`, it reveals no more than `g`. -/
theorem within_of_factor {Data K C : Type} {f : Data → K} {g : Data → C} (φ : C → K)
    (h : ∀ D, f D = φ (g D)) : Within f g := by
  intro D D' same
  rw [h D, h D', same]

/-- Learning at most `f`, where `f` is within `g`, is learning at most `g`. -/
theorem onlyLearns_of_within {I : Interface} {Data K C : Type} {f : Data → K} {g : Data → C}
    {svc : Data → Service I} (only : OnlyLearns f svc) (h : Within f g) : OnlyLearns g svc :=
  onlyLearns_mono h only

/-- A counterexample: two datasets the ceiling `g` cannot tell apart but `f` can. -/
theorem not_within_of_witness {Data K C : Type} {f : Data → K} {g : Data → C} (D D' : Data)
    (same : g D = g D') (differ : f D ≠ f D') : ¬ Within f g :=
  fun h => differ (h D D' same)

/-! ## The obligation the provider's gateway checks -/

/-- The served `code` reveals at most the ceiling `g`, to every client program (its result and its
complete call/reply transcript). -/
def RespectsCeiling {C : Type} (g : Dataset → C) (code : Code) : Prop :=
  OnlyLearns g (service code)

/-- The usual proof: the package's proof for the client's entitlement `f`, and `f` within `g`. -/
theorem respectsCeiling_of_onlyLearns {K C : Type} {f : Dataset → K} {g : Dataset → C} {code : Code}
    (only : OnlyLearns f (service code)) (h : Within f g) : RespectsCeiling g code :=
  onlyLearns_of_within only h

/-- Code that answers from the ceiling alone respects it. -/
theorem respectsCeiling_of_factor {C : Type} (g : Dataset → C) (code : Code) (φ : C → Query → Reply)
    (h : ∀ D q, code D q = φ (g D) q) : RespectsCeiling g code :=
  onlyLearns_of_factor g code φ h

/-- The ceiling holds for every later call of the agreement: over any sequence of dataset versions,
adaptively and in any order, the client learns at most the ceiling of each version. -/
theorem RespectsCeiling.seq {C : Type} {g : Dataset → C} {code : Code} (h : RespectsCeiling g code) :
    OnlyLearns (List.map g) (serviceSeq code) :=
  onlyLearns_seq h

/-- The same for the service the executor runs: the ceiling of the normalized data. -/
theorem RespectsCeiling.normalized {C : Type} (s : Schema) {g : Dataset → C} {code : Code}
    (h : RespectsCeiling g code) : OnlyLearns (g ∘ s.normalize) (serviceOn s code) :=
  onlyLearns_serviceOn s h

/-- A ceiling bounds every entitlement a package can prove: if a package delivers `f` and respects
`g`, then `f` is within `g`. So a request that exceeds the ceiling can never be both served exactly
and respected; the provider declines it. -/
theorem within_of_delivers {K C : Type} {f : Dataset → K} {g : Dataset → C} {code : Code}
    (delivers : Delivers f (service code)) (ceiling : RespectsCeiling g code) : Within f g := by
  intro D D' same
  obtain ⟨client, hc⟩ := delivers
  have h := congrArg (fun law => law.map Prod.fst) (ceiling K client D D' same)
  simp only [view_result, hc] at h
  exact pure_injective h

end Dovetail.Exchange.DataAccess
