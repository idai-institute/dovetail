import Dovetail.Exchange.Auction.Spec
import Dovetail.Exchange.Auction.Groves

/-! Goal clauses for X6 (`eval/sats/PREDICTIONS_X6.md`): the client asks for more than truthful and IR.

* `NearEfficient d`: on every profile, the chosen assignment's reported welfare is within `d` of every
  assignment's (so of the optimum). The X6 client asks for `d = delta = 5`, catalog name
  `auction-g/near-efficient-5`.

Revenue is the client owner's *objective*, not a clause: no non-VCG design in round 2 paid at least VCG on
every auction, so "more revenue than VCG" is an average over auctions, which a for-all statement cannot carry.

Kit: `near_efficient` says a Groves mechanism on the full menu whose score stays within a band of width
`hi - lo` loses at most `hi - lo` welfare. With `GrovesKit.truthful` and `GrovesKit.individually_rational`
this certifies the whole X6 request for any client-independent score of band width at most 5.

`requestG names` builds a request over original names and `auction-g/...` names; `adequate_requestG` is J2:
the owner's condition holds whenever every property it needs is named. The original `Property` type and
`request` are unchanged, so earlier packages and seals stay valid. -/
namespace Dovetail.Exchange.Auction.Goals
open Dovetail.Protocol Dovetail.Verification Dovetail.Mechanisms.Combinatorial Dovetail.Optimization
open scoped BigOperators

def NearEfficient (d : ℚ) (code : Code) : Prop :=
  ∀ (p : Profile) (a : Assignment), welfare p a ≤ welfare p (code p).assignment + d

/-- The X6 client's tolerance. -/
def delta : ℚ := 5

inductive PropertyG where
  | orig (q : Property)
  | nearEfficient
  deriving DecidableEq

namespace PropertyG
def name : PropertyG → String
  | orig q => q.name
  | nearEfficient => "auction-g/near-efficient-5"

def ofName : String → Option PropertyG
  | "auction-g/near-efficient-5" => some nearEfficient
  | n => (Property.ofName n).map orig

def holds : PropertyG → Code → Prop
  | orig q => q.holds
  | nearEfficient => NearEfficient delta

theorem ofName_name (q : PropertyG) : ofName q.name = some q := by
  cases q with
  | orig q => cases q <;> rfl
  | nearEfficient => rfl
end PropertyG

def holdsNameG (n : String) (code : Code) : Prop :=
  match PropertyG.ofName n with
  | some q => q.holds code
  | none => False

theorem holdsNameG_name (q : PropertyG) (code : Code) : holdsNameG q.name code ↔ q.holds code := by
  simp [holdsNameG, PropertyG.ofName_name]

def requirementG (M : Model 1) (n : String) : Requirement M :=
  ⟨n, ∀ code : Code, M = model code → holdsNameG n code⟩

/-- By `foldr`, so that check-request's metadata reduces to a list constructor (as `requirementsX`). -/
def requirementsG (M : Model 1) (names : List String) : List (Requirement M) :=
  names.foldr (fun n rest => requirementG M n :: rest) []

theorem requirementsG_eq_map (M : Model 1) (names : List String) :
    requirementsG M names = names.map (requirementG M) := by
  induction names with
  | nil => rfl
  | cons n rest ih => simp only [requirementsG, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

/-- A request over original and goal names. -/
def requestG (names : List String) (nodup : (fixedName :: names).Nodup) : Specification 1 where
  requirements M := fixedModel M :: requirementsG M names
  nonempty _ := by simp
  unique_names M := by
    have : (fixedModel M :: requirementsG M names).map Requirement.name = fixedName :: names := by
      simp [requirementsG_eq_map, fixedModel, requirementG, List.map_map, Function.comp_def]
    rw [this]
    exact nodup

theorem certificate_ofG (names : List String) (nodup : (fixedName :: names).Nodup) (code : Code)
    (h : ∀ n ∈ names, holdsNameG n code) : Certificate ((requestG names nodup).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, requestG, requirementsG_eq_map, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨n, hn, rfl⟩
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact h n hn

/-- The owner's condition, over goal properties. -/
def AdequateG (S : Specification 1) (cond : List PropertyG) : Prop :=
  ∀ M : Model 1, Certificate (S.bundle M) → ∃ code : Code, M = model code ∧ ∀ q ∈ cond, q.holds code

/-- J2 for `requestG`: adequate for every property the request names. -/
theorem adequate_requestG (names : List String) (nodup : (fixedName :: names).Nodup)
    (cond : List PropertyG) (sub : ∀ q ∈ cond, q.name ∈ names) : AdequateG (requestG names nodup) cond := by
  intro M cert
  obtain ⟨code, rfl⟩ := cert (fixedModel M) List.mem_cons_self
  refine ⟨code, rfl, fun q hq => ?_⟩
  have mem : requirementG (model code) q.name ∈ (requestG names nodup).requirements (model code) := by
    show _ ∈ fixedModel _ :: requirementsG _ names
    rw [requirementsG_eq_map]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q.name, sub q hq, rfl⟩)
  exact (holdsNameG_name q code).mp (cert _ mem code rfl)

/-! ## Kit lemma -/

theorem welfare_eq_total (p : Profile) (a : Assignment) :
    welfare p a = Dovetail.Mechanisms.Groves.total (fun _ => (0 : ℚ)) (values (valuations p)) a := by
  simp [welfare, Dovetail.Mechanisms.Groves.total, values, valuations]

/-- A Groves mechanism on the full menu whose score stays in `[lo, hi]` loses at most `hi - lo` welfare. -/
theorem near_efficient_of_band (s : GrovesKit.Score) (lo hi : ℚ)
    (band : ∀ p a, lo ≤ s p a ∧ s p a ≤ hi) : NearEfficient (hi - lo) (GrovesKit.run menu s) := by
  intro p a
  dsimp only [GrovesKit.run]
  have best := menu.maximize_optimal
    (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p))) a (fullMenu_complete _ a rfl)
  have split : ∀ x : Assignment, Dovetail.Mechanisms.Groves.total (s p) (values (valuations p)) x =
      s p x + welfare p x := by
    intro x
    rw [welfare_eq_total]
    simp [Dovetail.Mechanisms.Groves.total]
  rw [split, split] at best
  have h1 := (band p a).1
  have h2 := (band p (menu.maximize (Dovetail.Mechanisms.Groves.total (s p) (values (valuations p))))).2
  linarith

/-- The X6 form: band width at most `delta`. -/
theorem near_efficient (s : GrovesKit.Score) (lo hi : ℚ) (band : ∀ p a, lo ≤ s p a ∧ s p a ≤ hi)
    (width : hi - lo ≤ delta) : NearEfficient delta (GrovesKit.run menu s) := by
  intro p a
  have := near_efficient_of_band s lo hi band p a
  linarith

/-! ## Reference designs (checked before any model run) -/

/-- VCG with a bonus of 5 on assignments where the client wins nothing: band [0, 5]. -/
def lossFee : GrovesKit.Score := fun _ a => if bundle a client = ∅ then 5 else 0

def lossFeeCode : Code := GrovesKit.run menu lossFee

theorem lossFee_band (p : Profile) (a : Assignment) : (0 : ℚ) ≤ lossFee p a ∧ lossFee p a ≤ 5 := by
  unfold lossFee; split <;> norm_num

theorem lossFeeCode_certificate :
    Certificate ((requestG ["auction/truthful", "auction/individually-rational", "auction-g/near-efficient-5"]
      (by decide)).bundle (model lossFeeCode)) := by
  refine certificate_ofG _ _ lossFeeCode ?_
  intro n hn
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact (holdsNameG_name (.orig .truthful) _).mpr (GrovesKit.truthful menu lossFee (fun _ _ => rfl))
  · exact (holdsNameG_name (.orig .individuallyRational) _).mpr (GrovesKit.individually_rational menu lossFee)
  · exact (holdsNameG_name .nearEfficient _).mpr
      (near_efficient lossFee 0 5 lossFee_band (by norm_num [delta]))

/-- fable-0 of X1 (a surcharge of 9.75 on winning) has band width 9.75 > 5: the kit lemma does not apply,
and on gsvm-001..040 its loss is measured (`eval/pxbench/sats/welfare.py`). -/
def surcharge975 : GrovesKit.Score := fun _ a => if bundle a client = ∅ then 0 else -(39 / 4 : ℚ)

end Dovetail.Exchange.Auction.Goals
