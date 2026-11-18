import Dovetail.Protocol.Verification
import Dovetail.Exchange.Auction.Basic

/-! Requester-owned specifications for the SATS auction family (docs/design/negotiation-loop.md).

The client (bidder 0) asks the marketplace for mechanism code. Every specification fixes the model
shape (`model code`, only the code varies) and then lists properties of the code:

* `Truthful`: bidding its true values is the client's best strategy, whatever the others bid;
* `IndividuallyRational`: a truthful client never pays more than the bundle it wins is worth;
* `Efficient`: the goods go to the assignment with the largest reported welfare;
* `ExactVCG`: the code is exactly Dovetail's VCG, tie order included. This pins every output bit,
  so it also rules out hidden channels in the payment.

`request props` is the specification with the properties `props`. The client owner's acceptance
condition is a list of properties too, and `Adequate S cond` (J2 in the design) says every model
certified against `S` has code satisfying `cond`. -/
noncomputable section
namespace Dovetail.Exchange.Auction
open Dovetail.Protocol Dovetail.Verification

/-! ## The properties -/

def Truthful (code : Code) : Prop :=
  ∀ (p : Profile) (v alt : Bid),
    utility v client (code (Function.update p client alt)) ≤
      utility v client (code (Function.update p client v))

def IndividuallyRational (code : Code) : Prop :=
  ∀ p : Profile, 0 ≤ utility (p client) client (code p)

def Efficient (code : Code) : Prop :=
  ∀ (p : Profile) (a : Assignment), welfare p a ≤ welfare p (code p).assignment

def ExactVCG (code : Code) : Prop := code = vcg

inductive Property where
  | truthful
  | individuallyRational
  | efficient
  | exactVCG
  deriving DecidableEq, Repr

namespace Property

def name : Property → String
  | truthful => "auction/truthful"
  | individuallyRational => "auction/individually-rational"
  | efficient => "auction/efficient"
  | exactVCG => "auction/exact-vcg"

def holds : Property → Code → Prop
  | truthful => Truthful
  | individuallyRational => IndividuallyRational
  | efficient => Efficient
  | exactVCG => ExactVCG

/-- Catalog spelling of a requirement name (the same strings as `name`). -/
def ofName : String → Option Property
  | "auction/truthful" => some truthful
  | "auction/individually-rational" => some individuallyRational
  | "auction/efficient" => some efficient
  | "auction/exact-vcg" => some exactVCG
  | _ => none

theorem ofName_name (q : Property) : ofName q.name = some q := by
  cases q <;> rfl

end Property

/-! ## The requester-fixed model -/

/-- One provider role (the marketplace, index 0) whose private type is the profile of bids and
whose strategy outputs the mechanism's result; the environment only reads the results. -/
def arena : Arena 1 where
  State := List Result
  Event := Result
  Action _ := Result
  EnvAction := Unit
  PrivateType _ := Profile
  View _ := Unit
  EnvView := List Result
  initial _ := PMF.pure []
  step s _ a := PMF.pure (s ++ [a 0], [a 0])
  observe _ _ := ()
  envObserve h := History.current h

def context : OperationalContext arena where
  prior := PMF.pure fun _ _ _ => 0
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (), Set.mem_univ _⟩
  horizon := 0
  utility _ _ _ := 0
  outside _ _ := 0
  integrable _ _ _ _ _ := by simp only [mul_zero]; exact summable_zero

def substrate : String :=
  "Sealed-bid combinatorial auction: the marketplace holds the other bidders' bids, the executor " ++
  "runs the agreed code on the full profile and returns the client's bundle and payment. " ++
  "Requirements quantify over every profile of whole-number bundle bids."

def profile (code : Code) : arena.Profile := fun _ bids _ => PMF.pure (code bids)

/-- The candidate model: everything but the mechanism code is fixed by the requester. -/
def model (code : Code) : Model 1 := ⟨arena, context, profile code, substrate⟩

theorem pure_injective {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have h' := congrArg PMF.support h
  simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using h'

theorem model_injective {code code' : Code} (h : model code = model code') : code = code' := by
  have hp : profile code = profile code' := by
    simp only [model, Model.mk.injEq, heq_eq_eq, true_and] at h
    exact h.1
  funext bids
  exact pure_injective (congrFun (congrFun (congrFun hp 0) bids) ())

/-! ## Specifications

A request lists requirement names (literal strings, so Dovetail's audit can read them). The name
`n` states `∀ code, M = model code → holdsName n code`; an unknown name states `False`. -/

/-- The property a requirement name stands for. -/
def holdsName (n : String) (code : Code) : Prop :=
  match Property.ofName n with
  | some q => q.holds code
  | none => False

theorem holdsName_name (q : Property) (code : Code) : holdsName q.name code ↔ q.holds code := by
  simp [holdsName, Property.ofName_name]

def fixedName : String := "auction/fixed-model"

/-- The requirement that pins a candidate model to the executor's format. -/
def fixedModel (M : Model 1) : Requirement M :=
  ⟨fixedName, ∃ code : Code, M = model code⟩

def requirement (M : Model 1) (n : String) : Requirement M :=
  ⟨n, ∀ code : Code, M = model code → holdsName n code⟩

/-- The requirements named `names`, as a `List.foldr` (Dovetail's metadata exporter reads folds
structurally; it does not unfold `List.map`). -/
def requirements (M : Model 1) (names : List String) : List (Requirement M) :=
  names.foldr (fun n rest => requirement M n :: rest) []

theorem requirements_eq_map (M : Model 1) (names : List String) :
    requirements M names = names.map (requirement M) := by
  induction names with
  | nil => rfl
  | cons n rest ih => simp only [requirements, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

/-- The sealed request with the requirements named `names`. -/
def request (names : List String) (nodup : (fixedName :: names).Nodup) : Specification 1 where
  requirements M := fixedModel M :: requirements M names
  nonempty _ := by simp
  unique_names M := by
    have : (fixedModel M :: requirements M names).map Requirement.name = fixedName :: names := by
      simp [requirements_eq_map, fixedModel, requirement, List.map_map, Function.comp_def]
    rw [this]
    exact nodup

/-- Truthful only (weaker than the owner's usual condition; J2 refuses it). -/
def truthfulOnly : Specification 1 := request ["auction/truthful"] (by decide)
/-- Truthful and individually rational. -/
def truthfulIR : Specification 1 :=
  request ["auction/truthful", "auction/individually-rational"] (by decide)
/-- Truthful, individually rational and efficient. -/
def standard : Specification 1 :=
  request ["auction/truthful", "auction/individually-rational", "auction/efficient"] (by decide)
/-- The standard properties, and the code is exactly VCG. -/
def exact : Specification 1 :=
  request ["auction/truthful", "auction/individually-rational", "auction/efficient", "auction/exact-vcg"]
    (by decide)

/-- How any candidate discharges `request names`: prove each named property of its code. -/
theorem certificate_of (names : List String) (nodup : (fixedName :: names).Nodup) (code : Code)
    (h : ∀ n ∈ names, holdsName n code) : Certificate ((request names nodup).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, request, requirements_eq_map, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨n, hn, rfl⟩
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact h n hn

/-- A candidate whose code has every property discharges any request of known names. -/
theorem certificate_of_all (names : List String) (nodup : (fixedName :: names).Nodup) (code : Code)
    (known : ∀ n ∈ names, (Property.ofName n).isSome) (all : ∀ q : Property, q.holds code) :
    Certificate ((request names nodup).bundle (model code)) := by
  refine certificate_of names nodup code fun n hn => ?_
  have k := known n hn
  unfold holdsName
  cases h : Property.ofName n with
  | none => simp [h] at k
  | some q => exact all q

/-! ## Adequacy (J2): the sealed spec implies the owner's acceptance condition -/

/-- Every model certified against `S` runs code with the properties `cond`. -/
def Adequate (S : Specification 1) (cond : List Property) : Prop :=
  ∀ M, Certificate (S.bundle M) → ∃ code : Code, M = model code ∧ ∀ q ∈ cond, q.holds code

/-- A request is adequate for every condition it names. The gateway checks J2 by elaborating
`adequate_request _ _ _ (by decide)`, which fails when a required property is missing. -/
theorem adequate_request (names : List String) (nodup : (fixedName :: names).Nodup)
    (cond : List Property) (sub : ∀ q ∈ cond, q.name ∈ names) : Adequate (request names nodup) cond := by
  intro M cert
  obtain ⟨code, rfl⟩ := cert (fixedModel M) List.mem_cons_self
  refine ⟨code, rfl, fun q hq => ?_⟩
  have mem : requirement (model code) q.name ∈ (request names nodup).requirements (model code) := by
    show _ ∈ fixedModel _ :: requirements _ names
    rw [requirements_eq_map]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q.name, sub q hq, rfl⟩)
  exact (holdsName_name q code).mp (cert _ mem code rfl)

end Dovetail.Exchange.Auction
