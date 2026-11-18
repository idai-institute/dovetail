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

theorem name_injective : Function.Injective name := by
  intro a b h
  cases a <;> cases b <;> simp_all [name]

theorem name_ne_fixed (q : Property) : q.name ≠ "auction/fixed-model" := by
  cases q <;> simp [name]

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

/-! ## Specifications -/

/-- The requirement that pins a candidate model to the executor's format. -/
def fixedModel (M : Model 1) : Requirement M :=
  ⟨"auction/fixed-model", ∃ code : Code, M = model code⟩

def requirement (M : Model 1) (q : Property) : Requirement M :=
  ⟨q.name, ∀ code : Code, M = model code → q.holds code⟩

/-- The sealed request with properties `props`. -/
def request (props : List Property) (nodup : props.Nodup) : Specification 1 where
  requirements M := fixedModel M :: props.map (requirement M)
  nonempty _ := by simp
  unique_names M := by
    simp only [List.map_cons, List.map_map]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_map, Function.comp, fixedModel, requirement, not_exists, not_and]
      intro q _ h
      exact Property.name_ne_fixed q h
    · have : (Requirement.name ∘ requirement M) = Property.name := rfl
      rw [this]
      exact nodup.map Property.name_injective

/-- Truthful only (weaker than the owner's usual condition; J2 refuses it). -/
def truthfulOnly : Specification 1 := request [.truthful] (by decide)
/-- Truthful and individually rational. -/
def truthfulIR : Specification 1 := request [.truthful, .individuallyRational] (by decide)
/-- Truthful, individually rational and efficient. -/
def standard : Specification 1 :=
  request [.truthful, .individuallyRational, .efficient] (by decide)
/-- The standard properties, and the code is exactly VCG. -/
def exact : Specification 1 :=
  request [.truthful, .individuallyRational, .efficient, .exactVCG] (by decide)

/-- How any candidate discharges `request props`: prove each property of its code. -/
theorem certificate_of (props : List Property) (nodup : props.Nodup) (code : Code)
    (h : ∀ q ∈ props, q.holds code) : Certificate ((request props nodup).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, request, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨q, hq, rfl⟩
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact h q hq

/-! ## Adequacy (J2): the sealed spec implies the owner's acceptance condition -/

/-- Every model certified against `S` runs code with the properties `cond`. -/
def Adequate (S : Specification 1) (cond : List Property) : Prop :=
  ∀ M, Certificate (S.bundle M) → ∃ code : Code, M = model code ∧ ∀ q ∈ cond, q.holds code

/-- A request is adequate for every condition it lists. The gateway checks J2 by elaborating
`adequate_request _ _ _ (by decide)`, which fails when a required property is missing. -/
theorem adequate_request (props : List Property) (nodup : props.Nodup) (cond : List Property)
    (sub : ∀ q ∈ cond, q ∈ props) : Adequate (request props nodup) cond := by
  intro M cert
  obtain ⟨code, rfl⟩ := cert (fixedModel M) List.mem_cons_self
  refine ⟨code, rfl, fun q hq => ?_⟩
  have mem : requirement (model code) q ∈ (request props nodup).requirements (model code) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, sub q hq, rfl⟩)
  exact cert _ mem code rfl

end Dovetail.Exchange.Auction
