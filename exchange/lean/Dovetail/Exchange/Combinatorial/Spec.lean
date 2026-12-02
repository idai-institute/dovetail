import Dovetail.Protocol.Verification
import Dovetail.Exchange.Combinatorial.Basic

set_option autoImplicit false

/-! Requester-owned specifications for combinatorial auctions of any size (`Basic`). Every
specification fixes the size and the model shape (`model code`, only the code varies) and then lists
properties of the code, for every bidder:

* `Truthful`: reporting its true values is a dominant strategy (Dovetail's `Sealed.Dominant`);
* `IndividuallyRational`: a truthful bidder never ends with negative utility
  (`Sealed.IndividuallyRational`);
* `Efficient`: the assignment maximises the total reported value;
* `ExactVCG`: the code is exactly `reference`, Dovetail's VCG over every assignment.

`request n m bound props` is the specification of that size with the properties `props`. -/
noncomputable section
namespace Dovetail.Exchange.Combinatorial
open Dovetail.Protocol Dovetail.Verification Dovetail.Mechanisms Dovetail.Mechanisms.Combinatorial
open scoped BigOperators
variable {n m bound : ℕ}

/-! ## The properties -/

/-- The code as a Dovetail sealed-bid mechanism, with Dovetail's own bidder model. -/
abbrev asSealed (code : Code n m bound) : Sealed n :=
  ⟨Bid m bound, Bid m bound, Result n m bound, code, outcomeUtility, fun _ v => .submit v⟩

def Truthful (code : Code n m bound) : Prop := (asSealed code).Dominant

def IndividuallyRational (code : Code n m bound) : Prop := (asSealed code).IndividuallyRational

def Efficient (code : Code n m bound) : Prop :=
  ∀ (r : Profile n m bound) (a : Assignment n m), welfare r a ≤ welfare r (code r).assignment

def ExactVCG (code : Code n m bound) : Prop := code = reference n m bound

inductive Property where
  | truthful
  | individuallyRational
  | efficient
  | exactVCG
  deriving DecidableEq, Repr

namespace Property

def name : Property → String
  | truthful => "combinatorial/truthful"
  | individuallyRational => "combinatorial/individually-rational"
  | efficient => "combinatorial/efficient"
  | exactVCG => "combinatorial/exact-vcg"

def holds : Property → Code n m bound → Prop
  | truthful => Truthful
  | individuallyRational => IndividuallyRational
  | efficient => Efficient
  | exactVCG => ExactVCG

/-- Catalog spelling of a requirement name (the same strings as `name`). -/
def ofName : String → Option Property
  | "combinatorial/truthful" => some truthful
  | "combinatorial/individually-rational" => some individuallyRational
  | "combinatorial/efficient" => some efficient
  | "combinatorial/exact-vcg" => some exactVCG
  | _ => none

/-- The catalog spelling of a property names that property. -/
theorem ofName_name (q : Property) : ofName q.name = some q := by
  cases q <;> rfl

end Property

/-! ## The requester-fixed model -/

/-- One provider role (the marketplace, index 0) whose private type is the profile of submissions and
whose strategy outputs the mechanism's result; the environment only reads the results. -/
def arena (n m bound : ℕ) : Arena 1 where
  State := List (Result n m bound)
  Event := Result n m bound
  Action _ := Result n m bound
  EnvAction := Unit
  PrivateType _ := Profile n m bound
  View _ := Unit
  EnvView := List (Result n m bound)
  initial _ := PMF.pure []
  step s _ a := PMF.pure (s ++ [a 0], [a 0])
  observe _ _ := ()
  envObserve h := History.current h

def context (n m bound : ℕ) : OperationalContext (arena n m bound) where
  prior := PMF.pure fun _ _ => none
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (), Set.mem_univ _⟩
  horizon := 0
  utility _ _ _ := 0
  outside _ _ := 0
  integrable _ _ _ _ _ := by simp only [mul_zero]; exact summable_zero

def substrate : String :=
  "Combinatorial auction: the marketplace holds the other bidders' submissions, the executor runs the " ++
  "agreed code on every submission and returns the client's goods and payment and the whole outcome. " ++
  "Requirements quantify over every profile of bounded whole-number bundle bids and abstentions."

def profile (code : Code n m bound) : (arena n m bound).Profile := fun _ bids _ => PMF.pure (code bids)

/-- The candidate model: everything but the mechanism code is fixed by the requester. -/
def model (code : Code n m bound) : Model 1 := ⟨arena n m bound, context n m bound, profile code, substrate⟩

/-- Equal point masses have equal points. -/
theorem pure_injective {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have h' := congrArg PMF.support h
  simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using h'

/-- Two codes with the same model are the same code. -/
theorem model_injective {code code' : Code n m bound} (h : model code = model code') : code = code' := by
  have hp : profile code = profile code' := by
    simp only [model, Model.mk.injEq, heq_eq_eq, true_and] at h
    exact h.1
  funext bids
  exact pure_injective (congrFun (congrFun (congrFun hp 0) bids) ())

/-! ## Specifications

A request lists requirement names (literal strings, so Dovetail's audit can read them). The name `q`
states `∀ code, M = model code → holdsName q code`; an unknown name states `False`. -/

/-- The property a requirement name stands for. -/
def holdsName (q : String) (code : Code n m bound) : Prop :=
  match Property.ofName q with
  | some p => p.holds code
  | none => False

/-- A property's own name states exactly that property. -/
theorem holdsName_name (p : Property) (code : Code n m bound) : holdsName p.name code ↔ p.holds code := by
  simp [holdsName, Property.ofName_name]

def fixedName : String := "combinatorial/fixed-model"

/-- The requirement that pins a candidate model to the executor's format, at this size. -/
def fixedModel (n m bound : ℕ) (M : Model 1) : Requirement M :=
  ⟨fixedName, ∃ code : Code n m bound, M = model code⟩

def requirement (n m bound : ℕ) (M : Model 1) (q : String) : Requirement M :=
  ⟨q, ∀ code : Code n m bound, M = model code → holdsName q code⟩

/-- The requirements named `names`, as a `List.foldr` (Dovetail's metadata exporter reads folds
structurally; it does not unfold `List.map`). -/
def requirements (n m bound : ℕ) (M : Model 1) (names : List String) : List (Requirement M) :=
  names.foldr (fun q rest => requirement n m bound M q :: rest) []

/-- `requirements` is `List.map requirement`. -/
theorem requirements_eq_map (M : Model 1) (names : List String) :
    requirements n m bound M names = names.map (requirement n m bound M) := by
  induction names with
  | nil => rfl
  | cons q rest ih => simp only [requirements, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

/-- The sealed request for an auction of `n` bidders, `m` items and values up to `bound`, with the
requirements named `names`. -/
def request (n m bound : ℕ) (names : List String) (nodup : (fixedName :: names).Nodup) : Specification 1 where
  requirements M := fixedModel n m bound M :: requirements n m bound M names
  nonempty _ := by simp
  unique_names M := by
    have : (fixedModel n m bound M :: requirements n m bound M names).map Requirement.name = fixedName :: names := by
      simp [requirements_eq_map, fixedModel, requirement, List.map_map, Function.comp_def]
    rw [this]
    exact nodup

/-- How any candidate discharges `request n m bound names`: prove each named property of its code. -/
theorem certificate_of (names : List String) (nodup : (fixedName :: names).Nodup) (code : Code n m bound)
    (h : ∀ q ∈ names, holdsName q code) :
    Certificate ((request n m bound names nodup).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, request, requirements_eq_map, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨q, hq, rfl⟩
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact h q hq

/-- A candidate whose code has every property discharges any request of known names. -/
theorem certificate_of_all (names : List String) (nodup : (fixedName :: names).Nodup) (code : Code n m bound)
    (known : ∀ q ∈ names, (Property.ofName q).isSome) (all : ∀ p : Property, p.holds code) :
    Certificate ((request n m bound names nodup).bundle (model code)) := by
  refine certificate_of names nodup code fun q hq => ?_
  have k := known q hq
  unfold holdsName
  cases h : Property.ofName q with
  | none => simp [h] at k
  | some p => exact all p

/-- Every certified candidate has an auction model whose code satisfies the owner's properties. -/
def Adequate (S : Specification 1) (cond : List Property) : Prop :=
  ∃ n m bound : ℕ, ∀ M, Certificate (S.bundle M) →
    ∃ code : Code n m bound, M = model code ∧ ∀ q ∈ cond, q.holds code

/-- A request implies each owner property explicitly included among its requirements. -/
theorem adequate_request (n m bound : ℕ) (names : List String) (nodup : (fixedName :: names).Nodup)
    (cond : List Property) (sub : ∀ q ∈ cond, q.name ∈ names) :
    Adequate (request n m bound names nodup) cond := by
  refine ⟨n, m, bound, ?_⟩
  intro M cert
  obtain ⟨code, rfl⟩ := cert (fixedModel n m bound M) List.mem_cons_self
  refine ⟨code, rfl, fun q hq => ?_⟩
  have mem : requirement n m bound (model code) q.name ∈
      (request n m bound names nodup).requirements (model code) := by
    show _ ∈ fixedModel n m bound _ :: requirements n m bound _ names
    rw [requirements_eq_map]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q.name, sub q hq, rfl⟩)
  exact (holdsName_name q code).mp (cert _ mem code rfl)

end Dovetail.Exchange.Combinatorial
