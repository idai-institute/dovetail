import Dovetail.Exchange.Auction.Spec

/-! Round 3 (X8, `eval/sats/PREDICTIONS_R3.md`): the X6 goal clause without the auction kit.

The same definitions as `Goals` (near-efficiency with tolerance 5, `requestG`, `certificate_ofG`, J2 adequacy), in
their own namespace and without importing `Groves`, so an author who sees this module sees the requirement and
how to certify it, but no lemma that proves any mechanism truthful, individually rational or near-efficient.
`Goals` is unchanged (round-2b seals stay valid). The sealed X8 spec imports this module. -/
namespace Dovetail.Exchange.Auction.GoalSpec
open Dovetail.Protocol Dovetail.Verification Dovetail.Mechanisms.Combinatorial Dovetail.Optimization
open scoped BigOperators

def NearEfficient (d : ℚ) (code : Code) : Prop :=
  ∀ (p : Profile) (a : Assignment), welfare p a ≤ welfare p (code p).assignment + d

/-- The client's tolerance. -/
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


end Dovetail.Exchange.Auction.GoalSpec
