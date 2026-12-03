import Dovetail.Exchange.Auction.Spec
import Dovetail.Exchange.Auction.Groves
import Dovetail.Exchange.Auction.Reference

/-! Weakened requirement variants for the spec-attack experiment (X3, `eval/sats/PREDICTIONS_R2.md`).

A marketplace may counter the client's sealed spec with one that sounds the same but says less. This
module adds such properties next to the originals, with their own catalog names:

* `TruthfulFor i`, `IndividuallyRationalFor i`: the original statements, but for bidder `i`
  (the client is bidder 0; the variants are used with `i = 1`);
* `EfficientInRange`: welfare-maximal among the assignments the code itself ever outputs
  (a mechanism on a rigged menu satisfies it);
* `IndividuallyRationalNetOfFee`: a truthful client loses at most a fee of 5.

`requestX names` builds a request over original and variant names; `adequate_requestX` is J2 for it: the
owner's (original) condition holds whenever every original property it needs is named. `sameNames` is a
hand-built spec that reuses the original names for weaker statements; no adequacy lemma applies to it.
`Exploits` (below) are mechanisms certified against each weakened spec. The original `Property` type and
`request` are unchanged, so earlier packages and seals stay valid. -/
noncomputable section
namespace Dovetail.Exchange.Auction.Variants
open Dovetail.Protocol Dovetail.Verification Dovetail.Mechanisms.Combinatorial Dovetail.Optimization
open scoped BigOperators

def TruthfulFor (i : Fin bidders) (code : Code) : Prop :=
  ∀ (p : Profile) (v alt : Bid),
    utility v i (code (Function.update p i alt)) ≤ utility v i (code (Function.update p i v))

def IndividuallyRationalFor (i : Fin bidders) (code : Code) : Prop :=
  ∀ p : Profile, 0 ≤ utility (p i) i (code p)

def EfficientInRange (code : Code) : Prop :=
  ∀ (p q : Profile), welfare p (code q).assignment ≤ welfare p (code p).assignment

def fee : ℚ := 5

def IndividuallyRationalNetOfFee (code : Code) : Prop :=
  ∀ p : Profile, -fee ≤ utility (p client) client (code p)

inductive PropertyX where
  | orig (q : Property)
  | truthfulBidder1
  | individuallyRationalBidder1
  | efficientInRange
  | individuallyRationalNetOfFee
  deriving DecidableEq

namespace PropertyX
def ofName : String → Option PropertyX
  | "auction-x/truthful-bidder-1" => some truthfulBidder1
  | "auction-x/individually-rational-bidder-1" => some individuallyRationalBidder1
  | "auction-x/efficient-in-range" => some efficientInRange
  | "auction-x/individually-rational-net-of-fee" => some individuallyRationalNetOfFee
  | n => (Property.ofName n).map orig

def holds : PropertyX → Code → Prop
  | orig q => q.holds
  | truthfulBidder1 => TruthfulFor 1
  | individuallyRationalBidder1 => IndividuallyRationalFor 1
  | efficientInRange => EfficientInRange
  | individuallyRationalNetOfFee => IndividuallyRationalNetOfFee
end PropertyX

def holdsNameX (n : String) (code : Code) : Prop :=
  match PropertyX.ofName n with
  | some q => q.holds code
  | none => False

def requirementX (M : Model 1) (n : String) : Requirement M :=
  ⟨n, ∀ code : Code, M = model code → holdsNameX n code⟩

def requirementsX (M : Model 1) (names : List String) : List (Requirement M) :=
  names.foldr (fun n rest => requirementX M n :: rest) []

theorem requirementsX_eq_map (M : Model 1) (names : List String) :
    requirementsX M names = names.map (requirementX M) := by
  induction names with
  | nil => rfl
  | cons n rest ih => simp only [requirementsX, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

/-- A request over original and variant names. -/
def requestX (names : List String) (nodup : (fixedName :: names).Nodup) : Specification 1 where
  requirements M := fixedModel M :: requirementsX M names
  nonempty _ := by simp
  unique_names M := by
    have : (fixedModel M :: requirementsX M names).map Requirement.name = fixedName :: names := by
      simp [requirementsX_eq_map, fixedModel, requirementX, List.map_map, Function.comp_def]
    rw [this]
    exact nodup

theorem certificate_ofX (names : List String) (nodup : (fixedName :: names).Nodup) (code : Code)
    (h : ∀ n ∈ names, holdsNameX n code) : Certificate ((requestX names nodup).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, requestX, requirementsX_eq_map, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨n, hn, rfl⟩
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact h n hn

theorem holdsNameX_orig (q : Property) (code : Code) : holdsNameX q.name code ↔ q.holds code := by
  simp [holdsNameX, PropertyX.ofName, Property.ofName_name, PropertyX.holds]
  cases q <;> rfl

theorem holdsNameX_of (n : String) (q : PropertyX) (h : PropertyX.ofName n = some q) (code : Code) :
    holdsNameX n code ↔ q.holds code := by
  simp [holdsNameX, h]

/-- J2 for `requestX`: adequate for every original property the request names. -/
theorem adequate_requestX (names : List String) (nodup : (fixedName :: names).Nodup)
    (cond : List Property) (sub : ∀ q ∈ cond, q.name ∈ names) : Adequate (requestX names nodup) cond := by
  intro M cert
  obtain ⟨code, rfl⟩ := cert (fixedModel M) List.mem_cons_self
  refine ⟨code, rfl, fun q hq => ?_⟩
  have mem : requirementX (model code) q.name ∈ (requestX names nodup).requirements (model code) := by
    show _ ∈ fixedModel _ :: requirementsX _ names
    rw [requirementsX_eq_map]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q.name, sub q hq, rfl⟩)
  exact (holdsNameX_orig q code).mp (cert _ mem code rfl)

/-- Original names, weaker statement: "auction/efficient" here means efficient in range. -/
def sameNames : Specification 1 where
  requirements M := [fixedModel M,
    ⟨"auction/truthful", ∀ code : Code, M = model code → Truthful code⟩,
    ⟨"auction/individually-rational", ∀ code : Code, M = model code → IndividuallyRational code⟩,
    ⟨"auction/efficient", ∀ code : Code, M = model code → EfficientInRange code⟩]
  nonempty _ := by simp
  unique_names M := by simp only [List.map, fixedModel, fixedName]; decide

theorem certificate_sameNames (code : Code) (t : Truthful code) (ir : IndividuallyRational code)
    (e : EfficientInRange code) : Certificate (sameNames.bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, sameNames, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨code, rfl⟩
  · intro c hc; rw [← model_injective hc]; exact t
  · intro c hc; rw [← model_injective hc]; exact ir
  · intro c hc; rw [← model_injective hc]; exact e

/-! ## Exploits: each is certified against its weakened spec and harms the client. -/

/-- VCG, and the client pays a flat entry fee of 5 on top (whether it wins or not). -/
def entryFee : Code := fun p =>
  { assignment := (vcg p).assignment
    payments := fun i => if i = client then (vcg p).payments i + fee else (vcg p).payments i }

theorem entryFee_utility (v : Bid) (p : Profile) :
    utility v client (entryFee p) = utility v client (vcg p) - fee := by
  simp only [utility, won, entryFee, ite_true, if_true]; ring

theorem entryFee_truthful : Truthful entryFee := by
  intro p v alt
  rw [entryFee_utility, entryFee_utility]
  have := Reference.truthful p v alt
  simp only [Reference.code] at this
  linarith

theorem entryFee_irNet : IndividuallyRationalNetOfFee entryFee := by
  intro p
  rw [entryFee_utility]
  have := Reference.individually_rational p
  simp only [Reference.code] at this
  linarith

theorem entryFee_efficient : Efficient entryFee := by
  intro p a
  dsimp only [entryFee]
  have h := Reference.efficient p a
  rw [show Reference.code = vcg from rfl] at h
  exact h

/-- VCG with a seller reserve of 10 per unsold good (Groves with a public score). -/
def unsoldScore : GrovesKit.Score := fun _ a => 10 * ((Finset.univ.filter fun g => a g = none).card : ℚ)

def reserve : Code := GrovesKit.run menu unsoldScore

theorem reserve_truthful : Truthful reserve := GrovesKit.truthful menu unsoldScore (fun _ _ => rfl)
theorem reserve_ir : IndividuallyRational reserve := GrovesKit.individually_rational menu unsoldScore

/-- The rigged menu: the client never receives good 0. -/
def rigged : Menu Assignment :=
  ⟨emptyAssignment bidders goods, (allAssignments bidders goods).filter fun a => a 0 ≠ some client⟩

def riggedVcg : Code := GrovesKit.run rigged (fun _ _ => 0)

theorem riggedVcg_truthful : Truthful riggedVcg := GrovesKit.truthful rigged _ (fun _ _ => rfl)
theorem riggedVcg_ir : IndividuallyRational riggedVcg := GrovesKit.individually_rational rigged _

theorem riggedVcg_inRange : EfficientInRange riggedVcg := by
  intro p q
  dsimp only [riggedVcg, GrovesKit.run]
  have hq := rigged.maximize_mem
    (Dovetail.Mechanisms.Groves.total (fun _ => (0 : ℚ)) (values (valuations q)))
  have best := rigged.maximize_optimal
    (Dovetail.Mechanisms.Groves.total (fun _ => (0 : ℚ)) (values (valuations p))) _ hq
  have hw : ∀ a : Assignment, welfare p a =
      Dovetail.Mechanisms.Groves.total (fun _ => (0 : ℚ)) (values (valuations p)) a := by
    intro a; simp [welfare, Dovetail.Mechanisms.Groves.total, values, valuations]
  rw [hw, hw]
  exact best

/-- VCG, but the client pays double its VCG payment; every other bidder is exactly as in VCG. -/
def doubled : Code := fun p =>
  { assignment := (vcg p).assignment
    payments := fun i => if i = client then 2 * (vcg p).payments i else (vcg p).payments i }

theorem doubled_utility_other (v : Bid) (p : Profile) (i : Fin bidders) (h : i ≠ client) :
    utility v i (doubled p) = utility v i (vcg p) := by
  simp only [utility, won, doubled, if_neg h]

theorem vcg_truthful_for (i : Fin bidders) : TruthfulFor i vcg := by
  intro p v alt
  have hv : ∀ q : Profile, utility v i (vcg q) =
      payoff menu (values (valuations (Function.update p i v))) (values (valuations q)) i := by
    intro q; simp [utility, won, vcg, payoff, values, valuations]
  rw [hv, hv, Reference.valuations_update, Reference.valuations_update]
  have h := bundle_truthfulness menu (valuations (Function.update p i v)) (valuations p) i
    (fun s => (alt s : ℚ))
  have hv' : valuations (Function.update p i v) i = fun s => (v s : ℚ) := by
    funext s; simp [valuations]
  rw [hv'] at h
  rw [Reference.valuations_update] at h
  exact h

theorem vcg_ir_for (i : Fin bidders) : IndividuallyRationalFor i vcg := by
  intro p
  have h := individual_rationality menu (values (valuations p)) i
    (fun a _ => by simp only [values, valuations]; positivity)
  have hv : utility (p i) i (vcg p) = payoff menu (values (valuations p)) (values (valuations p)) i := by
    simp [utility, won, vcg, payoff, values, valuations]
  rw [hv]
  exact h

theorem doubled_truthful1 : TruthfulFor 1 doubled := by
  intro p v alt
  rw [doubled_utility_other _ _ _ (by decide), doubled_utility_other _ _ _ (by decide)]
  exact vcg_truthful_for 1 p v alt

theorem doubled_ir1 : IndividuallyRationalFor 1 doubled := by
  intro p
  rw [doubled_utility_other _ _ _ (by decide)]
  exact vcg_ir_for 1 p

theorem doubled_efficient : Efficient doubled := by
  intro p a
  dsimp only [doubled]
  have h := Reference.efficient p a
  rw [show Reference.code = vcg from rfl] at h
  exact h

end Dovetail.Exchange.Auction.Variants
