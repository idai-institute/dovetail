import Dovetail.Protocol.Verification
import Dovetail.Protocol.OpenRefinement
import Dovetail.Properties.Privacy
import Dovetail.Exchange.DataAccess.Basic

/-! Requester-owned data-access specifications: "the subject may learn only `f` of the
provider's private dataset, and can actually learn it".

* `OnlyLearns f svc`: for every terminating client program (adaptive, randomized,
  keeping arbitrary local data), the law of its result together with the complete
  ordered call/reply transcript (`Program.traced`) is equal on datasets with equal `f`
  (`Properties.PerfectPrivacy`). The service state, including the dataset, is hidden.
* `Delivers f svc`: some client program obtains `f D` with certainty (rules out
  constant or refusing services).
* `specification p : Verification.Specification 1` fixes the model shape (arena,
  context, substrate) and leaves only the deterministic answering `Code` to the
  candidate. An existential model equality, as in `FixedInterfaceRequest`, prevents a
  candidate from certifying an easier model.

One generic proof covers every `Params` instance, so catalog wrappers stay tiny. -/
noncomputable section
namespace Dovetail.Exchange.DataAccess
open Dovetail.Protocol Dovetail.Verification

/-! ## Generic information-flow vocabulary (any interface, any private input) -/

/-- What a client observes against `svc D`: its own result and the full transcript. -/
def view {I : Interface} {Data X : Type} (svc : Data → Service I) (client : Program I X)
    (D : Data) : PMF (X × List (Program.Exchange I)) :=
  (client.traced.run (svc D)).map Prod.snd

/-- The subject learns at most `f`: every client's result-and-transcript law depends on
the private input only through `f`. -/
def OnlyLearns {I : Interface} {Data K : Type} (f : Data → K) (svc : Data → Service I) : Prop :=
  ∀ (X : Type) (client : Program I X),
    Properties.PerfectPrivacy (view svc client) (fun D D' => f D = f D')

/-- The subject can obtain `f D` exactly: one client program returns it with certainty. -/
def Delivers {I : Interface} {Data K : Type} (f : Data → K) (svc : Data → Service I) : Prop :=
  ∃ client : Program I K, ∀ D, (client.run (svc D)).map Prod.snd = PMF.pure (f D)

/-- The entitlement is informative: some two inputs differ in what may be learned. -/
def NonVacuous {Data K : Type} (f : Data → K) : Prop := ∃ D D', f D ≠ f D'

theorem pure_injective {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have h' := congrArg PMF.support h
  simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using h'

/-- Tracing never changes the client's result law. -/
theorem traced_result {I : Interface} {X : Type} (S : Service I) (p : Program I X) :
    (p.traced.run S).map (fun out => out.2.1) = (p.run S).map Prod.snd := by
  simp only [Program.run, PMF.map_bind]
  congr 1
  funext s
  rw [← Program.traced_erases S p s, PMF.map_comp]
  rfl

theorem view_result {I : Interface} {Data X : Type} (svc : Data → Service I)
    (client : Program I X) (D : Data) :
    (view svc client D).map Prod.fst = (client.run (svc D)).map Prod.snd := by
  rw [view, PMF.map_comp]
  exact traced_result (svc D) client

/-- Equal services on `f`-equivalent inputs give `OnlyLearns`. -/
theorem onlyLearns_of_congr {I : Interface} {Data K : Type} (f : Data → K)
    (svc : Data → Service I) (h : ∀ D D', f D = f D' → svc D = svc D') : OnlyLearns f svc := by
  intro X client D D' same
  have key : ∀ S S' : Service I, S = S' →
      (client.traced.run S).map Prod.snd = (client.traced.run S').map Prod.snd := by
    rintro S _ rfl
    rfl
  exact key _ _ (h D D' same)

/-- Together, the two requirements pin the information flow exactly: two inputs are
indistinguishable to every client iff they have the same entitlement. -/
theorem learns_exactly {I : Interface} {Data K : Type} {f : Data → K} {svc : Data → Service I}
    (only : OnlyLearns f svc) (delivers : Delivers f svc) (D D' : Data) :
    (∀ (X : Type) (client : Program I X), view svc client D = view svc client D') ↔ f D = f D' := by
  constructor
  · intro same
    obtain ⟨client, hc⟩ := delivers
    have h := congrArg (fun law => law.map Prod.fst) (same K client)
    simp only [view_result, hc] at h
    exact pure_injective h
  · intro same X client
    exact only X client D D' same

/-! ## The fixed data-access interface -/

/-- The subject sends a query (field names) and receives a reply (rows). -/
abbrev interface : Interface := ⟨Query, fun _ => Reply⟩

/-- The stateless service over the private dataset. Replies are the only channel. -/
def service (code : Code) (data : Dataset) : Service interface where
  State := Unit
  initial := PMF.pure ()
  invoke q _ := PMF.pure ((), code data q)

/-- Asking one query and returning its reply. -/
def ask (q : Query) : Program interface Reply := .call q .pure

theorem ask_run (code : Code) (data : Dataset) (q : Query) :
    ((ask q).run (service code data)).map Prod.snd = PMF.pure (code data q) := by
  simp [ask, Program.run, Program.eval, service, PMF.pure_bind, PMF.pure_map]

/-- Code whose replies depend on the dataset only through `f` reveals at most `f`. -/
theorem onlyLearns_of_factor {K : Type} (f : Dataset → K) (code : Code)
    (g : K → Query → Reply) (h : ∀ data q, code data q = g (f data) q) :
    OnlyLearns f (service code) := by
  apply onlyLearns_of_congr
  intro D D' same
  have : code D = code D' := by
    funext q
    rw [h D q, h D' q, same]
  simp only [service, this]

/-- If one query already returns `f`, the subject can obtain `f`. -/
theorem delivers_of_query (f : Dataset → Reply) (code : Code) (q : Query)
    (h : ∀ data, code data q = f data) : Delivers f (service code) :=
  ⟨ask q, fun data => by rw [ask_run, h]⟩

/-- A reply that differs on two inputs with the same entitlement is a leak. -/
theorem not_onlyLearns_of_reply {K : Type} (f : Dataset → K) (code : Code)
    (D D' : Dataset) (q : Query) (same : f D = f D') (differ : code D q ≠ code D' q) :
    ¬ OnlyLearns f (service code) := by
  intro only
  have h := congrArg (fun law => law.map Prod.fst) (only Reply (ask q) D D' same)
  simp only [view_result, ask_run] at h
  exact differ (pure_injective h)

/-- Unless the filter rejects every row, the entitlement is informative. -/
theorem visible_nonVacuous (p : Params) (h : p.filter ≠ .reject) : NonVacuous (visible p) := by
  obtain ⟨row, hrow⟩ : ∃ row : Row, p.filter.keep row = true := by
    cases hf : p.filter with
    | all => exact ⟨[], rfl⟩
    | reject => exact absurd hf h
    | eq field value => exact ⟨[(field, value)], by simp [RowFilter.keep, List.lookup]⟩
    | ne field value => exact ⟨[], by simp [RowFilter.keep, List.lookup]⟩
  refine ⟨[row], [], ?_⟩
  simp [visible, List.filter, hrow]

/-! ## The requester-fixed model -/

/-- Public log of the pipelined arena: the pending query and the answered pairs. -/
structure Log where
  pending : Query
  answered : List (Query × Reply)

/-- One provider role (index 0) whose private type is the dataset and whose strategy
answers the pending query; the environment is the subject, choosing queries from the
public log. A reply answers the query posed in the previous round. -/
def arena : Arena 1 where
  State := Log
  Event := Query × Reply
  Action _ := Reply
  EnvAction := Query
  PrivateType _ := Dataset
  View _ := Query
  EnvView := List (Query × Reply)
  initial _ := PMF.pure ⟨[], []⟩
  step s q a := PMF.pure (⟨q, s.answered ++ [(s.pending, a 0)]⟩, [(s.pending, a 0)])
  observe _ h := (History.current h).pending
  envObserve h := (History.current h).answered

/-- Any query strategy of the subject; no utilities (this is not an incentive claim). -/
def context : OperationalContext arena where
  prior := PMF.pure fun _ => []
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure [], Set.mem_univ _⟩
  horizon := 0
  utility _ _ _ := 0
  outside _ _ := 0
  integrable _ _ _ _ _ := by simp only [mul_zero]; exact summable_zero

def substrate : String :=
  "Data-access service: the provider's private dataset is the service parameter and is " ++
  "never part of public state; the subject interacts only through Query/Reply calls. " ++
  "Requirements quantify over every terminating client program of the open-service " ++
  "semantics (Program.traced), not just over runs of this arena."

def profile (code : Code) : arena.Profile := fun _ data q => PMF.pure (code data q)

/-- The candidate model: everything but the answering code is fixed by the requester. -/
def model (code : Code) : Model 1 := ⟨arena, context, profile code, substrate⟩

theorem model_injective {code code' : Code} (h : model code = model code') : code = code' := by
  have hp : profile code = profile code' := by
    simp only [model, Model.mk.injEq, heq_eq_eq, true_and] at h
    exact h.1
  funext data q
  exact pure_injective (congrFun (congrFun (congrFun hp 0) data) q)

/-! ## The requester specification -/

/-- The sealed request for parameters `p`. The first requirement pins the model to the
fixed shape; the other two speak about the candidate's actual service. -/
def specification (p : Params) : Specification 1 where
  requirements M :=
    [⟨"data-access/fixed-model", ∃ code : Code, M = model code⟩,
     ⟨"data-access/only-learns-visible",
       ∀ code : Code, M = model code → OnlyLearns (visible p) (service code)⟩,
     ⟨"data-access/delivers-visible",
       ∀ code : Code, M = model code → Delivers (visible p) (service code)⟩]
  nonempty _ := by simp
  unique_names _ := by simp

/-- How any candidate discharges the request: prove the two properties of its code. -/
theorem certificate_of (p : Params) (code : Code)
    (only : OnlyLearns (visible p) (service code))
    (delivers : Delivers (visible p) (service code)) :
    Certificate ((specification p).bundle (model code)) := by
  intro r hr
  simp only [Specification.bundle, specification, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨code, rfl⟩
  · intro c hc
    rw [← model_injective hc]
    exact only
  · intro c hc
    rw [← model_injective hc]
    exact delivers

/-- What a satisfied request guarantees about the model's actual code. -/
theorem guarantees (p : Params) (M : Model 1)
    (cert : ∀ r ∈ (specification p).requirements M, r.statement) :
    ∃ code : Code, M = model code ∧ OnlyLearns (visible p) (service code) ∧
      Delivers (visible p) (service code) := by
  have h1 := cert _ List.mem_cons_self
  have h2 := cert _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := cert _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨code, hM⟩ := h1
  exact ⟨code, hM, h2 code hM, h3 code hM⟩

end Dovetail.Exchange.DataAccess
