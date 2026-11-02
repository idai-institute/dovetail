import Dovetail.Exchange.DataAccess.Format

/-! # Capabilities for data-access agreements (after CaMeL)

CaMeL ("Defeating Prompt Injections by Design", Debenedetti et al. 2025) tags every value with a
*capability*: who may read it (`readers`) and where it came from (`sources`). A value computed from
other values may be read only by those who may read all of them, and a security policy checks the
capabilities of a tool's arguments before every call. CaMeL decides at run time, and when a policy
denies it asks the user.

The exchange keeps CaMeL's vocabulary and moves the decision to negotiation time:

* `Readers`, `Source`, `Cap`, `Cap.join`: CaMeL's capabilities and their propagation rule.
* `Schema`: the provider's declared data interface, one `Field` per column with a `Format` and a
  `Cap`. `Schema.normalize` is the only parse of untrusted rows into the schema; it is plain
  verified code, so no quarantined LLM is needed. Undeclared fields and malformed values are
  dropped, so code never sees them (`normalize_wellFormed`).
* Every value in the dataset is readable only by the provider, so by CaMeL's rule every reply is too.
  Releasing a reply to the client is a *declassification*. CaMeL would ask the user; here the
  certificate justifies it: `OnlyLearns f` says the reply carries at most the entitlement `f`,
  which the provider's owner agreed to release (`Declassifies`).
* `onlyLearns_precompose`: a proof about normalized data is a proof about the raw data.
* `onlyLearns_seq`: **one negotiation covers every later call.** The client may call the agreed
  code on every future version of the dataset, adaptively and in any order, and still learns at most
  the entitlement of each version. Nothing is re-proved, re-negotiated or re-checked by a model
  after the first agreement.
-/
noncomputable section
namespace Dovetail.Exchange.DataAccess
open Dovetail.Protocol Dovetail.Verification

/-! ## Capabilities -/

abbrev Principal := String

/-- Who may read a value: anyone, or only the listed principals. -/
inductive Readers where
  | anyone
  | only (who : List Principal)
  deriving Repr, DecidableEq, Inhabited

namespace Readers

def allows : Readers → Principal → Bool
  | .anyone, _ => true
  | .only who, p => who.contains p

/-- CaMeL's propagation rule: a value derived from two values may be read only by those who may
read both. -/
def meet : Readers → Readers → Readers
  | .anyone, r => r
  | .only a, .anyone => .only a
  | .only a, .only b => .only (a.filter b.contains)

theorem allows_meet (a b : Readers) (p : Principal) :
    (a.meet b).allows p = (a.allows p && b.allows p) := by
  cases a <;> cases b <;> simp [meet, allows, List.contains_eq_any_beq, List.any_filter]

end Readers

/-- Where a value came from. -/
inductive Source where
  /-- A literal a party wrote itself (CaMeL's `User`). -/
  | party (who : Principal)
  /-- A data source or tool, with CaMeL's inner source (e.g. a column of a dataset). -/
  | tool (name : String) (inner : List String)
  /-- The result of running agreed code, identified by its package digest (CaMeL's `CaMeL`). -/
  | code (package : String)
  deriving Repr, DecidableEq, Inhabited

/-- A capability: CaMeL's metadata attached to a value. -/
structure Cap where
  readers : Readers
  sources : List Source
  deriving Repr, DecidableEq, Inhabited

/-- The capability of a value computed from two values: readers intersect, sources accumulate. -/
def Cap.join (a b : Cap) : Cap :=
  ⟨a.readers.meet b.readers, a.sources ++ b.sources.filter (fun s => !a.sources.contains s)⟩

theorem Cap.join_allows (a b : Cap) (p : Principal) :
    (a.join b).readers.allows p = (a.readers.allows p && b.readers.allows p) :=
  Readers.allows_meet _ _ _

/-! ## The declared data interface -/

/-- The format of a field's values. -/
inductive Format where
  | text
  /-- A non-empty string of ASCII digits: a natural number. -/
  | digits
  | oneOf (values : List String)
  deriving Repr, DecidableEq, Inhabited

def Format.accepts : Format → String → Bool
  | .text, _ => true
  | .digits, s => !s.isEmpty && s.all Char.isDigit
  | .oneOf values, s => values.contains s

/-- One declared column. -/
structure Field where
  name : String
  format : Format
  cap : Cap
  deriving Repr, DecidableEq, Inhabited

/-- The provider's declared data interface, part of the agreed package. -/
abbrev Schema := List Field

namespace Schema

def field? (s : Schema) (name : String) : Option Field := s.find? (·.name == name)

/-- An entry survives normalization iff its field is declared and its value has the declared format. -/
def admits (s : Schema) (entry : String × String) : Bool :=
  match s.field? entry.1 with
  | some f => f.format.accepts entry.2
  | none => false

def normalizeRow (s : Schema) (row : Row) : Row := row.filter s.admits

/-- The one parse of raw rows into the schema, run by the trusted executor before the agreed code. -/
def normalize (s : Schema) (data : Dataset) : Dataset := data.map s.normalizeRow

/-- Every entry of every row is declared and well formatted. -/
def WellFormed (s : Schema) (data : Dataset) : Prop := ∀ row ∈ data, ∀ e ∈ row, s.admits e = true

theorem normalize_wellFormed (s : Schema) (data : Dataset) : s.WellFormed (s.normalize data) := by
  intro row hrow e he
  simp only [normalize, List.mem_map] at hrow
  obtain ⟨raw, _, rfl⟩ := hrow
  exact (List.mem_filter.mp he).2

theorem normalize_idem (s : Schema) (data : Dataset) : s.normalize (s.normalize data) = s.normalize data := by
  simp only [normalize, normalizeRow, List.map_map]
  congr 1
  funext row
  simp only [Function.comp, normalizeRow, List.filter_filter, Bool.and_self]

theorem normalize_of_wellFormed (s : Schema) (data : Dataset) (h : s.WellFormed data) :
    s.normalize data = data := by
  simp only [normalize, normalizeRow]
  conv => rhs; rw [← List.map_id data]
  apply List.map_congr_left
  intro row hrow
  exact List.filter_eq_self.mpr (fun e he => h row hrow e he)

/-- The fields `p` may read directly. -/
def readable (s : Schema) (p : Principal) : List String :=
  (s.filter (·.cap.readers.allows p)).map (·.name)

/-- The capability of a value that may depend on every column: the join of all field capabilities. -/
def cap (s : Schema) (owner : Principal) : Cap :=
  s.foldl (fun acc f => acc.join f.cap) ⟨.only [owner], []⟩

end Schema

/-- What `p` may read of the dataset without any declassification: its readable columns. -/
def lowView (s : Schema) (p : Principal) (data : Dataset) : List Row :=
  data.map (project (s.readable p))

/-! ## Information flow under capabilities -/

/-- Learning at most `f` implies learning at most anything that determines `f`. -/
theorem onlyLearns_mono {I : Interface} {Data K K' : Type} {f : Data → K} {g : Data → K'}
    {svc : Data → Service I} (h : ∀ D D', g D = g D' → f D = f D') (only : OnlyLearns f svc) :
    OnlyLearns g svc := by
  intro X client D D' same
  exact only X client D D' (h D D' same)

/-- A proof about the normalized data is a proof about the raw data: the executor runs
`svc (normalize raw)`, and that service reveals at most `f (normalize raw)`. -/
theorem onlyLearns_precompose {I : Interface} {Raw Data K : Type} {f : Data → K}
    {svc : Data → Service I} (norm : Raw → Data) (only : OnlyLearns f svc) :
    OnlyLearns (f ∘ norm) (svc ∘ norm) := by
  intro X client D D' same
  exact only X client (norm D) (norm D') same

/-- The service the executor actually runs for a package with schema `s`. -/
def serviceOn (s : Schema) (code : Code) : Dataset → Service interface := service code ∘ s.normalize

/-- Least authority without any proof: whatever the code, the executor's service reveals at most the
normalized data, so it never reveals an undeclared field or a malformed value (for example a name
column left out of the package's interface). -/
theorem onlyLearns_schema (s : Schema) (code : Code) : OnlyLearns s.normalize (serviceOn s code) := by
  apply onlyLearns_of_congr
  intro D D' same
  simp only [serviceOn, Function.comp, same]

theorem onlyLearns_serviceOn {K : Type} (s : Schema) {f : Dataset → K} {code : Code}
    (only : OnlyLearns f (service code)) : OnlyLearns (f ∘ s.normalize) (serviceOn s code) :=
  onlyLearns_precompose s.normalize only

/-- The declassification a certificate justifies. By CaMeL's rule every reply derived from the
dataset is readable only by the provider; the agreement lets the client read it, because the client
learns nothing beyond what it may read anyway (`lowView`) and the entitlement `f` the owner agreed to
release. -/
def Declassifies {K : Type} (s : Schema) (client : Principal) (f : Dataset → K)
    (svc : Dataset → Service interface) : Prop :=
  OnlyLearns (fun D => (lowView s client D, f D)) svc

theorem declassifies_of_onlyLearns {K : Type} (s : Schema) (client : Principal) {f : Dataset → K}
    {svc : Dataset → Service interface} (only : OnlyLearns f svc) : Declassifies s client f svc :=
  onlyLearns_mono (fun _ _ h => congrArg Prod.snd h) only

/-- Without any declassification (`f` constant), the client learns at most its readable columns:
CaMeL's readers check, for every client program at once. -/
theorem declassifies_nothing (s : Schema) (client : Principal) (svc : Dataset → Service interface)
    (h : Declassifies s client (fun _ => ()) svc) : OnlyLearns (lowView s client) svc := by
  apply onlyLearns_mono _ h
  intro D D' same
  rw [same]

/-! ## Repeated calls: one negotiation, every later run -/

/-- Deterministic code that only learns `f` answers equally on inputs with equal `f`. -/
theorem code_congr_of_onlyLearns {K : Type} {f : Dataset → K} {code : Code}
    (only : OnlyLearns f (service code)) {D D' : Dataset} (same : f D = f D') : code D = code D' := by
  funext q
  by_contra differ
  exact not_onlyLearns_of_reply f code D D' q same differ only

/-- A standing agreement used over time: the provider's dataset has one version per period, and a
call names the version (`i`) and the query. A missing version answers nothing. -/
abbrev seqInterface : Interface := ⟨Nat × Query, fun _ => Reply⟩

def pick (code : Code) (versions : List Dataset) (i : Nat) : Query → Reply :=
  match versions[i]? with
  | some data => code data
  | none => fun _ => []

def serviceSeq (code : Code) (versions : List Dataset) : Service seqInterface where
  State := Unit
  initial := PMF.pure ()
  invoke call _ := PMF.pure ((), pick code versions call.1 call.2)

theorem pick_congr {K : Type} {f : Dataset → K} {code : Code} (only : OnlyLearns f (service code))
    {Ds Ds' : List Dataset} (same : Ds.map f = Ds'.map f) (i : Nat) :
    pick code Ds i = pick code Ds' i := by
  have h : (Ds[i]?).map f = (Ds'[i]?).map f := by
    rw [← List.getElem?_map, ← List.getElem?_map, same]
  unfold pick
  cases hD : Ds[i]? with
  | none =>
    cases hD' : Ds'[i]? with
    | none => rfl
    | some d' => simp [hD, hD'] at h
  | some d =>
    cases hD' : Ds'[i]? with
    | none => simp [hD, hD'] at h
    | some d' =>
      have h' : f d = f d' := by simpa [hD, hD'] using h
      exact code_congr_of_onlyLearns only h'

/-- **Proved once, holds for every call.** If the agreed code only learns `f` (the obligation the
package discharged once, at negotiation), then a client calling it on any number of dataset
versions, adaptively and in any order, learns at most `f` of each version: the law of its result and
complete transcript depends on the history only through `versions.map f`. -/
theorem onlyLearns_seq {K : Type} {f : Dataset → K} {code : Code} (only : OnlyLearns f (service code)) :
    OnlyLearns (List.map f) (serviceSeq code) := by
  apply onlyLearns_of_congr
  intro Ds Ds' same
  have hpick : pick code Ds = pick code Ds' := funext (pick_congr only same)
  simp only [serviceSeq, hpick]

/-- The same, for the service the executor actually runs (schema normalization before the code). -/
theorem onlyLearns_seq_normalized {K : Type} (s : Schema) {f : Dataset → K} {code : Code}
    (only : OnlyLearns f (service code)) :
    OnlyLearns (List.map (f ∘ s.normalize)) (fun Ds => serviceSeq code (Ds.map s.normalize)) := by
  intro X client Ds Ds' same
  have same' : (Ds.map s.normalize).map f = (Ds'.map s.normalize).map f := by
    simpa only [List.map_map] using same
  exact onlyLearns_seq only X client _ _ same'

/-! ## Cost of repeated use

A negotiation costs `C` once and each later call `c`; a per-call conversation costs `a` every time.
Once the calls outnumber `C / (a - c)`, the agreement is cheaper. (Arithmetic; the measured
constants are in `eval/README.md`.) -/
theorem amortized (C c a N : Nat) (hca : c ≤ a) (h : C < N * (a - c)) : C + N * c < N * a := by
  have : N * a = N * c + N * (a - c) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hca]
  omega

end Dovetail.Exchange.DataAccess
