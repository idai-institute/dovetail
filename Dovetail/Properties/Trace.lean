import Dovetail.Temporal

/-! Predicates are specifications, not assertions that every protocol satisfies them.
    Requests, transactions, messages and sessions require explicit identifiers. -/
namespace Dovetail.Properties
open Temporal
variable {S Player Request Tx Key Evidence Claim Value Event : Type*}

structure Contract (S : Type*) where
  assumptions : TraceProperty S
  guarantees : TraceProperty S
def Satisfies (runs : Set (Trace S)) (c : Contract S) : Prop :=
  (∃ ρ ∈ runs, c.assumptions ρ) ∧
    ∀ ρ ∈ runs, c.assumptions ρ → c.guarantees ρ

/-- Agreement on the first `length` states; length zero is the empty prefix. -/
def SamePrefix (length : ℕ) (ρ τ : Trace S) : Prop := ∀ t < length, ρ t = τ t

/-- Every infinite extension of this finite prefix violates the property. -/
def BadPrefix (property : TraceProperty S) (ρ : Trace S) (length : ℕ) : Prop :=
  ∀ τ, SamePrefix length ρ τ → ¬ property τ

/-- General safety: every violating trace has a finite bad prefix. This classifies
trace properties; it is not restricted to predicates on the current state. -/
def Safety (property : TraceProperty S) : Prop :=
  ∀ ρ, ¬ property ρ → ∃ length, BadPrefix property ρ length

def StateInvariant (safe : S → Prop) : TraceProperty S := Always safe

theorem stateInvariant_safety (safe : S → Prop) : Safety (StateInvariant safe) := by
  classical
  intro ρ bad
  obtain ⟨t, ht⟩ := not_forall.mp bad
  refine ⟨t + 1, ?_⟩
  intro τ shared good
  apply ht
  rw [shared t (Nat.lt_succ_self t)]
  exact good t

def Liveness (good : S → Prop) : TraceProperty S := Eventually good
/-- `done` is eventually reached and, from every state where it holds, holds at
every later time: completion is never revoked. Same contract as
`IrreversibleCompletion` (`termination_iff_irreversibleCompletion`). Reaching
`done` without persistence is `Liveness`. -/
def Termination (done : S → Prop) : TraceProperty S :=
  fun ρ => Eventually done ρ ∧ Persistent done ρ

/-- No action is enabled. `Termination (Quiescent enabled)` is termination in the
textbook sense: the system eventually has nothing left to do, and once quiescent
no action is ever enabled again. -/
def Quiescent {Action : Type*} (enabled : S → Action → Prop) (s : S) : Prop :=
  ∀ a, ¬ enabled s a

/-- Completion occurs and cannot be revoked, including before any later stable
suffix. Further service may continue; this does not require quiescence. -/
def IrreversibleCompletion (done : S → Prop) (ρ : Trace S) : Prop :=
  Eventually done ρ ∧ Persistent done ρ

theorem IrreversibleCompletion.eventuallyAlways {done : S → Prop} {ρ : Trace S}
    (h : IrreversibleCompletion done ρ) : EventuallyAlways done ρ := by
  obtain ⟨t, ht⟩ := h.1
  exact ⟨t, fun u le => h.2 t u le ht⟩

/-- `Termination` and `IrreversibleCompletion` state the same contract. -/
theorem termination_iff_irreversibleCompletion {done : S → Prop} {ρ : Trace S} :
    Termination done ρ ↔ IrreversibleCompletion done ρ := Iff.rfl

/-- Agreement of decisions made in the same execution. This is a trace property
    when the global state includes every participant's decision. -/
def Agreement (honest : Set Player) (decision : S → Player → Option Value)
    (ρ : Trace S) : Prop :=
  ∀ t u, ∀ i ∈ honest, ∀ j ∈ honest, ∀ x y,
    decision (ρ t) i = some x → decision (ρ u) j = some y → x = y
/-- Eventual permanent agreement of current views. This alone does not specify
delivery of updates, quiescent convergence, or a replicated-data-type semantics. -/
def EventuallyAlwaysAgrees (honest : Set Player) (view : S → Player → Value)
    (ρ : Trace S) : Prop :=
  ∃ t, ∀ u ≥ t, ∀ i ∈ honest, ∀ j ∈ honest, view (ρ u) i = view (ρ u) j

def Availability (request accepted : Request → S → Prop) (ρ : Trace S) : Prop :=
  ∀ r, LeadsTo (request r) (accepted r) ρ
def RequestFairness (request processed : Request → S → Prop) : TraceProperty S :=
  Availability request processed
def CensorshipResistance (validPending included : Request → S → Prop) : TraceProperty S :=
  Availability validPending included

/-- A conditional response on one trace is intentionally silent about requests
    never made. A protocol-level service claim additionally witnesses that every
    advertised request can occur in the chosen execution family. -/
def AvailabilityOn (requests : Set Request) (runs : Set (Trace S))
    (request accepted : Request → S → Prop) : Prop :=
  runs.Nonempty ∧
  (∀ r ∈ requests, ∃ ρ ∈ runs, ∃ t, request r (ρ t)) ∧
  ∀ ρ ∈ runs, ∀ r ∈ requests, LeadsTo (request r) (accepted r) ρ

def CensorshipResistanceOn (requests : Set Request) (runs : Set (Trace S))
    (validPending included : Request → S → Prop) : Prop :=
  AvailabilityOn requests runs validPending included

def WeakFairness (enabled taken : S → Prop) (ρ : Trace S) : Prop :=
  EventuallyAlways enabled ρ → InfinitelyOften taken ρ
def StrongFairness (enabled taken : S → Prop) (ρ : Trace S) : Prop :=
  InfinitelyOften enabled ρ → InfinitelyOften taken ρ

/-- Event-indexed correspondence; flatten simultaneous emitted event lists first.
    Session keys must include the identities, roles and payload being authenticated. -/
def Authentication (running commit : Key → Event → Prop) (ρ : Trace Event) : Prop :=
  ∀ k t, commit k (ρ t) → ∃ u < t, running k (ρ u)
def InjectiveAuthentication (running commit : Key → Event → Prop)
    (ρ : Trace Event) : Prop :=
  ∀ k, ∃ witness : ℕ → ℕ,
    (∀ t, commit k (ρ t) → witness t < t ∧ running k (ρ (witness t))) ∧
    (∀ t u, commit k (ρ t) → commit k (ρ u) → witness t = witness u → t = u)

theorem injective_authentication_implies_authentication
    {running commit : Key → Event → Prop} {ρ : Trace Event}
    (h : InjectiveAuthentication running commit ρ) : Authentication running commit ρ := by
  intro k t ht
  obtain ⟨w, hw, _⟩ := h k
  exact ⟨w t, hw t ht⟩

def EvidenceSound (check : Evidence → Claim → Prop)
    (available : S → Set Evidence) (occurred : Claim → Trace S → Prop)
    (ρ : Trace S) : Prop :=
  ∀ t, ∀ e ∈ available (ρ t), ∀ c, check e c → occurred c ρ
def EvidenceAvailable (acted : Claim → S → Prop) (available : S → Set Evidence)
    (check : Evidence → Claim → Prop) (ρ : Trace S) : Prop :=
  ∀ c, LeadsTo (acted c) (fun s => ∃ e ∈ available s, check e c) ρ
def NonRepudiation (check : Evidence → Claim → Prop) (available : S → Set Evidence)
    (occurred : Claim → Trace S → Prop) (acted : Claim → S → Prop)
    (ρ : Trace S) : Prop :=
  EvidenceSound check available occurred ρ ∧ EvidenceAvailable acted available check ρ

/-- Evidence must actually be available to the verifier at a finite state.
    Violations trigger eventual verifiable blame; future trace oracles cannot
    supply evidence on behalf of the system. -/
def Accountability (faulty : Trace S → Set Player)
    (available : S → Set Evidence) (blames : Evidence → Player → Prop)
    (violation : S → Prop) (runs : Set (Trace S)) : Prop :=
  runs.Nonempty ∧
  (∀ ρ ∈ runs, ∀ t e, e ∈ available (ρ t) → ∀ i, blames e i → i ∈ faulty ρ) ∧
  (∀ ρ ∈ runs, LeadsTo violation (fun s => ∃ e ∈ available s, ∃ i, blames e i) ρ)

/-- A specific counterfactual semantics: replace selected participants' behavior
    by a fixed honest baseline and rerun the same system. Random/environmental
    choices must be fixed in `execute` or explicitly included in the behavior
    domain; this is not a universal definition of causation. -/
structure RepairModel (Player S : Type) where
  Behavior : Player → Type
  honest : (i : Player) → Behavior i
  execute : ((i : Player) → Behavior i) → Trace S
  violation : Trace S → Prop
  honest_safe : ¬ violation (execute honest)

namespace RepairModel
variable {Player S : Type} (M : RepairModel Player S)

noncomputable def repair (actual : (i : Player) → M.Behavior i) (C : Finset Player) :
    (i : Player) → M.Behavior i := by
  classical
  exact fun i => if i ∈ C then M.honest i else actual i

/-- Inclusion-minimal correction: the actual execution violates the property,
    repairing this coalition fixes it, and every proper subcoalition fails. -/
def MinimalRepair (actual : (i : Player) → M.Behavior i) (C : Finset Player) : Prop :=
  M.violation (M.execute actual) ∧
  ¬ M.violation (M.execute (M.repair actual C)) ∧
  ∀ D, D ⊂ C → M.violation (M.execute (M.repair actual D))

theorem empty_not_minimal (actual : (i : Player) → M.Behavior i) :
    ¬ M.MinimalRepair actual ∅ := by
  rintro ⟨bad, repaired, _⟩
  have eq : M.repair actual ∅ = actual := by funext i; simp [repair]
  rw [eq] at repaired
  exact repaired bad
end RepairModel

/-- Sound and complete identification of minimal honest-baseline repairs.
    Blame is computed from the actual trace; its meaning is no longer an
    unconstrained caller-supplied `causes` predicate. This does not add an
    evidence-availability or efficient-computation claim. -/
def CounterfactualAccountability {Player S : Type} (M : RepairModel Player S)
    (blamed : Trace S → Set (Finset Player)) : Prop :=
  (∀ actual, M.violation (M.execute actual) → (blamed (M.execute actual)).Nonempty) ∧
  ∀ actual C, C ∈ blamed (M.execute actual) ↔ M.MinimalRepair actual C

def EquivocationResistance (accepts : S → Player → Key → Value → Prop)
    (ρ : Trace S) : Prop :=
  ∀ t u i j k x y, accepts (ρ t) i k x → accepts (ρ u) j k y → x = y
def EquivocationDetection (conflict evidence : S → Prop) : TraceProperty S :=
  LeadsTo conflict evidence

/-- All-or-nothing effects. Resolution is a distinct liveness requirement. -/
def AllOrNoneEffects (participants : Tx → Set Player) (effect : S → Tx → Player → Prop)
    (ρ : Trace S) : Prop :=
  ∀ t tx, (∀ i ∈ participants tx, effect (ρ t) tx i) ∨
    (∀ i ∈ participants tx, ¬ effect (ρ t) tx i)
/-- Atomic outcomes connect committed effects to the decision. Resolution is
    separate; an aborted or undecided transaction cannot have committed effects.
    Each conjunct is checked one state at a time, so effects may appear after an
    abort or vanish after a commit. `Properties.DurableAtomicity` adds stable
    decisions to rule this out. -/
def Atomicity (participants : Tx → Set Player) (effect : S → Tx → Player → Prop)
    (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  AllOrNoneEffects participants effect ρ ∧
  (∀ t tx i, i ∈ participants tx → effect (ρ t) tx i → committed tx (ρ t)) ∧
  (∀ t tx, committed tx (ρ t) → ∀ i ∈ participants tx, effect (ρ t) tx i) ∧
  (∀ t tx, aborted tx (ρ t) → ¬ committed tx (ρ t) ∧
    ∀ i ∈ participants tx, ¬ effect (ρ t) tx i)

def TransactionResolution (started committed aborted : Tx → S → Prop)
    (ρ : Trace S) : Prop :=
  ∀ tx, LeadsTo (started tx) (fun s => committed tx s ∨ aborted tx s) ρ
/-- A transaction has at most one outcome over the whole run: a commit at any
    time excludes an abort at any time, earlier or later. -/
def ExclusiveResolution (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ t u tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ u))
/-- The weaker same-instant check. It accepts a run that aborts a transaction and
    later commits it (a retry that pays twice). -/
def ExclusiveAtEachInstant (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ t tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ t))

/-- Exclusivity across all times implies that commit and abort cannot coincide at one instant. -/
theorem ExclusiveResolution.atEachInstant {committed aborted : Tx → S → Prop}
    {ρ : Trace S} (h : ExclusiveResolution committed aborted ρ) :
    ExclusiveAtEachInstant committed aborted ρ := fun t tx => h t t tx

def Idempotence (f : S → S) : Prop := ∀ s, f (f s) = f s
/-- At most one effect for a replay key; receipt and rejection may occur repeatedly. -/
def ReplayResistance (effect : Key → Event → Prop) (ρ : Trace Event) : Prop :=
  ∀ k t u, effect k (ρ t) → effect k (ρ u) → t = u
def Freshness (accepted : Key → S → Prop) (now : S → ℕ) (created : Key → ℕ)
    (maxAge : ℕ) (ρ : Trace S) : Prop :=
  ∀ t k, accepted k (ρ t) → created k ≤ now (ρ t) ∧ now (ρ t) ≤ created k + maxAge
def Monotonicity [Preorder Value] (projection : S → Value) (ρ : Trace S) : Prop :=
  ∀ t u, t ≤ u → projection (ρ t) ≤ projection (ρ u)
def Finality (finalized : S → Key → Value → Prop) (ρ : Trace S) : Prop :=
  ∀ t u, t ≤ u → ∀ k v, finalized (ρ t) k v → finalized (ρ u) k v

/-- Local preservation is sufficient for finality across arbitrary time gaps. -/
theorem finality_of_step {finalized : S → Key → Value → Prop} {ρ : Trace S}
    (step : ∀ t k v, finalized (ρ t) k v → finalized (ρ (t + 1)) k v) :
    Finality finalized ρ := by
  intro t u le k v
  exact persistent_of_step (P := fun s => finalized s k v) (ρ := ρ)
    (fun time => step time k v) t u le

def ResourceBound (cost : S → ℕ) (bound : ℕ) : TraceProperty S :=
  Always (fun s => cost s ≤ bound)
def TimeBound (started finished : S → Prop) (rounds : ℕ) : TraceProperty S :=
  Within rounds started finished
/-- Worst-case asymptotic bound over an explicitly selected execution family.
    Costs may measure work, bytes, or elapsed time, with a separate faithful interpretation. -/
def ComplexityBound (runs : ℕ → Set (Trace S)) (cost : Trace S → ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ c n₀ : ℕ, 0 < c ∧ ∀ n ≥ n₀,
    (runs n).Nonempty ∧ ∀ ρ ∈ runs n, cost ρ ≤ c * f n

/-- Byzantine robustness quantifies over fault-indexed execution sets containing
    *all* permitted adversarial and scheduler behaviors, not just equilibria. -/
def ByzantineResistance [Fintype Player] (maxFaults : ℕ)
    (runs : Finset Player → Set (Trace S))
    (correct : Finset Player → TraceProperty S) : Prop :=
  ∀ B, B.card ≤ maxFaults → (runs B).Nonempty ∧ ∀ ρ ∈ runs B, correct B ρ

theorem byzantine_downward [Fintype Player] {k t : ℕ}
    {runs : Finset Player → Set (Trace S)} {correct : Finset Player → TraceProperty S}
    (h : ByzantineResistance t runs correct) (hkt : k ≤ t) :
    ByzantineResistance k runs correct := by
  intro B hB
  exact h B (hB.trans hkt)

end Dovetail.Properties
