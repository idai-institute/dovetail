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
  ∀ ρ ∈ runs, c.assumptions ρ → c.guarantees ρ

def Safety (safe : S → Prop) : TraceProperty S := Always safe
def Liveness (good : S → Prop) : TraceProperty S := Eventually good
def Termination (done : S → Prop) : TraceProperty S := Eventually done

/-- Agreement of decisions made in the same execution. This is a trace property
    when the global state includes every participant's decision. -/
def Agreement (honest : Set Player) (decision : S → Player → Option Value)
    (ρ : Trace S) : Prop :=
  ∀ t, ∀ i ∈ honest, ∀ j ∈ honest, ∀ x y,
    decision (ρ t) i = some x → decision (ρ t) j = some y → x = y
def EventualConsistency (honest : Set Player) (view : S → Player → Value)
    (ρ : Trace S) : Prop :=
  ∃ t, ∀ u ≥ t, ∀ i ∈ honest, ∀ j ∈ honest, view (ρ u) i = view (ρ u) j

def Availability (request accepted : Request → S → Prop) (ρ : Trace S) : Prop :=
  ∀ r, LeadsTo (request r) (accepted r) ρ
def RequestFairness (request processed : Request → S → Prop) : TraceProperty S :=
  Availability request processed
def CensorshipResistance (validPending included : Request → S → Prop) : TraceProperty S :=
  Availability validPending included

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

/-- Basic accountability: no false blame, and a fault is identified after a violation.
    `blamed` must be derived from the verifier's actual evidence/observations. -/
def Accountability (faulty blamed : Trace S → Set Player)
    (violation : TraceProperty S) (runs : Set (Trace S)) : Prop :=
  (∀ ρ ∈ runs, blamed ρ ⊆ faulty ρ) ∧
  (∀ ρ ∈ runs, violation ρ → (blamed ρ).Nonempty)
/-- An interface for a chosen causal/counterfactual blame semantics, not a claim
    that ordinary trace soundness alone establishes causality. -/
def CounterfactualAccountability (blamed : Trace S → Set Player)
    (causes : Set (Trace S) → Trace S → Set Player → Prop)
    (runs : Set (Trace S)) : Prop := ∀ ρ ∈ runs, causes runs ρ (blamed ρ)

def EquivocationResistance (accepts : S → Player → Key → Value → Prop)
    (ρ : Trace S) : Prop :=
  ∀ t u i j k x y, accepts (ρ t) i k x → accepts (ρ u) j k y → x = y
def EquivocationDetection (conflict evidence : S → Prop) : TraceProperty S :=
  LeadsTo conflict evidence

/-- All-or-nothing effects. Resolution is a distinct liveness requirement. -/
def Atomicity (participants : Tx → Set Player) (effect : S → Tx → Player → Prop)
    (ρ : Trace S) : Prop :=
  ∀ t tx, (∀ i ∈ participants tx, effect (ρ t) tx i) ∨
    (∀ i ∈ participants tx, ¬ effect (ρ t) tx i)
def TransactionResolution (started committed aborted : Tx → S → Prop)
    (ρ : Trace S) : Prop :=
  ∀ tx, LeadsTo (started tx) (fun s => committed tx s ∨ aborted tx s) ρ
def ExclusiveResolution (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ t tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ t))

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

def ResourceBound (cost : S → ℕ) (bound : ℕ) : TraceProperty S :=
  Always (fun s => cost s ≤ bound)
def TimeBound (started finished : S → Prop) (rounds : ℕ) : TraceProperty S :=
  Within rounds started finished
/-- Worst-case asymptotic bound over an explicitly selected execution family.
    Costs may measure work, bytes, or elapsed time, with a separate faithful interpretation. -/
def ComplexityBound (runs : ℕ → Set (Trace S)) (cost : Trace S → ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ c n₀ : ℕ, 0 < c ∧ ∀ n ≥ n₀, ∀ ρ ∈ runs n, cost ρ ≤ c * f n

/-- Byzantine robustness quantifies over fault-indexed execution sets containing
    *all* permitted adversarial and scheduler behaviors, not just equilibria. -/
def ByzantineResistance [Fintype Player] (maxFaults : ℕ)
    (runs : Finset Player → Set (Trace S))
    (correct : Finset Player → TraceProperty S) : Prop :=
  ∀ B, B.card ≤ maxFaults → ∀ ρ ∈ runs B, correct B ρ

theorem byzantine_downward [Fintype Player] {k t : ℕ}
    {runs : Finset Player → Set (Trace S)} {correct : Finset Player → TraceProperty S}
    (h : ByzantineResistance t runs correct) (hkt : k ≤ t) :
    ByzantineResistance k runs correct := by
  intro B hB
  exact h B (hB.trans hkt)

end Dovetail.Properties
