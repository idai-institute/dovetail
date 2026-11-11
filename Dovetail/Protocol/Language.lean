import Dovetail.Core

/-! A typed, shallow embedding for open protocol components. Programs cannot inspect
service state: they receive only replies to explicit calls. Lean supplies the authoring
language; this module supplies its probabilistic operational meaning. -/
noncomputable section
namespace Dovetail.Protocol

structure Interface where
  Call : Type
  Reply : Call → Type

/-- The service is the substrate, including its rejection, crash and fault behavior.
    A request type describes syntax, not authorization: checks belong in `invoke`. -/
structure Service (I : Interface) where
  State : Type
  initial : PMF State
  invoke : (c : I.Call) → State → PMF (State × I.Reply c)

/-- A terminating interaction tree with typed continuations and finite-support sampling.
    Replies can have infinite domains, so termination alone gives no uniform call bound.
    A protocol can use arbitrary local Lean data in its continuations. Repeated trees
    or the controller interface represent unbounded operation. -/
inductive Program (I : Interface) (Result : Type) where
  | pure (value : Result)
  | call (request : I.Call) (next : I.Reply request → Program I Result)
  | sample (count : ℕ) (law : PMF (Fin count)) (next : Fin count → Program I Result)

namespace Program
variable {I J : Interface} {X Y : Type}

def bind (p : Program I X) (k : X → Program I Y) : Program I Y :=
  match p with
  | .pure x => k x
  | .call c next => .call c (fun r => bind (next r) k)
  | .sample n law next => .sample n law (fun x => bind (next x) k)

/-- Evaluate against actual service state, retaining that state across every call. -/
def eval (S : Service I) (p : Program I X) (s : S.State) : PMF (S.State × X) :=
  match p with
  | .pure x => PMF.pure (s, x)
  | .call c next => (S.invoke c s).bind fun out => eval S (next out.2) out.1
  | .sample _ law next => law.bind fun x => eval S (next x) s

def run (S : Service I) (p : Program I X) : PMF (S.State × X) :=
  S.initial.bind (eval S p)

/-- Link calls to an implementation program over a lower-level interface. -/
def link (p : Program I X) (implement : (c : I.Call) → Program J (I.Reply c)) : Program J X :=
  match p with
  | .pure x => .pure x
  | .call c next => (implement c).bind (fun r => link (next r) implement)
  | .sample n law next => .sample n law (fun x => link (next x) implement)

theorem eval_bind (S : Service I) (p : Program I X) (k : X → Program I Y) (s : S.State) :
    eval S (p.bind k) s = (eval S p s).bind (fun out => eval S (k out.2) out.1) := by
  induction p generalizing s with
  | pure x => simp [bind, eval]
  | call c next ih => simp only [bind, eval, PMF.bind_bind]; congr 1; funext out; exact ih _ _
  | sample n law next ih => simp only [bind, eval, PMF.bind_bind]; congr 1; funext x; exact ih _ _

/-- An implemented service has the *same* state and initial law as its lower layer. -/
abbrev implemented (S : Service J) (code : (c : I.Call) → Program J (I.Reply c)) : Service I where
  State := S.State
  initial := S.initial
  invoke c := eval S (code c)

/-- Open composition preserves the full state/result distribution, for every client
    program. No assumption that clients follow a recommended implementation is needed. -/
theorem eval_link (S : Service J) (p : Program I X)
    (code : (c : I.Call) → Program J (I.Reply c)) (s : S.State) :
    eval S (p.link code) s = eval (implemented S code) p s := by
  induction p generalizing s with
  | pure x => rfl
  | call c next ih =>
    simp only [link, eval_bind, eval, implemented]
    congr 1; funext out; exact ih _ _
  | sample n law next ih =>
    simp only [link, eval]
    congr 1; funext x; exact ih _ _

theorem run_link (S : Service J) (p : Program I X)
    (code : (c : I.Call) → Program J (I.Reply c)) :
    run S (p.link code) = run (implemented S code) p := by
  unfold run
  change S.initial.bind _ = S.initial.bind _
  congr 1
  funext s
  exact eval_link S p code s

/-- Hiding or releasing output is an explicit projection, never implicit erasure. -/
def observe (S : Service I) (p : Program I X) (view : S.State × X → Y) : PMF Y :=
  (p.run S).map view

theorem observe_link (S : Service J) (p : Program I X)
    (code : (c : I.Call) → Program J (I.Reply c)) (view : S.State × X → Y) :
    (run S (p.link code)).map view = (run (implemented S code) p).map view := by
  rw [run_link]
end Program

namespace Interface
/-- Disjoint ports preserve the request/reply types of both components. -/
abbrev sum (I J : Interface) : Interface where
  Call := I.Call ⊕ J.Call
  Reply c := match c with | .inl l => I.Reply l | .inr r => J.Reply r
end Interface

namespace Service
variable {I J : Interface}

/-- Interleaving calls over disjoint state; sharing requires an explicit service. -/
abbrev parallel (L : Service I) (R : Service J) : Service (I.sum J) where
  State := L.State × R.State
  initial := L.initial.bind fun l => R.initial.map fun r => (l, r)
  invoke c s := match c with
    | .inl c => (L.invoke c s.1).map fun out => ((out.1, s.2), out.2)
    | .inr c => (R.invoke c s.2).map fun out => ((s.1, out.1), out.2)

/-- Local invariant obligations compose for all interleavings and caller programs. -/
theorem parallel_preserves (L : Service I) (R : Service J)
    (left : L.State → Prop) (right : R.State → Prop)
    (hl : ∀ c s, left s → ∀ out ∈ (L.invoke c s).support, left out.1)
    (hr : ∀ c s, right s → ∀ out ∈ (R.invoke c s).support, right out.1)
    (c : (I.sum J).Call) (s : (L.parallel R).State) (hs : left s.1 ∧ right s.2) :
    ∀ out ∈ ((L.parallel R).invoke c s).support, left out.1.1 ∧ right out.1.2 := by
  cases c with
  | inl c =>
    intro out h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨hl c s.1 hs.1 v hv, hs.2⟩
  | inr c =>
    intro out h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨hs.1, hr c s.2 hs.2 v hv⟩
end Service
end Dovetail.Protocol
