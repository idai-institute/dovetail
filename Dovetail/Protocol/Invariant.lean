import Dovetail.Protocol.Cost

/-! Invariants for every adaptive randomized interaction tree, and typed finite
request scripts with an exact bridge to deterministic handlers and call meters. -/
noncomputable section
namespace Dovetail.Protocol
namespace Program
variable {I : Interface} {X : Type}

theorem eval_invariant (S : Service I) (P : S.State → Prop)
    (preserves : ∀ c s, P s → ∀ out ∈ (S.invoke c s).support, P out.1)
    (p : Program I X) (s : S.State) (initial : P s) :
    ∀ out ∈ (p.eval S s).support, P out.1 := by
  induction p generalizing s with
  | pure x =>
      intro out h
      have eq : out = (s, x) := by simpa [eval] using h
      simpa [eq] using initial
  | call c next ih =>
      intro out h
      obtain ⟨v, hv, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih v.2 v.1 (preserves c s initial v hv) out ho
  | sample count law next ih =>
      intro out h
      obtain ⟨v, _, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih v s initial out ho

theorem run_invariant (S : Service I) (P : S.State → Prop)
    (initial : ∀ s ∈ S.initial.support, P s)
    (preserves : ∀ c s, P s → ∀ out ∈ (S.invoke c s).support, P out.1)
    (p : Program I X) : ∀ out ∈ (p.run S).support, P out.1 := by
  intro out h
  obtain ⟨s, hs, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  exact eval_invariant S P preserves p s (initial s hs) out ho

/-- A script over a dependent reply interface, discarding each response. -/
def requests : List I.Call → Program I Unit
  | [] => .pure ()
  | c :: rest => .call c (fun _ => requests rest)
end Program

namespace Service
variable {I : Interface} {State : Type}

abbrev deterministic (initial : State) (handle : (c : I.Call) → State → State × I.Reply c) :
    Service I where
  State := State
  initial := PMF.pure initial
  invoke c s := PMF.pure (handle c s)
end Service

namespace Program
variable {I : Interface} {State : Type}

theorem eval_requests (initial : State) (handle : (c : I.Call) → State → State × I.Reply c)
    (cs : List I.Call) (s : State) :
    (requests cs).eval (Service.deterministic initial handle) s =
      PMF.pure (cs.foldl (fun s c => (handle c s).1) s, ()) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simpa [requests, eval, Service.deterministic] using ih (handle c s).1

theorem eval_requests_metered (initial : State)
    (handle : (c : I.Call) → State → State × I.Reply c)
    (cs : List I.Call) (s : State) (used : ℕ) :
    (requests cs).eval ((Service.deterministic initial handle).metered (fun _ _ _ => 1)) (s, used) =
      PMF.pure ((cs.foldl (fun s c => (handle c s).1) s, used + cs.length), ()) := by
  induction cs generalizing s used with
  | nil => simp [requests, eval]
  | cons c cs ih =>
      simpa [requests, eval, Service.metered, Service.deterministic, PMF.pure_map,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (handle c s).1 (used + 1)
end Program
end Dovetail.Protocol
