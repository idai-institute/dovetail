import Dovetail.Protocol.Language

/-! A small service with typed replies and a persistent, enforced quota.
    Check with: lake env lean docs/examples/Quota.lean -/
noncomputable section
namespace Dovetail.Documentation.Quota
open Dovetail.Protocol

-- ANCHOR: interface
inductive Request where
  | claim
  | remaining

abbrev api : Interface where
  Call := Request
  Reply
    | .claim => Bool
    | .remaining => Nat
-- END: interface

-- ANCHOR: service
abbrev service : Service api where
  State := Nat
  initial := PMF.pure 2
  invoke
    | .claim, 0 => PMF.pure (0, false)
    | .claim, n + 1 => PMF.pure (n, true)
    | .remaining, n => PMF.pure (n, n)
-- END: service

-- ANCHOR: client
def client : Program api Nat :=
  .call .claim fun _ =>
  .call .claim fun _ =>
  .call .remaining fun n => .pure n

theorem client_result : client.run service = PMF.pure (0, 0) := by
  simp only [Program.run, Program.eval, client, service, PMF.pure_bind]
-- END: client

-- ANCHOR: enforcement
theorem exhausted : service.invoke .claim 0 = PMF.pure (0, false) := rfl

theorem quota_never_increases (p : Program api Nat) (s : Nat) :
    ∀ out ∈ (p.eval service s).support, out.1 ≤ s := by
  induction p generalizing s with
  | pure value =>
      intro out h
      have hout : out = (s, value) := by simpa [Program.eval] using h
      simp [hout]
  | call request next ih =>
      cases request with
      | claim =>
          cases s with
          | zero => simpa [Program.eval, service] using ih false 0
          | succ s =>
              intro out h
              have bound := ih true s out (by simpa [Program.eval, service] using h)
              exact bound.trans (Nat.le_succ s)
      | remaining => simpa [Program.eval, service] using ih s s
  | sample count law next ih =>
      intro out h
      obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih x s out hx
-- END: enforcement

#print axioms client_result
#print axioms quota_never_increases
end Dovetail.Documentation.Quota
