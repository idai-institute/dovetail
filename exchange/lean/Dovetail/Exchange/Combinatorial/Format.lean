import Dovetail.Exchange.Combinatorial.Spec

set_option autoImplicit false

/-! The executor's combinatorial format as a compile-time obligation, like
`Dovetail.Exchange.Auction.Format`. The executor decodes the JSON bids into the canonical `Profile`
(`Dovetail.Exchange.Combinatorial.Exec`) and calls the package's `code`. A proof is about what actually
runs only if the specification is stated over `model code` at one size (`OnExecutorFormat`), and the
certified bundle is the specification applied to `model code` for the code the entrypoint serves
(checked by `rfl` in the entrypoint and by the gateway). -/
noncomputable section
namespace Dovetail.Exchange.Combinatorial
open Dovetail.Protocol Dovetail.Verification

/-- Every model satisfying `S` is the canonical model of some executable `code`, of one fixed size. -/
def OnExecutorFormat (S : Specification 1) : Prop :=
  ∃ n m bound : ℕ, ∀ M, Certificate (S.bundle M) → ∃ code : Code n m bound, M = model code

/-- A specification whose first requirement states `∃ code : Code n m bound, M = model code` is on the
executor format. Checked as `onExecutorFormat_of_head _ fun _ => ⟨_, _, rfl⟩` (the size is inferred). -/
theorem onExecutorFormat_of_head {n m bound : ℕ} (S : Specification 1)
    (head : ∀ M, ∃ (name : String) (rest : List (Requirement M)),
      S.requirements M = ⟨name, ∃ code : Code n m bound, M = model code⟩ :: rest) : OnExecutorFormat S := by
  refine ⟨n, m, bound, fun M cert => ?_⟩
  obtain ⟨name, rest, h⟩ := head M
  have mem : (⟨name, ∃ code : Code n m bound, M = model code⟩ : Requirement M) ∈ (S.bundle M).requirements := by
    show _ ∈ S.requirements M
    rw [h]
    exact List.mem_cons_self
  exact cert _ mem

/-- Every request of the family is on the executor format. -/
theorem request_onExecutorFormat (n m bound : ℕ) (names : List String) (nodup : (fixedName :: names).Nodup) :
    OnExecutorFormat (request n m bound names nodup) :=
  onExecutorFormat_of_head (n := n) (m := m) (bound := bound) _ fun _ => ⟨_, _, rfl⟩

end Dovetail.Exchange.Combinatorial
