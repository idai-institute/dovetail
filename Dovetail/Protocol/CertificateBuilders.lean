import Dovetail.Protocol.Verification

/-! Construct certificates without simplifying inside application propositions.
In particular, projections of long concrete executions need not be normalized just
to select the corresponding proof from a requirement list. -/
namespace Dovetail.Verification
variable {n : ℕ} {M : Model n}

theorem certify_nil : ∀ r ∈ ([] : List (Requirement M)), r.statement := by
  intro r member
  exact False.elim (List.not_mem_nil member)

theorem certify_cons {first : Requirement M} {rest : List (Requirement M)}
    (head : first.statement) (tail : ∀ r ∈ rest, r.statement) :
    ∀ r ∈ first :: rest, r.statement := by
  intro r member
  rcases List.mem_cons.mp member with equal | listed
  · subst r; exact head
  · exact tail r listed
end Dovetail.Verification
