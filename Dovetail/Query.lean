import Mathlib.Data.List.Basic

/-! Deterministic adaptive oracle-query programs. The tree is chosen before the
oracle: only `ask` can obtain an answer. The index bounds the number of queries,
not computation, communication bits, or the size of an answer. Branches may be
arbitrary mathematical functions; this is an information-query model. -/
namespace Dovetail.Query

inductive Program (Question Answer Output : Type) : ℕ → Type where
  | done {budget : ℕ} (output : Output) : Program Question Answer Output budget
  | ask {budget : ℕ} (question : Question)
      (next : Answer → Program Question Answer Output budget) :
      Program Question Answer Output (budget + 1)

namespace Program
variable {Q A O : Type} {budget : ℕ}

def run (oracle : Q → A) : {k : ℕ} → Program Q A O k → O
  | _, .done output => output
  | _, .ask question next => run oracle (next (oracle question))

def queries (oracle : Q → A) : {k : ℕ} → Program Q A O k → List Q
  | _, .done _ => []
  | _, .ask question next => question :: queries oracle (next (oracle question))

theorem queries_length_le (p : Program Q A O budget) (oracle : Q → A) :
    (p.queries oracle).length ≤ budget := by
  induction p with
  | done => simp [queries]
  | ask question next ih =>
    simpa only [queries, List.length_cons] using Nat.succ_le_succ (ih (oracle question))

/-- Agreement on the actual adaptive path preserves both the output and path.
No agreement is required at questions that the original run never asks. -/
theorem indistinguishable (p : Program Q A O budget) (f g : Q → A)
    (agree : ∀ q ∈ p.queries f, f q = g q) :
    p.run f = p.run g ∧ p.queries f = p.queries g := by
  induction p with
  | done => exact ⟨rfl, rfl⟩
  | ask question next ih =>
    have head : f question = g question := agree question (by simp [queries])
    have tail := ih (f question) (fun q h => agree q (by simp [queries, h]))
    simp only [run, queries, ← head]
    exact ⟨tail.1, congrArg (List.cons question) tail.2⟩

end Program
end Dovetail.Query
