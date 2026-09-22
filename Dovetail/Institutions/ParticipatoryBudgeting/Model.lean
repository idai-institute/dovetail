import Dovetail.Prelude
import Mathlib.Data.Finset.Powerset

/-! Fixed input and requirements for public-budget allocation. These predicates
are independent of the allocation algorithm. FJR follows Definition 10 of Peters,
Pierczynski and Skowron (NeurIPS 2021), specialized to integer additive scores. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators

abbrev Projects (m : ℕ) := Finset (Fin m)
abbrev Voters (n : ℕ) := Finset (Fin n)

structure Election (n m : ℕ) where
  budget : ℕ
  cost : Fin m → ℕ
  value : Fin n → Fin m → ℕ

namespace Election
variable {n m : ℕ} (E : Election n m)

def expense (T : Projects m) : ℕ := ∑ p ∈ T, E.cost p
def utility (i : Fin n) (T : Projects m) : ℕ := ∑ p ∈ T, E.value i p

def Feasible (W : Projects m) : Prop := E.expense W ≤ E.budget

/-- The original electorate size and treasury are retained at every algorithmic
round. Remaining voters do not acquire the shares of already represented voters. -/
def Cohesive (S : Voters n) (T : Projects m) (beta : ℕ) : Prop :=
  S.Nonempty ∧ n * E.expense T ≤ S.card * E.budget ∧
    ∀ i ∈ S, beta ≤ E.utility i T

def FJR (W : Projects m) : Prop :=
  ∀ S T beta, E.Cohesive S T beta → ∃ i ∈ S, beta ≤ E.utility i W

def Exhaustive (W : Projects m) : Prop :=
  ∀ p, p ∉ W → E.budget < E.expense (insert p W)

def Meets (W : Projects m) : Prop := E.Feasible W ∧ E.FJR W ∧ E.Exhaustive W

@[simp] theorem expense_empty : E.expense ∅ = 0 := by simp [expense]
@[simp] theorem utility_empty (i : Fin n) : E.utility i ∅ = 0 := by simp [utility]

theorem expense_mono {S T : Projects m} (h : S ⊆ T) : E.expense S ≤ E.expense T :=
  Finset.sum_le_sum_of_subset h

theorem utility_mono (i : Fin n) {S T : Projects m} (h : S ⊆ T) :
    E.utility i S ≤ E.utility i T := Finset.sum_le_sum_of_subset h

theorem expense_union (S T : Projects m) : E.expense (S ∪ T) ≤ E.expense S + E.expense T := by
  have h : E.expense (S ∪ T) + E.expense (S ∩ T) =
      E.expense S + E.expense T := Finset.sum_union_inter
  omega

theorem fjr_mono {S T : Projects m} (h : S ⊆ T) (fair : E.FJR S) : E.FJR T := by
  intro voters projects beta cohesive
  obtain ⟨i, member, bound⟩ := fair voters projects beta cohesive
  exact ⟨i, member, bound.trans (E.utility_mono i h)⟩

/-- A finite search bound, derived from the actual nonnegative scores. -/
def scoreBound : ℕ := ∑ i : Fin n, E.utility i Finset.univ

theorem utility_le_bound (i : Fin n) (T : Projects m) : E.utility i T ≤ E.scoreBound :=
  (E.utility_mono i (Finset.subset_univ T)).trans
    (Finset.single_le_sum (f := fun j => E.utility j Finset.univ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem cohesive_level_bound {S : Voters n} {T : Projects m} {beta : ℕ}
    (h : E.Cohesive S T beta) : beta ≤ E.scoreBound := by
  obtain ⟨i, hi⟩ := h.1
  exact (h.2.2 i hi).trans (E.utility_le_bound i T)

end Election
end Dovetail.Institutions.ParticipatoryBudgeting
