import Dovetail.Mechanisms.Combinatorial.VCG

/-! Indivisible resource allocation with complementary bundle valuations.
Every item has at most one owner. Public feasibility restrictions may include
capacity, compatibility or reservation constraints. All assignments are generated
by executable recursion; completeness is proved for arbitrary instance sizes. -/
namespace Dovetail.Mechanisms.Combinatorial
open scoped BigOperators
open Optimization
variable {n m : ℕ}

abbrev Assignment (n m : ℕ) := Fin m → Option (Fin n)

def emptyAssignment (n m : ℕ) : Assignment n m := fun _ => none

def allAssignments (n : ℕ) : (m : ℕ) → List (Assignment n m)
  | 0 => [Fin.elim0]
  | m + 1 => (none :: (List.finRange n).map some).flatMap fun head =>
      (allAssignments n m).map (Fin.cons head)

theorem enumeration_complete (n m : ℕ) (a : Assignment n m) : a ∈ allAssignments n m := by
  induction m with
  | zero =>
    have eq : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [allAssignments, eq]
  | succ m ih =>
    simp only [allAssignments, List.mem_flatMap, List.mem_map]
    refine ⟨a 0, ?_, Fin.tail a, ih (Fin.tail a), ?_⟩
    · cases h : a 0 with
      | none => simp
      | some i => simp
    · exact Fin.cons_self_tail a

def bundle (a : Assignment n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun item => a item = some i)

theorem exclusive (a : Assignment n m) (i j : Fin n) (item : Fin m)
    (left : item ∈ bundle a i) (right : item ∈ bundle a j) : i = j := by
  have l : a item = some i := (Finset.mem_filter.mp left).2
  have r : a item = some j := (Finset.mem_filter.mp right).2
  exact Option.some.inj (l.symm.trans r)

def fullMenu (n m : ℕ) (allowed : Assignment n m → Bool) : Menu (Assignment n m) :=
  ⟨emptyAssignment n m, (allAssignments n m).filter allowed⟩

theorem fullMenu_complete (allowed : Assignment n m → Bool) (a : Assignment n m)
    (feasible : allowed a = true) : a ∈ (fullMenu n m allowed).candidates := by
  simp [Menu.candidates, fullMenu, feasible, enumeration_complete]

theorem fullMenu_sound (allowed : Assignment n m → Bool)
    (empty_ok : allowed (emptyAssignment n m) = true) (a : Assignment n m)
    (member : a ∈ (fullMenu n m allowed).candidates) : allowed a = true := by
  rcases List.mem_cons.mp member with rfl | h
  · exact empty_ok
  · exact (List.mem_filter.mp h).2

abbrev Valuation (m : ℕ) := Finset (Fin m) → ℚ

def values (v : Fin n → Valuation m) : Reports n (Assignment n m) := fun i a => v i (bundle a i)

/-- If the empty assignment is allowed, the allocation chosen from the full menu is allowed. -/
theorem allocation_feasible (allowed : Assignment n m → Bool)
    (empty_ok : allowed (emptyAssignment n m) = true) (v : Fin n → Valuation m) :
    allowed (allocate (fullMenu n m allowed) (values v)) = true :=
  fullMenu_sound allowed empty_ok _ (feasible _ _)

/-- The allocation chosen from the full menu maximises total value among all allowed assignments. -/
theorem allocation_efficient (allowed : Assignment n m → Bool) (v : Fin n → Valuation m)
    (a : Assignment n m) (ha : allowed a = true) :
    (∑ i, v i (bundle a i)) ≤ ∑ i, v i (bundle (allocate (fullMenu n m allowed) (values v)) i) :=
  efficient (fullMenu n m allowed) (values v) a (fullMenu_complete allowed a ha)

theorem values_update (v : Fin n → Valuation m) (i : Fin n) (report : Valuation m) :
    values (Function.update v i report) = Function.update (values v) i (fun a => report (bundle a i)) := by
  funext j a
  by_cases eq : j = i <;> simp [values, Function.update_apply, eq]

/-- Bidders can misreport the value of every bundle, including complementary
bundles. This is not restricted to changing a scalar bid for a fixed demand. -/
theorem bundle_truthfulness (M : Menu (Assignment n m)) (v r : Fin n → Valuation m)
    (i : Fin n) (alternative : Valuation m) :
    payoff M (values v) (values (Function.update r i alternative)) i ≤
      payoff M (values v) (values (Function.update r i (v i))) i := by
  rw [values_update, values_update]
  exact dominant_truthful M (values v) (values r) i _
end Dovetail.Mechanisms.Combinatorial
