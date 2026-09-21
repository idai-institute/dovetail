import Dovetail.Mechanisms.Groves

/-! Executable finite optimization. The reference solver is exhaustive and has
an explicit, report-independent ordering. Theorems do not assume an optimization
oracle. Restricted menus support maximal-in-range mechanisms; restricting the
menu does not assert global optimality outside that menu. -/
namespace Dovetail.Optimization
variable {Outcome : Type}

structure Menu (Outcome : Type) where
  first : Outcome
  rest : List Outcome
  deriving Repr

namespace Menu

def candidates (M : Menu Outcome) : List Outcome := M.first :: M.rest

def scan (score : Outcome → ℚ) (best : Outcome) : List Outcome → Outcome
  | [] => best
  | a :: rest => scan score (if score best < score a then a else best) rest

def maximize (M : Menu Outcome) (score : Outcome → ℚ) : Outcome := scan score M.first M.rest

theorem scan_mem (score : Outcome → ℚ) (best : Outcome) (rest : List Outcome) :
    scan score best rest ∈ best :: rest := by
  induction rest generalizing best with
  | nil => simp [scan]
  | cons a rest ih =>
    simp only [scan]
    split
    · exact List.mem_cons_of_mem best (ih a)
    · rcases List.mem_cons.mp (ih best) with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem a h)

theorem scan_ge (score : Outcome → ℚ) (best : Outcome) (rest : List Outcome) :
    score best ≤ score (scan score best rest) := by
  induction rest generalizing best with
  | nil => exact le_refl _
  | cons a rest ih =>
    simp only [scan]
    split
    · exact le_trans (le_of_lt ‹_›) (ih a)
    · exact ih best

theorem scan_optimal (score : Outcome → ℚ) (best : Outcome) (rest : List Outcome)
    (a : Outcome) (member : a ∈ best :: rest) : score a ≤ score (scan score best rest) := by
  induction rest generalizing best with
  | nil =>
    have eq : a = best := by simpa using member
    simp [scan, eq]
  | cons b rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact scan_ge score a (b :: rest)
    · simp only [scan]
      by_cases h : score best < score b
      · simp only [if_pos h]; exact ih b member
      · simp only [if_neg h]
        rcases List.mem_cons.mp member with rfl | member
        · exact le_trans (le_of_not_gt h) (scan_ge score best rest)
        · exact ih best (List.mem_cons_of_mem _ member)

theorem maximize_mem (M : Menu Outcome) (score : Outcome → ℚ) :
    M.maximize score ∈ M.candidates := scan_mem score M.first M.rest

theorem maximize_optimal (M : Menu Outcome) (score : Outcome → ℚ) (a : Outcome)
    (member : a ∈ M.candidates) : score a ≤ score (M.maximize score) :=
  scan_optimal score M.first M.rest a member

/-- A menu that contains a representative worth at least α times every feasible
alternative yields the same approximation guarantee for its exact optimizer. -/
theorem approximation (M : Menu Outcome) (score : Outcome → ℚ) (feasible : Outcome → Prop)
    (alpha : ℚ) (cover : ∀ a, feasible a → ∃ b ∈ M.candidates, alpha * score a ≤ score b)
    (a : Outcome) (ha : feasible a) : alpha * score a ≤ score (M.maximize score) := by
  obtain ⟨b, member, bound⟩ := cover a ha
  exact bound.trans (M.maximize_optimal score b member)
end Menu
end Dovetail.Optimization
