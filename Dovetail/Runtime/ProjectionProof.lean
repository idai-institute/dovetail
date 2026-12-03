import Dovetail.Runtime.Projection

/-! Exact field projection and noninterference for the native data-access core. -/

namespace Dovetail.Exchange.DataAccess

/-- Every answer is determined entirely by the allowed view of the dataset. -/
theorem answer_factors (p : Params) (data : Dataset) (q : Query) :
    answer p data q = (visible p data).map (project q) := by
  simp only [answer, visible, List.map_map]
  congr 1
  funext row
  exact (project_project q p.allowed row).symm

/-- Hidden fields cannot affect any answer when the allowed view is unchanged. -/
theorem answer_noninterference (p : Params) (data other : Dataset) (q : Query)
    (same : visible p data = visible p other) : answer p data q = answer p other q := by
  rw [answer_factors, answer_factors, same]

/-- Requesting all allowed fields delivers exactly the approved view. -/
theorem answer_delivery (p : Params) (data : Dataset) :
    answer p data p.allowed = visible p data := by
  rw [answer_factors, visible_project_allowed]

/-- Every field returned by the answering core belongs to the approved field set. -/
theorem answer_field_ceiling (p : Params) (data : Dataset) (q : Query)
    (row : Row) (returned : row ∈ answer p data q)
    (entry : String × String) (present : entry ∈ row) : entry.1 ∈ p.allowed := by
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp returned
  have allowed := (List.mem_filter.mp present).2
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at allowed
  exact allowed.2

end Dovetail.Exchange.DataAccess
