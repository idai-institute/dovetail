import Dovetail.Exchange.DataAccess

/-! Reference answering code for every data-access request (projection and row
filter), with generic proofs: one `certificate p` for every `Params` instance. -/
namespace Dovetail.Exchange.Reference.Projection
open Dovetail.Exchange.DataAccess Dovetail.Verification

/-- Keep the rows that pass the filter; in each, keep the requested fields that are allowed.
Requested fields that are not allowed are silently omitted. -/
def answer (p : Params) : Code := fun data q =>
  (data.filter p.filter.keep).map
    (fun row => row.filter (fun entry => q.contains entry.1 && p.allowed.contains entry.1))

/-- Every reply is a function of the visible rows. -/
theorem answer_factors (p : Params) (data : Dataset) (q : Query) :
    answer p data q = (visible p data).map (project q) := by
  simp only [answer, visible, List.map_map]
  congr 1
  funext row
  exact (project_project q p.allowed row).symm

theorem only_learns (p : Params) : OnlyLearns (visible p) (service (answer p)) :=
  onlyLearns_of_factor (visible p) (answer p) (fun rows q => rows.map (project q))
    (answer_factors p)

/-- Asking for all allowed fields returns exactly the visible rows. -/
theorem delivers (p : Params) : Delivers (visible p) (service (answer p)) :=
  delivers_of_query (visible p) (answer p) p.allowed
    (fun data => by rw [answer_factors, visible_project_allowed])

theorem certificate (p : Params) : Certificate ((specification p).bundle (model (answer p))) :=
  certificate_of p (answer p) (only_learns p) (delivers p)

end Dovetail.Exchange.Reference.Projection
