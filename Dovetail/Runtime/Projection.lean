import Init

/-! Computable vocabulary for data-access requests: datasets of rows, the fields a
subject may read and an optional row filter. Shared by requester specifications,
reference code and the executable glue. It imports nothing beyond Lean core, so
executables that only need these definitions load quickly. -/
namespace Dovetail.Exchange.DataAccess

/-- A row maps field names to values (in dataset order). -/
abbrev Row := List (String × String)
/-- The provider's private dataset. -/
abbrev Dataset := List Row
/-- A query names the fields the subject asks for. -/
abbrev Query := List String
/-- One entry per visible row, holding the requested fields that are also allowed. -/
abbrev Reply := List Row

/-- Deterministic answering code: the only thing a data-access candidate chooses. -/
abbrev Code := Dataset → Query → Reply

/-- Requester-chosen row predicate. `reject` keeps no row (the fail-closed parse result). -/
inductive RowFilter where
  | all
  | reject
  | eq (field value : String)
  | ne (field value : String)
  deriving Repr, DecidableEq, Inhabited

namespace RowFilter
def keep : RowFilter → Row → Bool
  | .all, _ => true
  | .reject, _ => false
  | .eq field value, row => row.lookup field == some value
  | .ne field value, row => !(row.lookup field == some value)

/-- Parse a catalog operator name. Anything but `"eq"` or `"ne"` keeps no rows. -/
def parse (op field value : String) : RowFilter :=
  if op = "eq" then .eq field value else if op = "ne" then .ne field value else .reject
end RowFilter

/-- What a requester allows: the readable fields and the readable rows. -/
structure Params where
  allowed : List String
  filter : RowFilter := .all
  deriving Repr, DecidableEq, Inhabited

/-- Keep only the entries whose field is named in `fields`. -/
def project (fields : List String) (row : Row) : Row :=
  row.filter (fun entry => fields.contains entry.1)

/-- Everything the subject is entitled to learn: the allowed fields of every row that
passes the filter (so the number of such rows is visible too). -/
def visible (p : Params) (data : Dataset) : List Row :=
  (data.filter p.filter.keep).map (project p.allowed)

/-- Applying two projections keeps exactly the intersection of their fields. -/
theorem project_project (a b : List String) (row : Row) :
    project a (project b row) = row.filter (fun entry => a.contains entry.1 && b.contains entry.1) := by
  simp only [project, List.filter_filter]

/-- Projecting onto the same field set twice changes nothing further. -/
theorem project_idem (a : List String) (row : Row) : project a (project a row) = project a row := by
  simp only [project_project, Bool.and_self]
  rfl

/-- Asking for every allowed field returns exactly the visible rows. -/
theorem visible_project_allowed (p : Params) (data : Dataset) :
    (visible p data).map (project p.allowed) = visible p data := by
  simp only [visible, List.map_map]
  congr 1
  funext row
  exact project_idem p.allowed row

/-- Keep exactly the requested fields that are also allowed, in original row order. -/
def answer (p : Params) (data : Dataset) (q : Query) : Reply :=
  (data.filter p.filter.keep).map
    (fun row => row.filter (fun entry => q.contains entry.1 && p.allowed.contains entry.1))

end Dovetail.Exchange.DataAccess
