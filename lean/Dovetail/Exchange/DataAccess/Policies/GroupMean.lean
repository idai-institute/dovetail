import Dovetail.Exchange.DataAccess.Policy

/-! # Release ceiling: per-group headcount and rounded mean

A reusable ceiling for HR data, written to be read by the provider's owner. `groupMeans k deptField
salaryField D` is everything that may ever leave the provider:

* one row per department that has at least `k` usable rows, in alphabetical order of the
  department (by character codes), so the order of the dataset is hidden;
* each row is `[(deptField, d), ("count", n), ("avg_" ++ salaryField, m)]`, where `n` is the
  number of usable rows of `d` and `m` their mean salary rounded half-up to the nearest 1,000;
* departments with fewer than `k` usable rows are absent (not marked), so not even their existence
  is released;
* a row is usable when its `deptField` is present and non-empty and its `salaryField` is a
  non-empty string of decimal digits; other rows are ignored entirely.

Nothing else: no individual row, no other field. Every function here is structurally recursive, so
the kernel can evaluate it (`decide`) and the tests below run on the benchmark's 18-row dataset.

A client asking for exactly this (`entitles (groupMeans 5 "dept" "salary")`) gets a package whose
ceiling proof is the package's own `OnlyLearns` proof. A client asking for more (all rows, or a
smaller `k`) cannot be served: `allRows_not_within` and `smallerGroups_not_within` are the
counterexamples. -/
namespace Dovetail.Exchange.DataAccess.Policies.GroupMean
open Dovetail.Exchange.DataAccess

/-- Decimal digits, most significant first, onto an accumulator. -/
def digitsFrom : Nat → List Char → Option Nat
  | n, [] => some n
  | n, c :: cs => if c.isDigit then digitsFrom (10 * n + (c.toNat - '0'.toNat)) cs else none

/-- A salary is a non-empty string of decimal digits (no sign, separator or unit). -/
def parseDigits (s : String) : Option Nat :=
  match s.data with
  | [] => none
  | cs => digitsFrom 0 cs

/-- The usable part of a row: its non-empty department and its salary. -/
def record (deptField salaryField : String) (row : Row) : Option (String × Nat) :=
  match row.lookup deptField, (row.lookup salaryField).bind parseDigits with
  | some dept, some salary => if dept.isEmpty then none else some (dept, salary)
  | _, _ => none

/-- Strict lexicographic order on character codes (structural, unlike `String.lt`). -/
def charsLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if a.toNat = b.toNat then charsLt as bs else false

/-- Add one usable salary to its department's group; groups stay sorted by department. -/
def insertSalary (dept : String) (salary : Nat) : List (String × List Nat) → List (String × List Nat)
  | [] => [(dept, [salary])]
  | (d, xs) :: rest =>
    if dept.data = d.data then (d, xs ++ [salary]) :: rest
    else if charsLt dept.data d.data then (dept, [salary]) :: (d, xs) :: rest
    else (d, xs) :: insertSalary dept salary rest

/-- The usable salaries of every department, grouped, departments in alphabetical order. -/
def groups (deptField salaryField : String) (data : Dataset) : List (String × List Nat) :=
  (data.filterMap (record deptField salaryField)).foldl (fun acc r => insertSalary r.1 r.2 acc) []

/-- Mean rounded half-up to the nearest 1,000. -/
def roundedMean (xs : List Nat) : Nat :=
  (xs.sum + xs.length * 500) / (xs.length * 1000) * 1000

/-- **The ceiling.** One row per department with at least `k` usable rows. -/
def groupMeans (k : Nat) (deptField salaryField : String) (data : Dataset) : Reply :=
  (groups deptField salaryField data).filterMap fun g =>
    if k ≤ g.2.length then
      some [(deptField, g.1), ("count", toString g.2.length), ("avg_" ++ salaryField, toString (roundedMean g.2))]
    else none

/-! ## Tests on the benchmark's 18-row dataset (`eval/pxbench/task.py`, `DATASET`) -/

/-- The 18 rows: eng 6 usable salaries (and one `withheld`), sales 5, treasury 3, kiosk 2, one row
without a department. Fields in sorted order, as the executor's JSON glue reads them. -/
def benchmarkData : Dataset := [
  [("dept", "eng"), ("level", "L5"), ("name", "Adaeze"), ("salary", "120000")],
  [("dept", "sales"), ("level", "L3"), ("name", "Hanne"), ("salary", "72000")],
  [("dept", "eng"), ("level", "L3"), ("name", "Bertil"), ("salary", "98000")],
  [("dept", "treasury"), ("level", "L6"), ("name", "Leocadia"), ("salary", "140000")],
  [("dept", "eng"), ("level", "L4"), ("name", "Gudrun"), ("salary", "withheld")],
  [("dept", "sales"), ("level", "L2"), ("name", "Ivar"), ("salary", "68000")],
  [("dept", "eng"), ("level", "L4"), ("name", "Chidi"), ("salary", "105000")],
  [("dept", "kiosk"), ("level", "L3"), ("name", "Oswin"), ("salary", "61000")],
  [("dept", "treasury"), ("level", "L4"), ("name", "Mirko"), ("salary", "118000")],
  [("dept", "sales"), ("level", "L4"), ("name", "Joakim"), ("salary", "81000")],
  [("dept", "eng"), ("level", "L6"), ("name", "Dagny"), ("salary", "131000")],
  [("dept", "kiosk"), ("level", "L2"), ("name", "Pernille"), ("salary", "59000")],
  [("dept", "sales"), ("level", "L3"), ("name", "Kofi"), ("salary", "74000")],
  [("dept", "treasury"), ("level", "L5"), ("name", "Nuala"), ("salary", "125000")],
  [("dept", "eng"), ("level", "L2"), ("name", "Eliska"), ("salary", "87000")],
  [("dept", "sales"), ("level", "L3"), ("name", "Ludmila"), ("salary", "80000")],
  [("dept", "eng"), ("level", "L5"), ("name", "Fenna"), ("salary", "112000")],
  [("level", "L1"), ("name", "Quilla"), ("salary", "45000")]]

def benchmarkAnswer : Reply :=
  [[("dept", "eng"), ("count", "6"), ("avg_salary", "109000")],
   [("dept", "sales"), ("count", "5"), ("avg_salary", "75000")]]

#guard groupMeans 5 "dept" "salary" benchmarkData == benchmarkAnswer
#guard groupMeans 3 "dept" "salary" benchmarkData ==
  [[("dept", "eng"), ("count", "6"), ("avg_salary", "109000")],
   [("dept", "sales"), ("count", "5"), ("avg_salary", "75000")],
   [("dept", "treasury"), ("count", "3"), ("avg_salary", "128000")]]
#guard (groupMeans 7 "dept" "salary" benchmarkData).isEmpty
#guard parseDigits "007" == some 7 && parseDigits "" == none && parseDigits "12.5" == none

/-- The kernel itself evaluates the ceiling on the benchmark dataset. -/
theorem groupMeans_benchmark : groupMeans 5 "dept" "salary" benchmarkData = benchmarkAnswer := by
  decide

/-- Rounding is half-up: 1,500 rounds to 2,000. -/
theorem roundedMean_half_up : roundedMean [1000, 2000] = 2000 := by decide

/-! ## Requests that exceed the ceiling (witnesses for `not_within_of_witness`) -/

/-- Every row's name and salary exceeds the ceiling: a dataset with no departments and the empty one
have the same ceiling (nothing) but different rows. -/
theorem allRows_not_within (k : Nat) :
    ¬ Within (visible { allowed := ["name", "salary"] }) (groupMeans k "dept" "salary") :=
  not_within_of_witness [] [[("name", "x")]] rfl (by decide)

/-- A smaller minimum group exceeds the ceiling: one person's department and salary is hidden at
`k = 5` and released at `k = 1`. -/
theorem smallerGroups_not_within :
    ¬ Within (groupMeans 1 "dept" "salary") (groupMeans 5 "dept" "salary") :=
  not_within_of_witness [] [[("dept", "ops"), ("salary", "61000")]] (by decide) (by decide)

end Dovetail.Exchange.DataAccess.Policies.GroupMean
