import Dovetail.Properties.Trace
import Mathlib.Data.Fin.VecNotation

/-! # Audit (property 7): `ExclusiveResolution` allows abort *and* commit

```
ExclusiveResolution committed aborted ρ := ∀ t tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ t))
```
forbids both outcomes only **at the same instant**.

* `exclusive_always`: when each transaction has a single status field, it holds
  for every trace, so it checks nothing.
* `retry`: payment 0 is aborted; the client retries as payment 1; then payment 0
  commits anyway. `retry_exclusive` holds, yet payment 0 had both outcomes
  (`retry_both_outcomes`) and Alice pays twice (`retry_pays_twice`).
* `retry_not_exclusive_over_time`: exclusivity over the whole run rejects it. -/

namespace DovetailAudit.ExclusiveResolution
open Dovetail Dovetail.Properties

inductive Status | idle | pending | committed | aborted
  deriving DecidableEq

/-- Per payment (Alice → Bob): its status, and whether the transfer is applied. -/
abbrev St := Fin 2 → Status × Bool

def committed (tx : Fin 2) (s : St) : Prop := (s tx).1 = .committed
def aborted (tx : Fin 2) (s : St) : Prop := (s tx).1 = .aborted
def applied (tx : Fin 2) (s : St) : Prop := (s tx).2 = true

/-- One status per payment cannot be `committed` and `aborted` at once. -/
theorem exclusive_always (ρ : Trace St) : ExclusiveResolution committed aborted ρ := by
  rintro t tx ⟨hc, ha⟩
  simp only [committed, aborted] at hc ha
  rw [hc] at ha
  cases ha

def retry (t : ℕ) : St :=
  if t = 0 then ![(.pending, false), (.idle, false)]           -- payment 0 submitted
  else if t = 1 then ![(.aborted, false), (.pending, false)]   -- told "aborted"; client retries
  else if t = 2 then ![(.aborted, false), (.committed, true)]  -- retry commits
  else ![(.committed, true), (.committed, true)]               -- payment 0 commits anyway

theorem retry_exclusive : ExclusiveResolution committed aborted retry := exclusive_always _

theorem retry_both_outcomes : aborted 0 (retry 1) ∧ committed 0 (retry 3) := by
  simp [aborted, committed, retry]

theorem retry_pays_twice : applied 0 (retry 3) ∧ applied 1 (retry 3) := by
  simp [applied, retry]

/-- The intended reading: no transaction has both outcomes in one run. -/
def ExclusiveOverTime (ρ : Trace St) : Prop :=
  ∀ t u tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ u))

theorem retry_not_exclusive_over_time : ¬ ExclusiveOverTime retry := fun h =>
  h 3 1 0 ⟨retry_both_outcomes.2, retry_both_outcomes.1⟩

end DovetailAudit.ExclusiveResolution

#print axioms DovetailAudit.ExclusiveResolution.retry_exclusive
#print axioms DovetailAudit.ExclusiveResolution.retry_pays_twice
#print axioms DovetailAudit.ExclusiveResolution.retry_not_exclusive_over_time
