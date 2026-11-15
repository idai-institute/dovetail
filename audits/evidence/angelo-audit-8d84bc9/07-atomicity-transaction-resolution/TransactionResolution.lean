import Dovetail.Properties.Trace
import Mathlib.Data.Fin.VecNotation

/-! # Audit (property 7): `TransactionResolution` holds for useless outcomes

```
TransactionResolution started committed aborted ρ :=
  ∀ tx, LeadsTo (started tx) (fun s => committed tx s ∨ aborted tx s) ρ
```
needs one later instant at which the transaction is committed or aborted.

* `vanish`: payment 0 commits once, then is neither committed nor aborted
  forever. `vanish_resolves` holds, yet `vanish_unresolved_forever`.
  Stable resolution (`EventuallyAlways`) rejects it.
* `abortAll`: every payment is aborted, stably. `abortAll_resolves` and
  `abortAll_stably_resolved` hold, yet `abortAll_never_pays`. -/

namespace DovetailAudit.TransactionResolution
open Dovetail Dovetail.Properties Dovetail.Temporal

inductive Status | idle | pending | committed | aborted
  deriving DecidableEq

/-- Per payment (Alice → Bob): its status, and whether the transfer is applied. -/
abbrev St := Fin 2 → Status × Bool

def started (tx : Fin 2) (s : St) : Prop := (s tx).1 = .pending
def committed (tx : Fin 2) (s : St) : Prop := (s tx).1 = .committed
def aborted (tx : Fin 2) (s : St) : Prop := (s tx).1 = .aborted
def resolved (tx : Fin 2) (s : St) : Prop := committed tx s ∨ aborted tx s

/-! ## Resolved once, then unresolved forever -/

def vanish (t : ℕ) : St :=
  if t = 0 then ![(.pending, false), (.idle, false)]
  else if t = 1 then ![(.committed, true), (.idle, false)]
  else ![(.idle, false), (.idle, false)]

theorem vanish_resolves : TransactionResolution started committed aborted vanish := by
  intro tx t ht
  have : tx = 0 ∧ t = 0 := by
    unfold started vanish at ht
    split_ifs at ht <;> fin_cases tx <;> simp_all
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨1, by omega, Or.inl (by simp [committed, vanish])⟩

theorem vanish_unresolved_forever : ∀ t ≥ 2, ¬ resolved 0 (vanish t) := by
  intro t ht
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  simp [resolved, committed, aborted, vanish, h0, h1]

theorem vanish_not_stably_resolved : ¬ EventuallyAlways (resolved 0) vanish := by
  rintro ⟨t, ht⟩
  exact vanish_unresolved_forever (max t 2) (le_max_right _ _) (ht _ (le_max_left _ _))

/-! ## Every payment aborted -/

def abortAll (t : ℕ) : St :=
  if t = 0 then ![(.pending, false), (.pending, false)]
  else ![(.aborted, false), (.aborted, false)]

theorem abortAll_resolves : TransactionResolution started committed aborted abortAll := by
  intro tx t ht
  have : t = 0 := by
    unfold started abortAll at ht
    split_ifs at ht with h0
    · exact h0
    · fin_cases tx <;> simp at ht
  subst this
  exact ⟨1, by omega, Or.inr (by fin_cases tx <;> simp [aborted, abortAll])⟩

theorem abortAll_stably_resolved : ∀ tx, EventuallyAlways (resolved tx) abortAll := by
  intro tx
  refine ⟨1, fun u hu => Or.inr ?_⟩
  have hu0 : u ≠ 0 := by omega
  fin_cases tx <;> simp [aborted, abortAll, hu0]

theorem abortAll_never_pays : ∀ t tx, ¬ committed tx (abortAll t) := by
  intro t tx
  unfold committed abortAll
  split_ifs <;> fin_cases tx <;> simp

end DovetailAudit.TransactionResolution

#print axioms DovetailAudit.TransactionResolution.vanish_resolves
#print axioms DovetailAudit.TransactionResolution.vanish_not_stably_resolved
#print axioms DovetailAudit.TransactionResolution.abortAll_resolves
#print axioms DovetailAudit.TransactionResolution.abortAll_stably_resolved
#print axioms DovetailAudit.TransactionResolution.abortAll_never_pays
