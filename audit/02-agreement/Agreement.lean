import Dovetail.Properties.Trace
import Mathlib.Data.Fin.VecNotation

/-! # Audit (property 2): a fixed honest set cannot handle adaptive corruption

**Review status: not checked by Angelo.**

```
Agreement honest decision ρ := ∀ t u, ∀ i ∈ honest, ∀ j ∈ honest, ∀ x y,
  decision (ρ t) i = some x → decision (ρ u) j = some y → x = y
```
is cross-time and correct for a **fixed** fault set. Under adaptive corruption a
node can decide while honest and be corrupted later. Three nodes; node 0 is
honest before time 2 and corrupted from time 2.

* `decidedThenCorrupted`: node 0 decides `false` while honest, then is corrupted;
  nodes 1 and 2 decide `true`. A real disagreement, yet `Agreement {1, 2}` holds
  (`run1_static_passes`).
* `garbageAfterCorruption`: node 0 decides nothing while honest; once corrupted
  it writes `false`. No honest disagreement, yet any honest set containing node 0
  rejects it (`run2_static_with_0_fails`).
* `no_static_honest`: no fixed honest set (containing node 1) rejects the first
  run and accepts the second.
* `AgreementWhileHonest`, which only counts decisions made while honest, gets
  both right (`run1_while_honest_fails`, `run2_while_honest_passes`). -/

namespace DovetailAudit.Agreement
open Dovetail Dovetail.Properties

/-- Each node's decision. -/
abbrev St := Fin 3 → Option Bool
def decision (s : St) (i : Fin 3) : Option Bool := s i

/-- Node 0 is honest before time 2; nodes 1 and 2 are always honest. -/
def honestAt (t : ℕ) : Set (Fin 3) := if t < 2 then Set.univ else {1, 2}

/-- Agreement of decisions made while the deciding node was honest. -/
def AgreementWhileHonest (honestAt : ℕ → Set (Fin 3)) (ρ : Trace St) : Prop :=
  ∀ t u, ∀ i ∈ honestAt t, ∀ j ∈ honestAt u, ∀ x y,
    decision (ρ t) i = some x → decision (ρ u) j = some y → x = y

/-! ## Run 1: decided while honest, then corrupted -/

def decidedThenCorrupted (t : ℕ) : St :=
  if t = 0 then ![none, none, none]
  else if t = 1 then ![some false, none, none]     -- node 0 decides false (honest)
  else ![some true, some true, some true]          -- node 0 corrupted; others decide true

theorem run1_others_true (t : ℕ) (i : Fin 3) (x : Bool) (hi : i ≠ 0)
    (h : decision (decidedThenCorrupted t) i = some x) : x = true := by
  unfold decision decidedThenCorrupted at h
  split_ifs at h <;> fin_cases i <;> simp_all

/-- Excluding the later-corrupted node hides the real disagreement. -/
theorem run1_static_passes : Agreement ({1, 2} : Set (Fin 3)) decision decidedThenCorrupted := by
  intro t u i hi j hj x y hx hy
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj
  rw [run1_others_true t i x hi0 hx, run1_others_true u j y hj0 hy]

theorem run1_while_honest_fails : ¬ AgreementWhileHonest honestAt decidedThenCorrupted := by
  intro h
  have := h 1 2 0 (by simp [honestAt]) 1 (by simp [honestAt]) false true
    (by simp [decision, decidedThenCorrupted]) (by simp [decision, decidedThenCorrupted])
  cases this

/-! ## Run 2: garbage written only after corruption -/

def garbageAfterCorruption (t : ℕ) : St :=
  if t < 2 then ![none, none, none]
  else ![some false, some true, some true]         -- corrupted node 0 writes false

/-- Including the later-corrupted node rejects a run with no honest disagreement. -/
theorem run2_static_with_0_fails (H : Set (Fin 3)) (h0 : 0 ∈ H) (h1 : 1 ∈ H) :
    ¬ Agreement H decision garbageAfterCorruption := by
  intro h
  have := h 2 2 0 h0 1 h1 false true
    (by simp [decision, garbageAfterCorruption]) (by simp [decision, garbageAfterCorruption])
  cases this

theorem run2_honest_true (t : ℕ) (i : Fin 3) (x : Bool) (hi : i ∈ honestAt t)
    (h : decision (garbageAfterCorruption t) i = some x) : x = true := by
  unfold honestAt at hi
  unfold decision garbageAfterCorruption at h
  split_ifs at hi h <;> fin_cases i <;> simp_all

theorem run2_while_honest_passes : AgreementWhileHonest honestAt garbageAfterCorruption := by
  intro t u i hi j hj x y hx hy
  rw [run2_honest_true t i x hi hx, run2_honest_true u j y hj hy]

/-! ## No fixed honest set works -/

/-- Every fixed honest set containing node 1 either accepts the real disagreement
    of run 1 or rejects the harmless run 2. -/
theorem no_static_honest (H : Set (Fin 3)) (h1 : 1 ∈ H) :
    ¬ (¬ Agreement H decision decidedThenCorrupted ∧ Agreement H decision garbageAfterCorruption) := by
  rintro ⟨hrej, hacc⟩
  by_cases h0 : (0 : Fin 3) ∈ H
  · exact run2_static_with_0_fails H h0 h1 hacc
  · apply hrej
    intro t u i hi j hj x y hx hy
    have hi0 : i ≠ 0 := by rintro rfl; exact h0 hi
    have hj0 : j ≠ 0 := by rintro rfl; exact h0 hj
    rw [run1_others_true t i x hi0 hx, run1_others_true u j y hj0 hy]

end DovetailAudit.Agreement

#print axioms DovetailAudit.Agreement.run1_static_passes
#print axioms DovetailAudit.Agreement.run1_while_honest_fails
#print axioms DovetailAudit.Agreement.run2_static_with_0_fails
#print axioms DovetailAudit.Agreement.run2_while_honest_passes
#print axioms DovetailAudit.Agreement.no_static_honest
