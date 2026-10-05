import Dovetail.Properties.Trace

/-! # Audit (property 4): `Finality` holds while finality is violated

**Review status: not checked by Angelo.**

```
Finality finalized ρ := ∀ t u, t ≤ u → ∀ k v, finalized (ρ t) k v → finalized (ρ u) k v
```
only says each finalized `(key, value)` fact stays true. A chain example:
heights are keys, blocks are values.

* `conflict`: height 10 finalizes block A, then also block B. `conflict_final`
  holds, yet `conflict_two_blocks`: two conflicting blocks are final, the
  standard meaning of a finality violation. Nothing says a key has one value.
* `reorg`: the finality log keeps A at height 10, but clients are later served B.
  `reorg_final` holds, yet `reorg_serves_other`. Finality is only as good as
  what `finalized` reads; on the served chain it fails (`reorg_not_served_final`).

**Fix:** pair `Finality` with uniqueness at each instant; together they give
uniqueness across time (`unique_over_time`). Define `finalized` on what clients
are served. -/

namespace DovetailAudit.Finality
open Dovetail Dovetail.Properties

inductive Block | A | B
  deriving DecidableEq

structure St where
  /-- `(height, block)` pairs the finality gadget has finalized. -/
  finalLog : List (ℕ × Block)
  /-- The block clients are served at each height. -/
  chain : ℕ → Option Block

def finalized (s : St) (height : ℕ) (b : Block) : Prop := (height, b) ∈ s.finalLog

/-- `Finality` holds whenever the finalized log only grows. -/
theorem finality_of_growing {ρ : Trace St}
    (h : ∀ t u, t ≤ u → ∀ x ∈ (ρ t).finalLog, x ∈ (ρ u).finalLog) :
    Finality finalized ρ :=
  fun t u htu _ _ hv => h t u htu _ hv

/-! ## Two conflicting blocks finalized at the same height -/

def conflict (t : ℕ) : St :=
  if t = 0 then ⟨[], fun _ => none⟩
  else if t = 1 then ⟨[(10, .A)], fun h => if h = 10 then some .A else none⟩
  else ⟨[(10, .B), (10, .A)], fun h => if h = 10 then some .A else none⟩

theorem conflict_final : Finality finalized conflict := by
  refine finality_of_growing fun t u htu x hx => ?_
  by_cases ht0 : t = 0
  · simp [conflict, ht0] at hx
  have hu0 : u ≠ 0 := by omega
  by_cases ht1 : t = 1
  · subst ht1
    have hx' : x = (10, .A) := by simpa [conflict] using hx
    subst hx'
    by_cases hu1 : u = 1 <;> simp [conflict, hu0, hu1]
  · have hu1 : u ≠ 1 := by omega
    simpa [conflict, ht0, ht1, hu0, hu1] using hx

theorem conflict_two_blocks :
    finalized (conflict 2) 10 .A ∧ finalized (conflict 2) 10 .B := by
  simp [finalized, conflict]

/-- At most one finalized value per key, at each instant. -/
def UniqueAtEachInstant (ρ : Trace St) : Prop :=
  ∀ t k v w, finalized (ρ t) k v → finalized (ρ t) k w → v = w

/-- At most one finalized value per key, ever. -/
def UniqueOverTime (ρ : Trace St) : Prop :=
  ∀ t u k v w, finalized (ρ t) k v → finalized (ρ u) k w → v = w

theorem conflict_not_unique : ¬ UniqueAtEachInstant conflict := fun h => by
  have := h 2 10 .A .B conflict_two_blocks.1 conflict_two_blocks.2
  cases this

/-- The fix: finality plus uniqueness at each instant gives uniqueness over time. -/
theorem unique_over_time {ρ : Trace St} (hf : Finality finalized ρ)
    (hu : UniqueAtEachInstant ρ) : UniqueOverTime ρ := by
  intro t u k v w hv hw
  rcases le_total t u with htu | hut
  · exact hu u k v w (hf t u htu k v hv) hw
  · exact hu t k v w hv (hf u t hut k w hw)

/-! ## The log says A is final, clients are served B -/

def reorg (t : ℕ) : St :=
  if t = 0 then ⟨[], fun _ => none⟩
  else if t = 1 then ⟨[(10, .A)], fun h => if h = 10 then some .A else none⟩
  else ⟨[(10, .A)], fun h => if h = 10 then some .B else none⟩

theorem reorg_final : Finality finalized reorg := by
  refine finality_of_growing fun t u htu x hx => ?_
  by_cases ht0 : t = 0
  · simp [reorg, ht0] at hx
  have hu0 : u ≠ 0 := by omega
  have hlog : ∀ s, s ≠ 0 → (reorg s).finalLog = [(10, .A)] := by
    intro s hs
    by_cases hs1 : s = 1 <;> simp [reorg, hs, hs1]
  rw [hlog t ht0] at hx
  rw [hlog u hu0]
  exact hx

theorem reorg_serves_other : finalized (reorg 2) 10 .A ∧ (reorg 2).chain 10 = some .B := by
  simp [finalized, reorg]

/-- Finalized *and* served to clients. -/
def servedFinal (s : St) (height : ℕ) (b : Block) : Prop :=
  finalized s height b ∧ s.chain height = some b

theorem reorg_not_served_final : ¬ Finality servedFinal reorg := by
  intro h
  have := h 1 2 (by omega) 10 .A (by simp [servedFinal, finalized, reorg])
  simp [servedFinal, reorg] at this

end DovetailAudit.Finality

#print axioms DovetailAudit.Finality.conflict_final
#print axioms DovetailAudit.Finality.conflict_two_blocks
#print axioms DovetailAudit.Finality.unique_over_time
#print axioms DovetailAudit.Finality.reorg_final
#print axioms DovetailAudit.Finality.reorg_serves_other
#print axioms DovetailAudit.Finality.reorg_not_served_final
