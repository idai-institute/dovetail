import Dovetail.Properties.Trace
import Mathlib.Data.Fin.VecNotation

/-! # Audit (property 7): `Atomicity` holds while effects come and go

**Review status: not checked by Angelo.**

`Properties.Atomicity` relates effects and decisions **within each state**: effects
are all-or-none, appear exactly when committed, and never with an abort. It says
nothing about how a payment's effects change over time.

* `retry`: payment 0 is aborted, then later commits and takes effect.
  `retry_atomic` holds, yet `retry_aborted_takes_effect`.
* `vanish`: payment 0 commits with its effects, then both disappear.
  `vanish_atomic` holds, yet `vanish_loses_effects`. -/

namespace DovetailAudit.Atomicity
open Dovetail Dovetail.Properties

inductive Status | idle | pending | committed | aborted
  deriving DecidableEq

/-- Per payment (Alice → Bob): its status, and whether the transfer is applied. -/
abbrev St := Fin 2 → Status × Bool

/-- Alice (0) and Bob (1) take part in every payment. -/
def participants (_ : Fin 2) : Set (Fin 2) := Set.univ
/-- Participant `i` has the payment's effect (debited or credited). -/
def effect (s : St) (tx : Fin 2) (_ : Fin 2) : Prop := (s tx).2 = true
def committed (tx : Fin 2) (s : St) : Prop := (s tx).1 = .committed
def aborted (tx : Fin 2) (s : St) : Prop := (s tx).1 = .aborted

/-- Atomicity holds whenever "applied" coincides with "committed" at each instant. -/
theorem atomic_of_flag {ρ : Trace St}
    (h : ∀ t tx, (ρ t tx).2 = true ↔ (ρ t tx).1 = .committed) :
    Atomicity participants effect committed aborted ρ := by
  refine ⟨fun t tx => ?_, fun t tx _ _ he => (h t tx).mp he,
    fun t tx hc _ _ => (h t tx).mpr hc, fun t tx ha => ?_⟩
  · by_cases hf : (ρ t tx).2 = true
    · exact Or.inl fun _ _ => hf
    · exact Or.inr fun _ _ => hf
  · have hnc : ¬ committed tx (ρ t) := by
      intro hc
      simp only [committed, aborted] at hc ha
      rw [ha] at hc
      cases hc
    exact ⟨hnc, fun _ _ he => hnc ((h t tx).mp he)⟩

/-! ## An aborted payment takes effect later -/

def retry (t : ℕ) : St :=
  if t = 0 then ![(.pending, false), (.idle, false)]           -- payment 0 submitted
  else if t = 1 then ![(.aborted, false), (.pending, false)]   -- told "aborted"; client retries
  else if t = 2 then ![(.aborted, false), (.committed, true)]  -- retry commits
  else ![(.committed, true), (.committed, true)]               -- payment 0 commits anyway

theorem retry_atomic : Atomicity participants effect committed aborted retry :=
  atomic_of_flag fun t tx => by unfold retry; split_ifs <;> fin_cases tx <;> simp

theorem retry_aborted_takes_effect : aborted 0 (retry 1) ∧ effect (retry 3) 0 0 := by
  simp [aborted, effect, retry]

/-! ## Committed effects disappear -/

def vanish (t : ℕ) : St :=
  if t = 0 then ![(.pending, false), (.idle, false)]
  else if t = 1 then ![(.committed, true), (.idle, false)]
  else ![(.idle, false), (.idle, false)]

theorem vanish_atomic : Atomicity participants effect committed aborted vanish :=
  atomic_of_flag fun t tx => by unfold vanish; split_ifs <;> fin_cases tx <;> simp

theorem vanish_loses_effects : committed 0 (vanish 1) ∧ ¬ effect (vanish 2) 0 0 := by
  simp [committed, effect, vanish]

end DovetailAudit.Atomicity

#print axioms DovetailAudit.Atomicity.retry_atomic
#print axioms DovetailAudit.Atomicity.retry_aborted_takes_effect
#print axioms DovetailAudit.Atomicity.vanish_atomic
#print axioms DovetailAudit.Atomicity.vanish_loses_effects
