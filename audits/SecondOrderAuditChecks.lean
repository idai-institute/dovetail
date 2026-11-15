import Dovetail.Properties.Trace
import Dovetail.Examples.Assurance

/-! Focused witnesses for SECOND_ORDER_META_AUDIT_2026-10-12.md.
They check claims that META_AUDIT_2026-10-12.md argued in prose only, and
two disputed readings of Gab's rows 5 and 8.
Audit artifacts only: excluded from production imports and proof counts.
Run with the repository's process-tree resource limiter. -/
noncomputable section
namespace DovetailSecondOrderAudit
open Dovetail Dovetail.Temporal Dovetail.Properties
open scoped BigOperators

variable {S Player Tx : Type}

/-! The Google Audit tab's proposed replacement for `Atomicity`, copied from
the imported tab (02-audit.md, "A formula that fixes the issues"). -/

def StableDecision (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ tx t u, t ≤ u →
    (committed tx (ρ t) → committed tx (ρ u)) ∧ (aborted tx (ρ t) → aborted tx (ρ u))

def NoEffectWithoutCommit (participants : Tx → Set Player)
    (effect : S → Tx → Player → Prop) (committed : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ t tx, ∀ i ∈ participants tx, effect (ρ t) tx i → committed tx (ρ t)

def DurableEffects (participants : Tx → Set Player)
    (effect : S → Tx → Player → Prop) (ρ : Trace S) : Prop :=
  ∀ tx t u, t ≤ u → ∀ i ∈ participants tx, effect (ρ t) tx i → effect (ρ u) tx i

structure AtomicSafety (participants : Tx → Set Player) (effect : S → Tx → Player → Prop)
    (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop where
  stable : StableDecision committed aborted ρ
  exclusive : ExclusiveResolution committed aborted ρ
  justified : NoEffectWithoutCommit participants effect committed ρ
  durable : DurableEffects participants effect ρ

def CommitCompletion (participants : Tx → Set Player)
    (effect : S → Tx → Player → Prop) (committed : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ tx, LeadsTo (committed tx) (fun s => ∀ i ∈ participants tx, effect s tx i) ρ

def JustifiedAbort (reason aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ t tx, aborted tx (ρ t) → ∃ u ≤ t, reason tx (ρ u)

def ExclusiveOutcome (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ t u tx, ¬ (committed tx (ρ t) ∧ aborted tx (ρ u))

/-! Staged visibility. One transaction, two participants. The decision is
commit throughout; participant `true` sees the effect from time 0 and
participant `false` from time 1. -/

def staged : Unit → Set Bool := fun _ => Set.univ
def stagedEffect (s : ℕ) (_ : Unit) (i : Bool) : Prop := i = true ∨ 1 ≤ s
def alwaysCommitted (_ : Unit) (_ : ℕ) : Prop := True
def neverAborted (_ : Unit) (_ : ℕ) : Prop := False

/-- META_AUDIT section 2 asserts this in prose: every proposed safety and
completion condition holds, yet all-or-none visibility fails at time 0. -/
theorem proposed_contract_allows_staged_visibility :
    AtomicSafety staged stagedEffect alwaysCommitted neverAborted id ∧
    CommitCompletion staged stagedEffect alwaysCommitted id ∧
    ¬ AllOrNoneEffects staged stagedEffect id := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _ _ _ _
    exact ⟨fun h => h, fun h => h⟩
  · intro _ _ h
    exact h.2
  · intro _ _ _ _ _
    trivial
  · intro _ t u le i _ h
    change i = true ∨ 1 ≤ t at h
    change i = true ∨ 1 ≤ u
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans h le)
  · intro _ t _
    refine ⟨t + 1, by omega, ?_⟩
    intro i _
    change i = true ∨ 1 ≤ t + 1
    exact Or.inr (by omega)
  · intro h
    rcases h 0 () with all | none
    · have bad := all false (Set.mem_univ _)
      change false = true ∨ 1 ≤ 0 at bad
      rcases bad with h | h
      · exact Bool.false_ne_true h
      · omega
    · exact none true (Set.mem_univ _) (Or.inl rfl)

/-- The proposal does reject abort-then-commit: stability carries the abort
forward and exclusivity forbids the later commit. -/
theorem proposed_contract_rejects_abort_then_commit
    {participants : Tx → Set Player} {effect : S → Tx → Player → Prop}
    {committed aborted : Tx → S → Prop} {ρ : Trace S}
    (h : AtomicSafety participants effect committed aborted ρ)
    {tx : Tx} {t u : ℕ} (le : t ≤ u) (abort : aborted tx (ρ t)) :
    ¬ committed tx (ρ u) :=
  fun commit => h.exclusive u tx ⟨commit, ((h.stable tx t u le).2 abort)⟩

/-- META_AUDIT section 3: cross-time exclusion alone lets a commit vanish
without any abort. -/
theorem exclusive_outcome_allows_vanishing_commit :
    ExclusiveOutcome (fun (_ : Unit) (s : ℕ) => s = 0) (fun _ _ => False) id ∧
    (id 0 = 0) ∧ ¬ (id 1 = 0) := by
  refine ⟨?_, rfl, by decide⟩
  intro _ _ _ h
  exact h.2

/-- META_AUDIT section 3: an unconstrained abort reason justifies every abort. -/
theorem trivial_reason_justifies_every_abort (aborted : Tx → S → Prop) (ρ : Trace S) :
    JustifiedAbort (fun _ _ => True) aborted ρ :=
  fun t _ _ => ⟨t, le_rfl, trivial⟩

/-! Gab row 8. `outcomeCoalitions` lets any coalition choose any outcome law.
A profile that resists every unilateral deviation is still rejected using only
singleton "coalitions": the verdict reflects a global payoff bound, not what a
coalition can do. The meta-audit's own `allDecline` witness has the same root. -/

theorem assurance_coalition_model_ignores_capability :
    Examples.Assurance.game.Nash Examples.Assurance.allDecline ∧
    ¬ Examples.Assurance.outcomeCoalitions.NoMemberGain 1 Examples.Assurance.allDecline := by
  refine ⟨Examples.Assurance.all_decline_is_nash, ?_⟩
  intro resistant
  have h := resistant ({0} : Finset Examples.Assurance.Player) (by simp)
    (PMF.pure Examples.Assurance.State.funded) 0 (by simp)
  change Examples.Assurance.outcomePayoff (PMF.pure .funded) 0 ≤
    Examples.Assurance.game.payoff Examples.Assurance.allDecline 0 at h
  have declined : Examples.Assurance.game.payoff Examples.Assurance.allDecline 0 = 0 := by
    simp [Examples.Assurance.game, Examples.Assurance.Success, Examples.Assurance.allDecline]
  have funded : Examples.Assurance.outcomePayoff (PMF.pure .funded) 0 = 6 := by
    unfold Examples.Assurance.outcomePayoff
    rw [Finset.sum_eq_single Examples.Assurance.State.funded]
    · norm_num [PMF.pure_apply, Examples.Assurance.terminalUtility]
    · intro other _ different
      simp [PMF.pure_apply, different]
    · simp
  rw [declined, funded] at h
  norm_num at h

/-! Gab row 5. The CombinatorialAuction requirement `payments/escrow-conservation`
has the first shape: an identity true for every payment vector. The
SharedInfrastructure requirement `funding/refunds-plus-cost-equals-escrow` has
the second shape: given that identity, it is exactly cost recovery, so a
payment mutation that breaks recovery falsifies it. -/

theorem escrow_identity_any_payments {n : ℕ} (bound : ℚ) (p : Fin n → ℚ) :
    (∑ i, (bound - p i)) + ∑ i, p i = n * bound := by
  rw [Finset.sum_sub_distrib]
  simp

theorem refunds_plus_cost_iff_cost_recovery {n : ℕ} (bound cost : ℚ) (p : Fin n → ℚ) :
    (∑ i, (bound - p i)) + cost = n * bound ↔ cost = ∑ i, p i := by
  have identity := escrow_identity_any_payments bound p
  constructor <;> intro h <;> linarith

end DovetailSecondOrderAudit

open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailSecondOrderAudit && !info.isUnsafe then
      let (_, nextState) := ((CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected second-order audit axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Second-order audit witness axiom audit passed for {checked} declarations."
