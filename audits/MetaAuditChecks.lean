import Dovetail.Examples.Assurance
import Dovetail.Mechanisms.Combinatorial.Protocol

/-! Focused witnesses for META_AUDIT_2026-10-12.md.
Audit artifacts only: excluded from production imports and proof counts. -/
noncomputable section
namespace DovetailMetaAudit
open Dovetail
open scoped Classical BigOperators

-- keep: The proposed EventuallyAlways replacement permits an earlier completed state
-- to be undone. Persistence from every completion is a separate condition.
theorem eventual_stability_allows_earlier_reversal :
    Temporal.EventuallyAlways (fun s : Nat => s ≠ 1) id ∧
    (id (0 : Nat) ≠ 1) ∧ ¬ (id (1 : Nat) ≠ 1) := by
  refine ⟨⟨2, ?_⟩, by decide, by decide⟩
  intro u hu
  change u ≠ 1
  omega

-- keep: The imported compact formula really is equivalent, even for empty
-- participant sets. This is simplification, not a stronger contract.
theorem atomicity_compact_iff {S Player Tx : Type}
    (participants : Tx → Set Player) (effect : S → Tx → Player → Prop)
    (committed aborted : Tx → S → Prop) (ρ : Trace S) :
    Properties.Atomicity participants effect committed aborted ρ ↔
      (∀ t tx i, i ∈ participants tx → (effect (ρ t) tx i ↔ committed tx (ρ t))) ∧
      Properties.ExclusiveResolution committed aborted ρ := by
  constructor
  · rintro ⟨_, forward, backward, abort⟩
    refine ⟨fun t tx i member => ⟨forward t tx i member,
      fun h => backward t tx h i member⟩, ?_⟩
    intro t tx conflict
    exact (abort t tx conflict.2).1 conflict.1
  · rintro ⟨equivalent, exclusive⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t tx
      by_cases h : committed tx (ρ t)
      · exact Or.inl (fun i member => (equivalent t tx i member).mpr h)
      · exact Or.inr (fun i member effectful => h ((equivalent t tx i member).mp effectful))
    · intro t tx i member h
      exact (equivalent t tx i member).mp h
    · intro t tx h i member
      exact (equivalent t tx i member).mpr h
    · intro t tx h
      have absent : ¬ committed tx (ρ t) := fun hc => exclusive t tx ⟨hc, h⟩
      exact ⟨absent, fun i member he => absent ((equivalent t tx i member).mp he)⟩

-- keep: Gab row 8 incorrectly turns a bound against allJoin into a claim about
-- every baseline. The same actual coalition model rejects allDecline.
theorem assurance_not_every_baseline_resists :
    ¬ Examples.Assurance.outcomeCoalitions.NoMemberGain 4 Examples.Assurance.allDecline := by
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

-- keep: A negative-refund mutation cannot supply the existing result type's bound.
theorem combinatorial_overcharge_not_a_result
    (out : Mechanisms.Combinatorial.Result 1 1 1) : out.payments 0 ≠ 2 := by
  have h := out.bounded 0
  norm_num at h
  intro eq
  rw [eq] at h
  norm_num at h

end DovetailMetaAudit

open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailMetaAudit && !info.isUnsafe then
      let (_, nextState) := ((CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected meta-audit axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Meta-audit witness axiom audit passed for {checked} declarations."
