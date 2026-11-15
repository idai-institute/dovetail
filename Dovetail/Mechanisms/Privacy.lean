import Dovetail.Mechanisms.Sealed
import Dovetail.CouplingBind

/-! Sealing protects against adaptive coalitions only until public settlement.
The proof couples actual executions, including the adversary's private memory.
There is deliberately no unqualified secrecy claim about the released outcome. -/
noncomputable section
namespace Dovetail.Mechanisms.Sealed
open scoped Classical
variable {n : ℕ} (M : Sealed n) {C : Set (Fin n)} {Memory : Type}

def attackActions (values : M.arena.Types) (s : M.State) (a : C → Message M.Report) :
    Fin n → Message M.Report := fun i =>
  if hi : i ∈ C then a ⟨i, hi⟩ else if s.phase = .admission then M.recommend i (values i) else .silence

def attackAdvance (values : M.arena.Types) (w : M.arena.CoalitionWorld Memory)
    (choice : (C → Message M.Report) × Memory) : M.arena.CoalitionWorld Memory :=
  let actions := M.attackActions values (History.current w.1) choice.1
  (History.advance w.1 true actions (M.transition (History.current w.1) true actions, []), choice.2)

theorem coalitionNext_eq (values : M.arena.Types) (attack : M.arena.CoalitionPolicy C Memory)
    (w : M.arena.CoalitionWorld Memory) :
    M.arena.coalitionNext values M.honest M.service attack (fun _ => true) (fun _ => .silence) w =
      (attack.move (fun i => values i.val) (fun i => M.view (History.current w.1) i.val) w.2).map
        (M.attackAdvance values (C := C) w) := by
  simp [Arena.coalitionNext, honest, service, arena, independent_pure,
    PMF.pure_bind, PMF.pure_map, attackAdvance, attackActions, Function.comp_def, view]
  rfl

def PrivateRelated (w z : M.arena.CoalitionWorld Memory) : Prop :=
  (History.current w.1).phase = (History.current z.1).phase ∧
  (History.current w.1).phase ≠ .closed ∧
  (∀ i : C, (History.current w.1).reports i.val = (History.current z.1).reports i.val) ∧ w.2 = z.2

theorem related_views {w z : M.arena.CoalitionWorld Memory} (related : M.PrivateRelated (C := C) w z) :
    (fun i : C => M.view (History.current w.1) i.val) =
      (fun i : C => M.view (History.current z.1) i.val) := by
  have beforeRight : (History.current z.1).phase ≠ .closed := by rw [← related.1]; exact related.2.1
  funext i
  simp only [view, outcome, if_neg related.2.1, if_neg beforeRight, related.1, related.2.2.1 i]

theorem advance_related (values values' : M.arena.Types) {w z : M.arena.CoalitionWorld Memory}
    (related : M.PrivateRelated (C := C) w z) (before : (History.current w.1).phase = .admission)
    (choice : (C → Message M.Report) × Memory) :
    M.PrivateRelated (C := C) (M.attackAdvance values w choice) (M.attackAdvance values' z choice) := by
  have right : (History.current z.1).phase = .admission := related.1.symm.trans before
  simp only [PrivateRelated, attackAdvance, History.current_advance, transition, Bool.true_eq, ↓reduceIte, before, right]
  refine ⟨by trivial, by simp, ?_, by trivial⟩
  intro i
  simp only [attackActions, dif_pos i.property, related.2.2.1 i]

def PrivateAt (time : ℕ) (w z : M.arena.CoalitionWorld Memory) : Prop :=
  M.PrivateRelated (C := C) w z ∧ (History.current w.1).phase = if time = 0 then .admission else .settlement

def privateCoupling (values values' : M.arena.Types)
    (same : ∀ i : C, values i.val = values' i.val)
    (attack : M.arena.CoalitionPolicy C Memory) (time : ℕ) (before : time ≤ 1) :
    Properties.Coupling
      (M.arena.runCoalition values M.honest M.service attack (fun _ => true) (fun _ => .silence) time)
      (M.arena.runCoalition values' M.honest M.service attack (fun _ => true) (fun _ => .silence) time)
      (M.PrivateAt (C := C) time) := by
  have inputs : (fun i : C => values i.val) = (fun i : C => values' i.val) := funext same
  induction time with
  | zero =>
    simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.pure_bind]
    rw [inputs]
    exact Properties.sharedCoupling _ _ _ _ (fun _ _ => ⟨⟨rfl, by simp [initial, History.current_start], fun _ => rfl, rfl⟩, rfl⟩)
  | succ time ih =>
    have zero : time = 0 := by omega
    subst time
    exact (ih (by omega)).bind _ _ _ (fun w z related => by
      rw [M.coalitionNext_eq, M.coalitionNext_eq, inputs, M.related_views related.1, related.1.2.2.2]
      apply Properties.sharedCoupling
      intro choice _
      have admission : (History.current w.1).phase = .admission := related.2
      refine ⟨M.advance_related values values' related.1 admission choice, ?_⟩
      simp [attackAdvance, History.current_advance, transition, admission])

theorem Setup.active_privacy {M : Sealed n} (S : M.Setup) (C : Set (Fin n)) :
    S.model.ConfidentialUntil 2 C (fun _ _ => True) (fun _ => true) (fun _ => .silence) := by
  intro Memory attack η hη time before values values' _ same
  have env : η = M.service := hη
  subst η
  apply Properties.privacy_of_coupling (M.privateCoupling values values' same attack time (by omega))
  intro w z related
  exact congrArg₂ Prod.mk (funext same)
    (congrArg₂ Prod.mk (M.related_views related.1) related.1.2.2.2)

namespace Setup
variable {M}
def privacyRequirements (S : M.Setup) : List (Verification.Requirement S.model) := [
  ⟨"privacy/adaptive-coalitions-before-settlement", ∀ C : Set (Fin n),
    S.model.ConfidentialUntil 2 C (fun _ _ => True) (fun _ => true) (fun _ => .silence)⟩]
def privateCore (S : M.Setup) := S.core ++ S.privacyRequirements

abbrev privateBundle (S : M.Setup) (extra : List (Verification.Requirement S.model))
    (unique : ((S.privateCore ++ extra).map Verification.Requirement.name).Nodup) : Verification.Bundle n :=
  ⟨S.model, S.privateCore ++ extra, by simp [privateCore, core], unique⟩

theorem privateCertificate (S : M.Setup) (extra : List (Verification.Requirement S.model))
    (unique : ((S.privateCore ++ extra).map Verification.Requirement.name).Nodup)
    (proofs : ∀ r ∈ extra, r.statement) : Verification.Certificate (S.privateBundle extra unique) := by
  apply Verification.certify_append
  · apply Verification.certify_append
    · exact S.core_certificate
    · intro r member
      simp only [privacyRequirements, List.mem_singleton] at member
      subst r
      exact S.active_privacy
  · exact proofs
end Setup
end Dovetail.Mechanisms.Sealed
