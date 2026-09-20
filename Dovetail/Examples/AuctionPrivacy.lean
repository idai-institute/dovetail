import Dovetail.Examples.AuctionProtocol
import Dovetail.CouplingBind

noncomputable section
namespace Dovetail.Examples.Auction
open scoped Classical
variable {C : Set Player} {Memory : Type}

/-- Exact distribution of one adversarial round under the explicit service schedule. -/
def attackActions (values : arena.Types) (s : State) (a : (i : C) → Action) : Player → Action :=
  fun i => if hi : i ∈ C then a ⟨i, hi⟩ else if s.clock = 0 then .submit 0 (values i) else .silence

def attackAdvance (values : arena.Types) (w : arena.CoalitionWorld Memory)
    (choice : ((i : C) → Action) × Memory) : arena.CoalitionWorld Memory :=
  let a := attackActions values (History.current w.1) choice.1
  (History.advance w.1 true a (transition (History.current w.1) true a, []), choice.2)

theorem coalitionNext_eq (values : arena.Types) (attack : arena.CoalitionPolicy C Memory)
    (w : arena.CoalitionWorld Memory) :
    arena.coalitionNext values honest service attack (fun _ => true) (fun _ => .silence) w =
      (attack.move (fun i => values i.val) (fun i => view (History.current w.1) i.val) w.2).map
        (attackAdvance values (C := C) w) := by
  simp [Arena.coalitionNext, honest, service, arena, independent_pure,
    PMF.pure_bind, PMF.pure_map, attackAdvance, attackActions, Function.comp_def, view]
  rfl

/-- The attacker's complete declared observation and retained memory, before release. -/
def PrivateRelated (w z : arena.CoalitionWorld Memory) : Prop :=
  (History.current w.1).clock = (History.current z.1).clock ∧
  (History.current w.1).clock ≤ 2 ∧
  (∀ i : C, (History.current w.1).admissions i.val = (History.current z.1).admissions i.val) ∧
  (∀ i : C, (History.current w.1).previous i.val = (History.current z.1).previous i.val) ∧
  w.2 = z.2

theorem related_views {w z : arena.CoalitionWorld Memory} (related : PrivateRelated (C := C) w z) :
    (fun i : C => view (History.current w.1) i.val) =
      (fun i : C => view (History.current z.1) i.val) := by
  have hc := related.1
  have hb := related.2.1
  funext i
  apply pre_release_privacy _ _ _ (by omega) (by omega)
  · exact related.1
  · exact related.2.2.1 i
  · exact related.2.2.2.1 i

theorem advance_related (values values' : arena.Types) {w z : arena.CoalitionWorld Memory}
    (related : PrivateRelated (C := C) w z) (before : (History.current w.1).clock < 2)
    (choice : ((i : C) → Action) × Memory) :
    PrivateRelated (C := C) (attackAdvance values w choice) (attackAdvance values' z choice) := by
  have hc := related.1
  have bz : (History.current z.1).clock < 2 := by omega
  simp only [PrivateRelated, attackAdvance, History.current_advance]
  simp only [transition, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    if_neg (by omega : ¬ 3 ≤ (History.current w.1).clock),
    if_neg (by omega : ¬ 3 ≤ (History.current z.1).clock), if_pos before, if_pos bz]
  refine ⟨by omega, by omega, ?_, ?_, trivial⟩
  · intro i
    simp only [attackActions, dif_pos i.property, related.2.2.1 i]
  · intro i
    simp only [attackActions, dif_pos i.property]

def PrivateAt (time : ℕ) (w z : arena.CoalitionWorld Memory) : Prop :=
  PrivateRelated (C := C) w z ∧ (History.current w.1).clock = time

/-- Every adaptive attack is coupled using its own random choices. Honest bids
    can differ arbitrarily outside the coalition; no attack simulator is assumed. -/
def privateCoupling (values values' : arena.Types)
    (same : ∀ i : C, values i.val = values' i.val)
    (attack : arena.CoalitionPolicy C Memory) (time : ℕ) (before : time ≤ 2) :
    Properties.Coupling
      (arena.runCoalition values honest service attack (fun _ => true) (fun _ => .silence) time)
      (arena.runCoalition values' honest service attack (fun _ => true) (fun _ => .silence) time)
      (PrivateAt (C := C) time) := by
  have inputs : (fun i : C => values i.val) = (fun i : C => values' i.val) := funext same
  induction time with
  | zero =>
    simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.pure_bind]
    rw [inputs]
    exact Properties.sharedCoupling _ _ _ _ (fun m _ => ⟨⟨rfl, by change 0 ≤ 2; omega,
      fun _ => rfl, fun _ => rfl, rfl⟩, rfl⟩)
  | succ time ih =>
    exact (ih (by omega)).bind _ _ _ (fun w z related => by
      rw [coalitionNext_eq, coalitionNext_eq, inputs, related_views related.1, related.1.2.2.2.2]
      apply Properties.sharedCoupling
      intro choice _
      have clock := related.2
      refine ⟨advance_related values values' related.1 (by omega) choice, ?_⟩
      simp only [attackAdvance, History.current_advance]
      simpa [clock] using clock_service (History.current w.1) _ (by omega))

theorem active_privacy_before_release (C : Set Player) :
    verificationModel.ConfidentialUntil 3 C (fun _ _ => True)
      (fun _ => true) (fun _ => .silence) := by
  intro Memory attack η hη time before values values' _ same
  have env : η = service := hη
  subst η
  apply Properties.privacy_of_coupling (privateCoupling values values' same attack time (by omega))
  intro w z related
  have inputs := funext same
  have views := related_views related.1
  have memory := related.1.2.2.2.2
  exact congrArg₂ Prod.mk inputs (congrArg₂ Prod.mk views memory)

end Dovetail.Examples.Auction
