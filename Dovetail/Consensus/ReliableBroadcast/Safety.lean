import Dovetail.Consensus.ReliableBroadcast.Model
import Dovetail.Properties.Trace

/-! Symbolic safety for arbitrary finite membership, arbitrary decidable payload
types, every command sequence, and every (possibly unfair) infinite execution.
The key induction establishes an ECHO-quorum origin for every honest READY;
agreement is a consequence, never a premise of a transition or invariant. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value]

structure Extends (s t : State n Value) : Prop where
  started : s.started = true → t.started = true
  injected : s.injected ⊆ t.injected
  inbox : ∀ i, s.inbox i ⊆ t.inbox i
  echoed : ∀ i v, s.echoed i = some v → t.echoed i = some v
  readied : ∀ i v, s.readied i = some v → t.readied i = some v
  delivered : ∀ i v, s.delivered i = some v → t.delivered i = some v

omit [DecidableEq Value] in
theorem Extends.refl (s : State n Value) : Extends s s :=
  ⟨id, Finset.Subset.refl _, fun _ => Finset.Subset.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
omit [DecidableEq Value] in
theorem Extends.trans {s t u : State n Value} (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨fun h => b.started (a.started h), a.injected.trans b.injected,
   fun i => (a.inbox i).trans (b.inbox i), fun i v h => b.echoed i v (a.echoed i v h),
   fun i v h => b.readied i v (a.readied i v h), fun i v h => b.delivered i v (a.delivered i v h)⟩

omit [DecidableEq Value] in
private theorem update_preserves {slots : Fin n → Option Value} {i : Fin n} {v : Value}
    (empty : slots i = none) : ∀ j w, slots j = some w → Function.update slots i (some v) j = some w := by
  intro j w old
  by_cases eq : j = i
  · subst j; rw [empty] at old; contradiction
  · simpa [Function.update_of_ne eq] using old

theorem step_extends (C : Config n Value) (s : State n Value) (a : Action n Value) : Extends s (step C s a) := by
  cases a with
  | start =>
    simp only [step]; split
    · exact { Extends.refl s with started := fun _ => rfl }
    · exact Extends.refl s
  | inject m =>
    simp only [step]; split
    · exact { Extends.refl s with injected := Finset.subset_insert _ _ }
    · exact Extends.refl s
  | receive i m =>
    simp only [step]; split
    · refine { Extends.refl s with inbox := ?_ }
      intro j
      by_cases eq : j = i
      · subst j; simp only [Function.update_self]; exact Finset.subset_insert _ _
      · simp [Function.update_of_ne eq]
    · exact Extends.refl s
  | echo i v =>
    simp only [step]; split
    · rename_i h
      exact { Extends.refl s with echoed := update_preserves h.2.1 }
    · exact Extends.refl s
  | ready i v =>
    simp only [step]; split
    · rename_i h
      exact { Extends.refl s with readied := update_preserves h.2.1 }
    · exact Extends.refl s
  | deliver i v =>
    simp only [step]; split
    · rename_i h
      exact { Extends.refl s with delivered := update_preserves h.2.1 }
    · exact Extends.refl s
  | idle => exact Extends.refl s

omit [DecidableEq Value] in
theorem Extends.sent {C : Config n Value} {s t : State n Value} (h : Extends s t)
    {m : Message n Value} (sent : Sent C s m) : Sent C t m := by
  unfold Sent at sent ⊢
  refine ⟨sent.1, ?_⟩
  by_cases faulty : m.sender ∈ C.faults
  · simp only [if_pos faulty] at sent ⊢
    exact h.injected sent.2
  · simp only [if_neg faulty] at sent ⊢
    cases phase : m.phase <;> simp only [phase] at sent ⊢
    · exact ⟨sent.2.1, h.started sent.2.2.1, sent.2.2.2⟩
    · exact h.echoed _ _ sent.2
    · exact h.readied _ _ sent.2

theorem Extends.senders {C : Config n Value} {s t : State n Value} (h : Extends s t) (p : Phase) (v : Value) :
    senders C s p v ⊆ senders C t p v := by
  intro i hi
  exact (mem_senders ..).mpr (h.sent ((mem_senders ..).mp hi))
theorem Extends.voters {C : Config n Value} {s t : State n Value} (h : Extends s t) (i : Fin n) (p : Phase) (v : Value) :
    voters C s i p v ⊆ voters C t i p v := by
  intro j hj
  exact (mem_voters ..).mpr (h.inbox i ((mem_voters ..).mp hj))

def EchoQuorum (C : Config n Value) (s : State n Value) (v : Value) : Prop :=
  n - C.faultBound ≤ (senders C s .echo v).card

def ReadyQuorum (C : Config n Value) (s : State n Value) (v : Value) : Prop :=
  2 * C.faultBound + 1 ≤ (senders C s .ready v).card

structure Safe (C : Config n Value) (s : State n Value) : Prop where
  authenticated : ∀ i m, m ∈ s.inbox i → Sent C s m
  echo_valid : ∀ i v, s.echoed i = some v → C.valid v = true
  echo_source : ∀ i v, s.echoed i = some v → Sent C s (message C C.sender .init v)
  ready_origin : ∀ i v, s.readied i = some v → EchoQuorum C s v
  delivered_origin : ∀ i v, s.delivered i = some v → ReadyQuorum C s v
  delivered_valid : ∀ i v, s.delivered i = some v → C.valid v = true

theorem Safe.echo_origin {C : Config n Value} {s : State n Value} (safe : Safe C s)
    (i : Fin n) (v : Value) (echo : s.echoed i = some v) (honest : C.sender ∉ C.faults) : v = C.input := by
  have source := safe.echo_source i v echo
  have origin : s.started = true ∧ v = C.input := by simpa [Sent, message, honest] using source
  exact origin.2

theorem initial_safe (C : Config n Value) : Safe C (initial : State n Value) := by
  constructor <;> simp [initial]

omit [DecidableEq Value] in
theorem exists_honest (C : Config n Value) (nodes : Finset (Fin n)) (large : C.faults.card < nodes.card) :
    ∃ i ∈ nodes, i ∉ C.faults := by
  by_contra h
  have sub : nodes ⊆ C.faults := by
    intro i hi
    by_contra honest
    exact h ⟨i, hi, honest⟩
  have := Finset.card_le_card sub
  omega

theorem voters_subset_senders {C : Config n Value} {s : State n Value} (safe : Safe C s)
    (i : Fin n) (p : Phase) (v : Value) : voters C s i p v ⊆ senders C s p v := by
  intro j hj
  exact (mem_senders ..).mpr (safe.authenticated i _ ((mem_voters ..).mp hj))

omit [DecidableEq Value] in
theorem honest_echo {C : Config n Value} {s : State n Value} {i : Fin n} {v : Value}
    (hi : i ∉ C.faults) (sent : Sent C s (message C i .echo v)) : s.echoed i = some v := by
  simpa [Sent, message, hi] using sent

omit [DecidableEq Value] in
theorem honest_ready {C : Config n Value} {s : State n Value} {i : Fin n} {v : Value}
    (hi : i ∉ C.faults) (sent : Sent C s (message C i .ready v)) : s.readied i = some v := by
  simpa [Sent, message, hi] using sent

theorem relay_has_origin {C : Config n Value} {s : State n Value} (bound : C.faults.card ≤ C.faultBound)
    (safe : Safe C s) (v : Value) (many : C.faultBound + 1 ≤ (senders C s .ready v).card) : EchoQuorum C s v := by
  obtain ⟨i, hi, honest⟩ := exists_honest C (senders C s .ready v) (by omega)
  exact safe.ready_origin i v (honest_ready honest ((mem_senders ..).mp hi))

theorem ready_enabled_origin {C : Config n Value} {s : State n Value} (bound : C.faults.card ≤ C.faultBound)
    (safe : Safe C s) {i : Fin n} {v : Value} (enabled : ReadyEnabled C s i v) : EchoQuorum C s v := by
  rcases enabled.2.2.2 with echo | ready
  · exact echo.trans (Finset.card_le_card (voters_subset_senders safe i .echo v))
  · exact relay_has_origin bound safe v (ready.trans (Finset.card_le_card (voters_subset_senders safe i .ready v)))

omit [DecidableEq Value] in
private theorem updated_slot {slots : Fin n → Option Value} {i j : Fin n} {v w : Value}
    (h : Function.update slots i (some v) j = some w) : w = v ∨ slots j = some w := by
  by_cases eq : j = i
  · subst j; simp only [Function.update_self, Option.some.injEq] at h; exact Or.inl h.symm
  · exact Or.inr (by simpa [Function.update_of_ne eq] using h)

theorem step_safe (C : Config n Value) (bound : C.faults.card ≤ C.faultBound)
    (s : State n Value) (a : Action n Value) (safe : Safe C s) : Safe C (step C s a) := by
  have ext := step_extends C s a
  have auth : ∀ i m, m ∈ s.inbox i → Sent C (step C s a) m :=
    fun i m hm => ext.sent (safe.authenticated i m hm)
  have source : ∀ i v, s.echoed i = some v → Sent C (step C s a) (message C C.sender .init v) :=
    fun i v hv => ext.sent (safe.echo_source i v hv)
  have ready : ∀ i v, s.readied i = some v → EchoQuorum C (step C s a) v := by
    intro i v hv
    exact (safe.ready_origin i v hv).trans (Finset.card_le_card (ext.senders .echo v))
  have delivered : ∀ i v, s.delivered i = some v → ReadyQuorum C (step C s a) v := by
    intro i v hv
    exact (safe.delivered_origin i v hv).trans (Finset.card_le_card (ext.senders .ready v))
  cases a with
  | idle => exact safe
  | start =>
    by_cases enabled : StartEnabled C s
    all_goals simp only [step, enabled, ↓reduceIte] at ext auth source ready delivered ⊢
    · exact ⟨auth, safe.echo_valid, source, ready, delivered, safe.delivered_valid⟩
    · exact safe
  | inject m =>
    by_cases enabled : m.sender ∈ C.faults
    all_goals simp only [step, enabled, ↓reduceIte] at ext auth source ready delivered ⊢
    · exact ⟨auth, safe.echo_valid, source, ready, delivered, safe.delivered_valid⟩
    · exact safe
  | receive i m =>
    by_cases enabled : Sent C s m
    all_goals simp only [step, enabled, ↓reduceIte] at ext auth source ready delivered ⊢
    · refine ⟨?_, safe.echo_valid, source, ready, delivered, safe.delivered_valid⟩
      intro j msg member
      by_cases eq : j = i
      · subst j
        simp only [Function.update_self, Finset.mem_insert] at member
        rcases member with rfl | old
        · exact ext.sent enabled
        · exact auth i msg old
      · exact auth j msg (by simpa [Function.update_of_ne eq] using member)
    · exact safe
  | echo i v =>
    by_cases enabled : EchoEnabled C s i v
    all_goals simp only [step, enabled, ↓reduceIte] at ext auth source ready delivered ⊢
    · refine ⟨auth, ?_, ?_, ready, delivered, safe.delivered_valid⟩
      · intro j w hw
        rcases updated_slot hw with same | old
        · subst w
          exact enabled.2.2.1
        · exact safe.echo_valid j w old
      · intro j w hw
        rcases updated_slot hw with same | old
        · subst w
          exact ext.sent (safe.authenticated i _ enabled.2.2.2)
        · exact source j w old
    · exact safe
  | ready i v =>
    by_cases enabled : ReadyEnabled C s i v
    all_goals simp only [step, enabled, ↓reduceIte] at ext auth source ready delivered ⊢
    · refine ⟨auth, safe.echo_valid, source, ?_, delivered, safe.delivered_valid⟩
      intro j w hw
      rcases updated_slot hw with same | old
      · subst w
        exact (ready_enabled_origin bound safe enabled).trans (Finset.card_le_card (ext.senders .echo v))
      · exact ready j w old
    · exact safe
  | deliver i v =>
    by_cases enabled : DeliverEnabled C s i v
    all_goals simp only [step, enabled, ↓reduceIte] at ext auth source ready delivered ⊢
    · refine ⟨auth, safe.echo_valid, source, ready, ?_, ?_⟩
      · intro j w hw
        rcases updated_slot hw with same | old
        · subst w
          exact enabled.2.2.2.trans (Finset.card_le_card
            ((voters_subset_senders safe i .ready v).trans (ext.senders .ready v)))
        · exact delivered j w old
      · intro j w hw
        rcases updated_slot hw with same | old
        · subst w
          exact enabled.2.2.1
        · exact safe.delivered_valid j w old
    · exact safe

theorem echo_quorum_unique (C : Config n Value) (resilient : Resilient C) (s : State n Value)
    {v w : Value} (left : EchoQuorum C s v) (right : EchoQuorum C s w) : v = w := by
  obtain ⟨i, hi, hj, honest⟩ := Primitives.honest_quorum_intersection
    Finset.univ (senders C s .echo v) (senders C s .echo w) C.faults
    (Finset.subset_univ _) (Finset.subset_univ _) (by
      simp only [Finset.card_univ, Fintype.card_fin]
      dsimp [EchoQuorum] at left right
      obtain ⟨h₁, h₂⟩ := resilient
      omega)
  exact Option.some.inj ((honest_echo honest ((mem_senders ..).mp hi)).symm.trans
    (honest_echo honest ((mem_senders ..).mp hj)))

theorem delivered_echo_quorum {C : Config n Value} (bound : C.faults.card ≤ C.faultBound)
    {s : State n Value} (safe : Safe C s) {i : Fin n} {v : Value} (hv : s.delivered i = some v) :
    EchoQuorum C s v := by
  have many := safe.delivered_origin i v hv
  exact relay_has_origin bound safe v (by dsimp [ReadyQuorum] at many; omega)

def Agreement (s : State n Value) : Prop := ∀ i j v w,
  s.delivered i = some v → s.delivered j = some w → v = w

theorem agreement (C : Config n Value) (resilient : Resilient C) (s : State n Value) (safe : Safe C s) : Agreement s := by
  intro i j v w hv hw
  exact echo_quorum_unique C resilient s (delivered_echo_quorum resilient.1 safe hv)
    (delivered_echo_quorum resilient.1 safe hw)

theorem integrity (C : Config n Value) (resilient : Resilient C) (s : State n Value) (safe : Safe C s)
    (sender_honest : C.sender ∉ C.faults) (i : Fin n) (v : Value) (delivered : s.delivered i = some v) : v = C.input := by
  have quorum := delivered_echo_quorum resilient.1 safe delivered
  obtain ⟨j, hj, honest⟩ := exists_honest C (senders C s .echo v) (by
    dsimp [EchoQuorum] at quorum
    obtain ⟨h₁, h₂⟩ := resilient
    omega)
  exact safe.echo_origin j v (honest_echo honest ((mem_senders ..).mp hj)) sender_honest

theorem execute_safe (C : Config n Value) (bound : C.faults.card ≤ C.faultBound) (commands : List (Action n Value)) :
    Safe C (execute C commands) := by
  have general : ∀ commands s, Safe C s → Safe C (List.foldl (step C) s commands) := by
    intro commands
    induction commands with
    | nil => intro s safe; exact safe
    | cons a rest ih => intro s safe; exact ih _ (step_safe C bound s a safe)
  exact general commands initial (initial_safe C)

theorem run_safe (C : Config n Value) (bound : C.faults.card ≤ C.faultBound) (run : Run C) :
    ∀ t, Safe C (run.state t) := run.invariant (initial_safe C) (step_safe C bound)

theorem run_extends (C : Config n Value) (run : Run C) {t u : ℕ} (le : t ≤ u) : Extends (run.state t) (run.state u) := by
  induction u, le using Nat.le_induction with
  | base => exact Extends.refl _
  | succ u le ih =>
    rw [run.step_eq]
    exact ih.trans (step_extends C _ _)

theorem cross_time_agreement (C : Config n Value) (resilient : Resilient C) (run : Run C) :
    Properties.Agreement (↑(honest C) : Set (Fin n)) (fun s i => s.delivered i) run.state := by
  intro t u i _ j _ v w hv hw
  have left := (run_extends C run (Nat.le_max_left t u)).delivered i v hv
  have right := (run_extends C run (Nat.le_max_right t u)).delivered j w hw
  exact agreement C resilient _ (run_safe C resilient.1 run _) i j v w left right
end Dovetail.Consensus.ReliableBroadcast
