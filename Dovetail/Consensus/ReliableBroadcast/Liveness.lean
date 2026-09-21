import Dovetail.Consensus.ReliableBroadcast.Safety

/-! Validity and totality under per-task weak fairness. Only authenticated
honest-to-honest messages and enabled honest local transitions must progress.
No faulty sender, READY quorum, decision, or fixed delivery schedule is assumed. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value]

abbrev Fair {C : Config n Value} (run : Run C) := run.WeakFair (Enabled C)

theorem eventually_receive (C : Config n Value) (run : Run C) (fair : Fair run)
    (t : ℕ) (i : Fin n) (m : Message n Value) (receiver_honest : i ∉ C.faults)
    (sender_honest : m.sender ∉ C.faults) (sent : Sent C (run.state t) m) :
    ∃ u, t ≤ u ∧ m ∈ (run.state u).inbox i := by
  apply run.progress_of_persistent fair (.receive i m) t (fun s => m ∈ s.inbox i)
  · intro u hu missing
    exact ⟨receiver_honest, sender_honest, (run_extends C run hu).sent sent, missing⟩
  · intro s a hm
    exact (step_extends C s a).inbox i hm
  · intro s enabled
    simp [step, enabled.2.2.1]

theorem eventually_receive_set (C : Config n Value) (run : Run C) (fair : Fair run)
    (t : ℕ) (i : Fin n) (nodes : Finset (Fin n)) (p : Phase) (v : Value)
    (receiver_honest : i ∉ C.faults) (senders_honest : ∀ j ∈ nodes, j ∉ C.faults)
    (sent : ∀ j ∈ nodes, Sent C (run.state t) (message C j p v)) :
    ∃ u, t ≤ u ∧ nodes ⊆ voters C (run.state u) i p v := by
  obtain ⟨u, hu, received⟩ := Protocol.Async.Execution.collect nodes
    (fun j u => message C j p v ∈ (run.state u).inbox i) t
    (fun _ _ _ _ le hm => (run_extends C run le).inbox i hm)
    (fun j hj => eventually_receive C run fair t i (message C j p v)
      receiver_honest (senders_honest j hj) (sent j hj))
  exact ⟨u, hu, fun j hj => (mem_voters ..).mpr (received j hj)⟩

theorem eventually_start (C : Config n Value) (run : Run C) (fair : Fair run)
    (sender_honest : C.sender ∉ C.faults) (valid : C.valid C.input = true) :
    ∃ t, (run.state t).started = true := by
  obtain ⟨t, _, ht⟩ := run.progress_of_persistent fair .start 0 (fun s => s.started = true)
    (fun u _ missing => ⟨sender_honest, Bool.eq_false_iff.mpr missing, valid⟩)
    (fun s a h => (step_extends C s a).started h)
    (fun s h => by dsimp [Enabled] at h; simp [step, h])
  exact ⟨t, ht⟩

theorem eventually_echo (C : Config n Value) (resilient : Resilient C) (run : Run C) (fair : Fair run)
    (sender_honest : C.sender ∉ C.faults) (valid : C.valid C.input = true)
    (t : ℕ) (i : Fin n) (hi : i ∉ C.faults)
    (received : message C C.sender .init C.input ∈ (run.state t).inbox i) :
    ∃ u, t ≤ u ∧ (run.state u).echoed i = some C.input := by
  apply run.progress_of_persistent fair (.echo i C.input) t (fun s => s.echoed i = some C.input)
  · intro u hu missing
    have empty : (run.state u).echoed i = none := by
      cases old : (run.state u).echoed i with
      | none => rfl
      | some v =>
        have same := (run_safe C resilient.1 run u).echo_origin i v old sender_honest
        subst v
        exact (missing old).elim
    exact ⟨hi, empty, valid, (run_extends C run hu).inbox i received⟩
  · intro s a hv
    exact (step_extends C s a).echoed i C.input hv
  · intro s enabled
    dsimp [Enabled] at enabled
    simp [step, enabled]

theorem eventually_ready (C : Config n Value) (resilient : Resilient C) (run : Run C) (fair : Fair run)
    (t : ℕ) (i : Fin n) (v : Value) (hi : i ∉ C.faults) (valid : C.valid v = true)
    (origin : EchoQuorum C (run.state t) v)
    (trigger : n - C.faultBound ≤ (voters C (run.state t) i .echo v).card ∨
      C.faultBound + 1 ≤ (voters C (run.state t) i .ready v).card) :
    ∃ u, t ≤ u ∧ (run.state u).readied i = some v := by
  apply run.progress_of_persistent fair (.ready i v) t (fun s => s.readied i = some v)
  · intro u hu missing
    have current_origin : EchoQuorum C (run.state u) v :=
      origin.trans (Finset.card_le_card ((run_extends C run hu).senders .echo v))
    have empty : (run.state u).readied i = none := by
      cases old : (run.state u).readied i with
      | none => rfl
      | some w =>
        have same := echo_quorum_unique C resilient (run.state u)
          ((run_safe C resilient.1 run u).ready_origin i w old) current_origin
        subst w
        exact (missing old).elim
    refine ⟨hi, empty, valid, ?_⟩
    rcases trigger with echoes | readies
    · exact Or.inl (echoes.trans (Finset.card_le_card ((run_extends C run hu).voters i .echo v)))
    · exact Or.inr (readies.trans (Finset.card_le_card ((run_extends C run hu).voters i .ready v)))
  · intro s a hv
    exact (step_extends C s a).readied i v hv
  · intro s enabled
    dsimp [Enabled] at enabled
    simp [step, enabled]

theorem eventually_deliver (C : Config n Value) (resilient : Resilient C) (run : Run C) (fair : Fair run)
    (t : ℕ) (i : Fin n) (v : Value) (hi : i ∉ C.faults) (valid : C.valid v = true)
    (trigger : 2 * C.faultBound + 1 ≤ (voters C (run.state t) i .ready v).card) :
    ∃ u, t ≤ u ∧ (run.state u).delivered i = some v := by
  have many := trigger.trans (Finset.card_le_card (voters_subset_senders (run_safe C resilient.1 run t) i .ready v))
  have origin : EchoQuorum C (run.state t) v := relay_has_origin resilient.1 (run_safe C resilient.1 run t) v (by omega)
  apply run.progress_of_persistent fair (.deliver i v) t (fun s => s.delivered i = some v)
  · intro u hu missing
    have current_origin : EchoQuorum C (run.state u) v :=
      origin.trans (Finset.card_le_card ((run_extends C run hu).senders .echo v))
    have empty : (run.state u).delivered i = none := by
      cases old : (run.state u).delivered i with
      | none => rfl
      | some w =>
        have same := echo_quorum_unique C resilient (run.state u)
          (delivered_echo_quorum resilient.1 (run_safe C resilient.1 run u) old) current_origin
        subst w
        exact (missing old).elim
    exact ⟨hi, empty, valid, trigger.trans (Finset.card_le_card ((run_extends C run hu).voters i .ready v))⟩
  · intro s a hv
    exact (step_extends C s a).delivered i v hv
  · intro s enabled
    dsimp [Enabled] at enabled
    simp [step, enabled]

omit [DecidableEq Value] in
theorem honest_ready_sends (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value)
    (hi : i ∉ C.faults) (ready : s.readied i = some v) : Sent C s (message C i .ready v) := by
  simp [Sent, message, hi, ready]

theorem all_ready_deliver (C : Config n Value) (resilient : Resilient C) (run : Run C) (fair : Fair run)
    (t : ℕ) (v : Value) (valid : C.valid v = true)
    (ready : ∀ i ∈ honest C, (run.state t).readied i = some v) :
    ∃ u, t ≤ u ∧ ∀ i ∈ honest C, (run.state u).delivered i = some v := by
  apply Protocol.Async.Execution.collect (honest C) (fun i u => (run.state u).delivered i = some v) t
  · intro i _ u w huw hv
    exact (run_extends C run huw).delivered i v hv
  · intro i hi
    obtain ⟨u, hu, inbox⟩ := eventually_receive_set C run fair t i (honest C) .ready v
      ((mem_honest ..).mp hi) (fun j hj => (mem_honest ..).mp hj)
      (fun j hj => honest_ready_sends C _ j v ((mem_honest ..).mp hj) (ready j hj))
    have enough : 2 * C.faultBound + 1 ≤ (honest C).card := by
      rw [honest_card]
      obtain ⟨h₁, h₂⟩ := resilient
      omega
    obtain ⟨w, hw, delivered⟩ := eventually_deliver C resilient run fair u i v
      ((mem_honest ..).mp hi) valid (enough.trans (Finset.card_le_card inbox))
    exact ⟨w, hu.trans hw, delivered⟩

/-- A valid honest broadcast reaches every honest participant, even when every
faulty participant is silent. The theorem has no bound on asynchronous delays. -/
theorem validity (C : Config n Value) (resilient : Resilient C) (run : Run C) (fair : Fair run)
    (sender_honest : C.sender ∉ C.faults) (valid : C.valid C.input = true) :
    ∃ t, ∀ i ∈ honest C, (run.state t).delivered i = some C.input := by
  obtain ⟨t, started⟩ := eventually_start C run fair sender_honest valid
  have sent : Sent C (run.state t) (message C C.sender .init C.input) := by
    simp [Sent, message, sender_honest, started]
  obtain ⟨u, _, echoed⟩ := Protocol.Async.Execution.collect (honest C)
    (fun i u => (run.state u).echoed i = some C.input) t
    (fun i _ _ _ le hv => (run_extends C run le).echoed i C.input hv) (by
      intro i hi
      obtain ⟨a, ha, received⟩ := eventually_receive C run fair t i _ ((mem_honest ..).mp hi) sender_honest sent
      obtain ⟨b, hb, echoed⟩ := eventually_echo C resilient run fair sender_honest valid a i ((mem_honest ..).mp hi) received
      exact ⟨b, ha.trans hb, echoed⟩)
  have sent_echo : ∀ i ∈ honest C, Sent C (run.state u) (message C i .echo C.input) := by
    intro i hi
    simp [Sent, message, (mem_honest ..).mp hi, echoed i hi]
  have enough : n - C.faultBound ≤ (honest C).card := by
    rw [honest_card]
    exact Nat.sub_le_sub_left resilient.1 n
  have origin : EchoQuorum C (run.state u) C.input :=
    enough.trans (Finset.card_le_card (fun i hi => (mem_senders ..).mpr (sent_echo i hi)))
  obtain ⟨w, _, ready⟩ := Protocol.Async.Execution.collect (honest C)
    (fun i w => (run.state w).readied i = some C.input) u
    (fun i _ _ _ le hv => (run_extends C run le).readied i C.input hv) (by
      intro i hi
      obtain ⟨a, ha, echoes⟩ := eventually_receive_set C run fair u i (honest C) .echo C.input
        ((mem_honest ..).mp hi) (fun j hj => (mem_honest ..).mp hj) sent_echo
      obtain ⟨b, hb, ready⟩ := eventually_ready C resilient run fair a i C.input ((mem_honest ..).mp hi) valid
        (origin.trans (Finset.card_le_card ((run_extends C run ha).senders .echo C.input)))
        (Or.inl (enough.trans (Finset.card_le_card echoes)))
      exact ⟨b, ha.trans hb, ready⟩)
  obtain ⟨z, _, delivered⟩ := all_ready_deliver C resilient run fair w C.input valid ready
  exact ⟨z, delivered⟩

/-- If ONE honest node delivers, ALL honest nodes eventually deliver that same
value, even when the original sender equivocates or stops sending forever. -/
theorem totality (C : Config n Value) (resilient : Resilient C) (run : Run C) (fair : Fair run)
    (t : ℕ) (i : Fin n) (v : Value) (delivered : (run.state t).delivered i = some v) :
    ∃ u, t ≤ u ∧ ∀ j ∈ honest C, (run.state u).delivered j = some v := by
  let seed := senders C (run.state t) .ready v \ C.faults
  have seed_honest : ∀ j ∈ seed, j ∉ C.faults := fun _ hj => (Finset.mem_sdiff.mp hj).2
  have seed_sent : ∀ j ∈ seed, Sent C (run.state t) (message C j .ready v) :=
    fun _ hj => (mem_senders ..).mp (Finset.mem_sdiff.mp hj).1
  have enough : C.faultBound + 1 ≤ seed.card := by
    have quorum := (run_safe C resilient.1 run t).delivered_origin i v delivered
    have partition := Finset.card_sdiff_add_card_inter (senders C (run.state t) .ready v) C.faults
    have overlap := Finset.card_le_card (Finset.inter_subset_right (s₁ := senders C (run.state t) .ready v) (s₂ := C.faults))
    dsimp [ReadyQuorum] at quorum
    dsimp [seed]
    have bound := resilient.1
    omega
  have origin := delivered_echo_quorum resilient.1 (run_safe C resilient.1 run t) delivered
  have valid := (run_safe C resilient.1 run t).delivered_valid i v delivered
  obtain ⟨u, hu, ready⟩ := Protocol.Async.Execution.collect (honest C)
    (fun j u => (run.state u).readied j = some v) t
    (fun j _ _ _ le hv => (run_extends C run le).readied j v hv) (by
      intro j hj
      obtain ⟨a, ha, received⟩ := eventually_receive_set C run fair t j seed .ready v
        ((mem_honest ..).mp hj) seed_honest seed_sent
      obtain ⟨b, hb, ready⟩ := eventually_ready C resilient run fair a j v ((mem_honest ..).mp hj) valid
        (origin.trans (Finset.card_le_card ((run_extends C run ha).senders .echo v)))
        (Or.inr (enough.trans (Finset.card_le_card received)))
      exact ⟨b, ha.trans hb, ready⟩)
  obtain ⟨w, hw, all⟩ := all_ready_deliver C resilient run fair u v valid ready
  exact ⟨w, hu.trans hw, all⟩
end Dovetail.Consensus.ReliableBroadcast
