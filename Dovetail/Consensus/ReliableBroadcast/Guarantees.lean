import Dovetail.Consensus.ReliableBroadcast.Liveness

/-! Integrity, external validity, local equivocation evidence and communication
budget. These results are separate from eventual delivery. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value]

/-- Even a faulty source must actually authenticate INIT(v) before honest
recipients can deliver v. Relays cannot fabricate a broadcast in its name. -/
theorem no_fabrication (C : Config n Value) (resilient : Resilient C) (s : State n Value) (safe : Safe C s)
    (i : Fin n) (v : Value) (delivered : s.delivered i = some v) :
    Sent C s (message C C.sender .init v) := by
  have quorum := delivered_echo_quorum resilient.1 safe delivered
  obtain ⟨j, hj, honest⟩ := exists_honest C (senders C s .echo v) (by
    dsimp [EchoQuorum] at quorum
    obtain ⟨h₁, h₂⟩ := resilient
    omega)
  exact safe.echo_source j v (honest_echo honest ((mem_senders ..).mp hj))

/-- Local evidence, available in an actual inbox, never falsely accuses an
honest identity. Authenticated channels provide receiver-local evidence, not
transferable cryptographic signatures or a proof that evidence will be received. -/
theorem equivocation_evidence_sound (C : Config n Value) (s : State n Value) (safe : Safe C s)
    (receiver sender : Fin n) (p : Phase) (v w : Value) (different : v ≠ w)
    (left : message C sender p v ∈ s.inbox receiver)
    (right : message C sender p w ∈ s.inbox receiver) : sender ∈ C.faults := by
  by_contra honest
  have l := safe.authenticated receiver _ left
  have r := safe.authenticated receiver _ right
  cases p with
  | init =>
    dsimp only [Sent, message] at l r
    rw [if_neg honest] at l r
    simp only [true_and] at l r
    exact different (l.2.2.trans r.2.2.symm)
  | echo => exact different (Option.some.inj ((honest_echo honest l).symm.trans (honest_echo honest r)))
  | ready => exact different (Option.some.inj ((honest_ready honest l).symm.trans (honest_ready honest r)))

/-- Number of logical point-to-point transmissions represented by the durable
honest multicast slots, including loopback. Network retries and Byzantine traffic
are deliberately outside this metric. Slots can only be filled once (`step_extends`). -/
def honestTransmissions (C : Config n Value) (s : State n Value) : ℕ :=
  n * ((if s.started then 1 else 0) + ∑ i ∈ honest C,
    ((s.echoed i).toList.length + (s.readied i).toList.length))

omit [DecidableEq Value] in
theorem honest_transmission_bound (C : Config n Value) (s : State n Value) :
    honestTransmissions C s ≤ n * (1 + 2 * (n - C.faults.card)) := by
  have each : ∀ i ∈ honest C, (s.echoed i).toList.length + (s.readied i).toList.length ≤ 2 := by
    intro i _
    cases s.echoed i <;> cases s.readied i <;> simp
  have total := Finset.sum_le_sum each
  have start : (if s.started then 1 else 0) ≤ (1 : ℕ) := by cases s.started <;> decide
  simp only [Finset.sum_const, smul_eq_mul, honest_card] at total
  unfold honestTransmissions
  apply Nat.mul_le_mul_left
  omega

theorem quadratic_transmission_bound (C : Config n Value) (s : State n Value) :
    honestTransmissions C s ≤ 2 * n * n + n := by
  have bound := honest_transmission_bound C s
  have sub : n - C.faults.card ≤ n := Nat.sub_le _ _
  calc
    honestTransmissions C s ≤ n * (1 + 2 * (n - C.faults.card)) := bound
    _ ≤ n * (1 + 2 * n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * n * n + n := by ring
end Dovetail.Consensus.ReliableBroadcast
