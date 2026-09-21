import Dovetail.Consensus.ReliableBroadcast.Schedules

/-! Infinite counterexamples delimit the guarantees: fair silence by a faulty
source is permitted, and fairness imposes no finite wall-clock deadline. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value]

def idleRun (C : Config n Value) : Run C where
  state _ := initial
  action _ := .idle
  initial_eq := rfl
  step_eq _ := rfl

theorem silent_sender_no_enabled (C : Config n Value) (resilient : Resilient C)
    (sender_faulty : C.sender ∈ C.faults) (a : Action n Value) : ¬ Enabled C initial a := by
  have positive : 0 < n - C.faultBound := by have := resilient.2; omega
  cases a with
  | start => simp [Enabled, StartEnabled, sender_faulty]
  | inject _ => simp [Enabled]
  | idle => simp [Enabled]
  | echo i v => simp [Enabled, EchoEnabled, initial]
  | ready i v => simp [Enabled, ReadyEnabled, voters, initial, Nat.not_le.mpr positive]
  | deliver i v => simp [Enabled, DeliverEnabled, voters, initial]
  | receive i m =>
    intro enabled
    have honest := enabled.2.1
    have sent := enabled.2.2.1
    unfold Sent at sent
    simp only [if_neg honest] at sent
    cases phase : m.phase <;> simp [phase, initial] at sent

/-- Reliable broadcast is not consensus and does not force a malicious source
to supply a value. This is an actual fair infinite execution without delivery. -/
theorem faulty_sender_fair_silence (C : Config n Value) (resilient : Resilient C)
    (sender_faulty : C.sender ∈ C.faults) :
    Fair (idleRun C) ∧ ∀ t i, ((idleRun C).state t).delivered i = none := by
  constructor
  · intro a t enabled
    exact (silent_sender_no_enabled C resilient sender_faulty a (enabled t (le_refl _))).elim
  · intros; rfl

section Finite
variable [Fintype Value]

noncomputable def delayedSchedule (C : Config n Value) (delay : ℕ) (t : ℕ) : Action n Value :=
  if t < delay then .idle else Protocol.Async.roundRobin (tasks C) (tasks_nonempty C) (t - delay)

noncomputable def delayedRun (C : Config n Value) (delay : ℕ) : Run C :=
  Protocol.Async.Execution.ofSchedule initial (step C) (delayedSchedule C delay)

theorem delayedRun_fair (C : Config n Value) (delay : ℕ) : Fair (delayedRun C delay) := by
  intro a t enabled
  obtain ⟨u, hu, taken⟩ := Protocol.Async.roundRobin_recurs (tasks C) (tasks_nonempty C) a
    (tasks_complete C _ a (enabled t (le_refl _))) t
  refine ⟨u + delay, by omega, ?_⟩
  change delayedSchedule C delay (u + delay) = a
  simpa [delayedSchedule, Nat.not_lt.mpr (Nat.le_add_left delay u)] using taken

theorem delayedRun_initial (C : Config n Value) (delay t : ℕ) (early : t ≤ delay) :
    (delayedRun C delay).state t = initial := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [(delayedRun C delay).step_eq, ih (by omega)]
    have action : (delayedRun C delay).action t = .idle := by
      change delayedSchedule C delay t = .idle
      simp [delayedSchedule, show t < delay by omega]
    rw [action]
    rfl

/-- For EVERY proposed finite deadline there is a fair execution with no result
by that deadline. This does not contradict eventual delivery. -/
theorem no_uniform_deadline (C : Config n Value) (deadline : ℕ) :
    ∃ run : Run C, Fair run ∧ ∀ i, (run.state deadline).delivered i = none := by
  exact ⟨delayedRun C deadline, delayedRun_fair C deadline,
    fun i => by rw [delayedRun_initial C deadline deadline (le_refl _)]; rfl⟩
end Finite
end Dovetail.Consensus.ReliableBroadcast
