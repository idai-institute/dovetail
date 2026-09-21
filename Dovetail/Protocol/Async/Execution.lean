import Dovetail.Temporal
import Mathlib.Data.Finset.Max

/-! Labeled asynchronous executions. Schedulers are arbitrary infinite command
sequences, including sequences chosen adaptively from the entire past. Fairness
is a separate, explicit restriction on scheduling; it is never needed for safety.
No probability distribution or memoryless environment is imposed. -/
namespace Dovetail.Protocol.Async

structure Execution {State Action : Type} (initial : State) (step : State → Action → State) where
  state : ℕ → State
  action : ℕ → Action
  initial_eq : state 0 = initial
  step_eq : ∀ t, state (t + 1) = step (state t) (action t)

namespace Execution
variable {State Action : Type} {initial : State} {step : State → Action → State}

def ofSchedule (initial : State) (step : State → Action → State) (schedule : ℕ → Action) :
    Execution initial step where
  state := Nat.rec initial (fun t s => step s (schedule t))
  action := schedule
  initial_eq := rfl
  step_eq _ := rfl

theorem invariant (run : Execution initial step) {I : State → Prop}
    (start : I initial) (preserved : ∀ s a, I s → I (step s a)) : ∀ t, I (run.state t) := by
  intro t
  induction t with
  | zero => simpa only [run.initial_eq] using start
  | succ t ih => rw [run.step_eq]; exact preserved _ _ ih

/-- Every continuously enabled *honest* task is eventually scheduled. The caller
chooses which tasks are enabled; in particular this need not schedule faulty sends. -/
def WeakFair (run : Execution initial step) (enabled : State → Action → Prop) : Prop :=
  ∀ a t, (∀ u, t ≤ u → enabled (run.state u) a) → ∃ u, t ≤ u ∧ run.action u = a

/-- Progress from an actual enabled transition, rather than assuming the desired
protocol outcome as a fairness premise. -/
theorem progress (run : Execution initial step) {enabled : State → Action → Prop}
    (fair : run.WeakFair enabled) (a : Action) (t : ℕ) (done : State → Prop)
    (pending : ∀ u, t ≤ u → ¬ done (run.state u) → enabled (run.state u) a)
    (effect : ∀ u, t ≤ u → run.action u = a → done (run.state (u + 1))) :
    ∃ u, t ≤ u ∧ done (run.state u) := by
  by_contra h
  have absent : ∀ u, t ≤ u → ¬ done (run.state u) := by
    intro u hu hd
    exact h ⟨u, hu, hd⟩
  obtain ⟨u, hu, taken⟩ := fair a t (fun u hu => pending u hu (absent u hu))
  exact h ⟨u + 1, by omega, effect u hu taken⟩

theorem progress_of_persistent (run : Execution initial step) {enabled : State → Action → Prop}
    (fair : run.WeakFair enabled) (a : Action) (t : ℕ) (done : State → Prop)
    (pending : ∀ u, t ≤ u → ¬ done (run.state u) → enabled (run.state u) a)
    (persistent : ∀ s b, done s → done (step s b))
    (effect : ∀ s, enabled s a → done (step s a)) :
    ∃ u, t ≤ u ∧ done (run.state u) := by
  apply run.progress fair a t done pending
  intro u hu taken
  rw [run.step_eq, taken]
  by_cases hd : done (run.state u)
  · exact persistent _ a hd
  · exact effect _ (pending u hu hd)

/-- Finitely many persistent eventual facts can be collected at one common time.
This is the missing step between per-message fairness and an actual quorum. -/
theorem collect {Index : Type} (indices : Finset Index) (P : Index → ℕ → Prop) (t : ℕ)
    (persistent : ∀ i ∈ indices, ∀ u v, u ≤ v → P i u → P i v)
    (eventual : ∀ i ∈ indices, ∃ u, t ≤ u ∧ P i u) :
    ∃ u, t ≤ u ∧ ∀ i ∈ indices, P i u := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact ⟨t, le_refl _, by simp⟩
  | @insert i rest fresh ih =>
    obtain ⟨u, hu, pu⟩ := eventual i (Finset.mem_insert_self _ _)
    obtain ⟨v, hv, pv⟩ := ih
      (fun j hj => persistent j (Finset.mem_insert_of_mem hj))
      (fun j hj => eventual j (Finset.mem_insert_of_mem hj))
    refine ⟨max u v, le_trans hu (le_max_left _ _), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact persistent j (Finset.mem_insert_self _ _) u _ (le_max_left _ _) pu
    · exact persistent j (Finset.mem_insert_of_mem hj) v _ (le_max_right _ _) (pv j hj)
end Execution
end Dovetail.Protocol.Async
