import Dovetail.Protocol.Async.Execution
import Mathlib.Data.List.FinRange

/-! A constructive witness that finite-task weak fairness is satisfiable. The
scheduler retains its position in a cycle; a stateless Unit-observation scheduler
cannot implement this schedule. -/
namespace Dovetail.Protocol.Async
variable {State Action : Type}

def roundRobin (tasks : List Action) (nonempty : 0 < tasks.length) (t : ℕ) : Action :=
  tasks.get ⟨t % tasks.length, Nat.mod_lt _ nonempty⟩

theorem roundRobin_recurs (tasks : List Action) (nonempty : 0 < tasks.length)
    (a : Action) (member : a ∈ tasks) (t : ℕ) :
    ∃ u, t ≤ u ∧ roundRobin tasks nonempty u = a := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp member
  refine ⟨(t + 1) * tasks.length + i.val, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (t + 1) nonempty
    omega
  · unfold roundRobin
    have mod_eq : ((t + 1) * tasks.length + i.val) % tasks.length = i.val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
    simpa only [mod_eq] using hi

theorem roundRobin_fair (initial : State) (step : State → Action → State)
    (tasks : List Action) (nonempty : 0 < tasks.length) (enabled : State → Action → Prop)
    (complete : ∀ s a, enabled s a → a ∈ tasks) :
    (Execution.ofSchedule initial step (roundRobin tasks nonempty)).WeakFair enabled := by
  intro a t continuously
  obtain ⟨u, hu, taken⟩ := roundRobin_recurs tasks nonempty a (complete _ a (continuously t (le_refl _))) t
  exact ⟨u, hu, taken⟩
end Dovetail.Protocol.Async
