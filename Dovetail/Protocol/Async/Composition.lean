import Dovetail.Protocol.Async.Execution

/-! Interleaving composition with a single shared processor: one component takes
one step, every other component stutters. Fairness is stated on tagged tasks, so
fairness of the processor alone is not mistaken for fairness of every session. -/
namespace Dovetail.Protocol.Async
namespace Composition
variable {Index State Action : Type} [DecidableEq Index]
variable (initial : Index → State) (step : Index → State → Action → State)

def transition (s : Index → State) (task : Index × Action) : Index → State :=
  Function.update s task.1 (step task.1 (s task.1) task.2)

abbrev Run := Execution initial (transition step)

variable {initial step}

def project (idle : Action) (idle_step : ∀ i s, step i s idle = s)
    (run : Run initial step) (i : Index) : Execution (initial i) (step i) where
  state t := run.state t i
  action t := if (run.action t).1 = i then (run.action t).2 else idle
  initial_eq := congrFun run.initial_eq i
  step_eq t := by
    rw [run.step_eq]
    simp only [transition]
    by_cases h : (run.action t).1 = i
    · rw [h]; simp
    · simp [h, Ne.symm h, idle_step]

/-- Cross-session interleaving cannot invalidate any single-session invariant. -/
theorem invariant (P : Index → State → Prop) (start : ∀ i, P i (initial i))
    (preserved : ∀ i s a, P i s → P i (step i s a))
    (run : Run initial step) : ∀ t i, P i (run.state t i) := by
  apply run.invariant (I := fun s => ∀ i, P i (s i))
  · exact start
  · intro s a hs i
    by_cases h : i = a.1
    · subst i; simp only [transition, Function.update_self]; exact preserved _ _ _ (hs _)
    · simpa [transition, h] using hs i

/-- Other sessions consume arbitrarily many steps, provided continuously enabled
work for this session is not starved. No fixed relative speed is assumed. -/
theorem fair_project (enabled : Index → State → Action → Prop)
    (idle : Action) (idle_step : ∀ i s, step i s idle = s)
    (run : Run initial step)
    (fair : run.WeakFair (fun s task => enabled task.1 (s task.1) task.2)) (i : Index) :
    (project idle idle_step run i).WeakFair (enabled i) := by
  intro a t h
  obtain ⟨u, hu, taken⟩ := fair (i, a) t h
  exact ⟨u, hu, by simp [project, taken]⟩

end Composition
end Dovetail.Protocol.Async
