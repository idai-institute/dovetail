import Dovetail.Protocol.Async.Scheduler
import Mathlib.Data.Nat.Pairing

/-! A dovetailing scheduler for a countable, potentially infinite task space.
Every enumerated task is revisited arbitrarily late. This is an existence and
reference-execution construction, not a bound on scheduling latency. -/
namespace Dovetail.Protocol.Async
variable {State Action : Type}

def dovetail (enumerate : ℕ → Action) (time : ℕ) : Action := enumerate (Nat.unpair time).2

theorem dovetail_recurs (enumerate : ℕ → Action) (index start : ℕ) :
    ∃ time, start ≤ time ∧ dovetail enumerate time = enumerate index := by
  exact ⟨Nat.pair start index, Nat.left_le_pair _ _, by simp [dovetail, Nat.unpair_pair]⟩

theorem dovetail_fair (initial : State) (step : State → Action → State)
    (enumerate : ℕ → Action) (enabled : State → Action → Prop)
    (complete : ∀ s a, enabled s a → ∃ index, enumerate index = a) :
    (Execution.ofSchedule initial step (dovetail enumerate)).WeakFair enabled := by
  intro a start continuous
  obtain ⟨index, eq⟩ := complete _ a (continuous start (le_refl _))
  obtain ⟨time, late, taken⟩ := dovetail_recurs enumerate index start
  exact ⟨time, late, taken.trans eq⟩
end Dovetail.Protocol.Async
