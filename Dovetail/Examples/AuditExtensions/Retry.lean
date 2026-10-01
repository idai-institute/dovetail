import Dovetail.Refinement.FairService

/-! A write/retry/commit abstraction. Crashes and retries preserve durable state;
completion requires a retry rank or explicit fairness. This is a transition
model of durable commits, not a filesystem implementation or a disk assumption. -/
namespace Dovetail.Examples.AuditExtensions.Retry

abbrev State := ℕ × ℕ -- durable commits, pending retry budget

def step (reset : ℕ) (s t : State) : Prop :=
  (s.2 = 0 ∧ t = (s.1 + 1, reset)) ∨ (0 < s.2 ∧ t = (s.1, s.2 - 1))

def ranked (reset : ℕ) : StutteringSimulation.Ranked
    (cInit := fun s : State => s.1 = 0) (cStep := step reset)
    (aInit := fun s : ℕ => s = 0) (aStep := fun s t => t = s + 1) where
  project := Prod.fst
  initial _ h := h
  step s t h := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  rank := Prod.snd
  progress s t h := by
    rcases h with ⟨_, rfl⟩ | ⟨positive, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, by simp only; omega⟩

/-- Crash/recovery can delay a write without undoing a durable commit. -/
def crashingStep (reset : ℕ) (s t : State) : Prop := step reset s t ∨ t = s

def simulation (reset : ℕ) : StutteringSimulation
    (fun s : State => s.1 = 0) (crashingStep reset)
    (fun s : ℕ => s = 0) (fun s t => t = s + 1) where
  project := Prod.fst
  initial _ h := h
  step s t h := by
    rcases h with h | rfl
    · exact (ranked reset).step s t h
    · exact Or.inr rfl

/-- Fair recovery allows unbounded but finite stretches of crashes/retries. -/
theorem fair_completion (reset : ℕ) {ρ : Trace State}
    (execution : Temporal.Execution (fun s : State => s.1 = 0) (crashingStep reset) ρ)
    (fair : ∀ start, ∃ offset, step reset (ρ (start + offset)) (ρ (start + offset + 1))) :
    Temporal.Eventually (fun s : State => 0 < s.1) ρ := by
  have progress := (ranked reset).progress_when_serviced execution fair
  obtain ⟨finish, _, _, advances⟩ := progress 0
  exact ⟨finish, by change (ρ finish).1 = (ρ 0).1 + 1 at advances; omega⟩

theorem retry_cost (reset cost : ℕ) {ρ : Trace State}
    (execution : Temporal.Execution (fun s : State => s.1 = 0) (step reset) ρ) (start : ℕ) :
    ∃ finish, (ρ finish).1 = (ρ start).1 + 1 ∧
      (finish - start) * cost ≤ ((ρ start).2 + 1) * cost := by
  obtain ⟨finish, advance, bound⟩ := (ranked reset).cost_to_advance execution start cost
  exact ⟨finish, advance.2.2, bound⟩

def foreverRetry : Trace State := fun _ => (0, 1)

theorem foreverRetry_execution (reset : ℕ) :
    Temporal.Execution (fun s : State => s.1 = 0) (crashingStep reset) foreverRetry :=
  ⟨rfl, fun _ => Or.inr rfl⟩

theorem foreverRetry_safe : Temporal.Always (fun s : State => s.1 = 0) foreverRetry := fun _ => rfl

theorem foreverRetry_no_completion :
    ¬ Temporal.Eventually (fun s : State => 0 < s.1) foreverRetry := by
  rintro ⟨t, ht⟩
  exact Nat.lt_irrefl 0 ht

theorem foreverRetry_no_progress (reset : ℕ) : ¬ (simulation reset).Progress foreverRetry := by
  intro h
  obtain ⟨finish, _, _, impossible⟩ := h 0
  simp [simulation, foreverRetry] at impossible
end Dovetail.Examples.AuditExtensions.Retry
