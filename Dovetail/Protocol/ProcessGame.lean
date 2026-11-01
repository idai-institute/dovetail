import Dovetail.Protocol.Process

noncomputable section
namespace Dovetail.Protocol.Processes
open scoped Classical
variable {n : ℕ} (A : Arena n) {Memory : Fin n → Type}

abbrev game (θ : A.Types) (η : A.Environment) (schedule : A.Activation)
    (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i)) :
    StrategicGame (Fin n) where
  Strategy i := Process (A.PrivateType i) (A.View i) (A.Action i) (Memory i)
  payoff programs i := (A.controllerGame θ η schedule horizon utility integrable).payoff
    (compile A schedule programs) i

/-- Payoffs are expectations of the source program's execution law. -/
theorem payoff_execution (θ : A.Types) (η : A.Environment) (schedule : A.Activation)
    (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i))
    (programs : Profile A Memory) (i : Fin n) :
    (game A θ η schedule horizon utility integrable).payoff programs i =
      ∑' w, (run A θ programs η schedule horizon w).toReal * utility w.1 i := by
  rw [execution_agreement]
  rfl

theorem game_payoff (θ : A.Types) (η : A.Environment) (schedule : A.Activation)
    (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i))
    (programs : Profile A Memory) (i : Fin n) :
    (game A θ η schedule horizon utility integrable).payoff programs i =
      (A.controllerGame θ η schedule horizon utility integrable).payoff
        (compile A schedule programs) i := rfl

theorem nash_iff (θ : A.Types) (η : A.Environment) (schedule : A.Activation)
    (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ (σ : A.ControllerProfile Memory) i,
      Summable (fun w => (A.runControllers θ σ η schedule horizon w).toReal * utility w.1 i))
    (programs : Profile A Memory) :
    (game A θ η schedule horizon utility integrable).Nash programs ↔
      (A.controllerGame θ η schedule horizon utility integrable).Nash (compile A schedule programs) := by
  constructor
  · intro equilibrium i attack
    obtain ⟨deviation, eq⟩ := all_deviations A schedule i attack
    have h := equilibrium i deviation
    rw [game_payoff, game_payoff, StrategicGame.change_eq_update, compile_update, eq] at h
    rw [StrategicGame.change_eq_update]
    exact h
  · intro equilibrium i deviation
    rw [game_payoff, game_payoff, StrategicGame.change_eq_update, compile_update]
    have h := equilibrium i (deviation.compile (schedule.idle i))
    rw [StrategicGame.change_eq_update] at h
    exact h
end Dovetail.Protocol.Processes
