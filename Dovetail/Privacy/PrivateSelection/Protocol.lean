import Dovetail.Privacy.PrivateSelection.Rational
import Dovetail.Protocol.PrivateService
import Dovetail.Protocol.Script

/-! A central private selection API, instantiated with exact rational-base
sampling and a persistent query budget. Arbitrary client code may select queries
from previous replies. The database and sampler work space are private; the
entire public log (including query functions and refusals) is protected. -/
noncomputable section
namespace Dovetail.Privacy.PrivateSelection
variable {N k : ℕ} {Record Result : Type} [NeZero k]

abbrev API (Record : Type) (k : ℕ) := Protocol.PrivateService.interface (Query Record k) (Fin k)

abbrev service (tuning : Tuning) (input : Database N Record) (budget : ℕ) : Protocol.Service (API Record k) :=
  Protocol.PrivateService.service (fun input query => rationalAnswer tuning query input) input budget

/-- Quantifies over arbitrary finite adaptive and randomized client programs,
including malicious callers. Both full service log and client result are visible. -/
theorem client_privacy (tuning : Tuning) (budget : ℕ) (client : Protocol.Program (API Record k) Result) :
    Properties.DifferentialPrivacy (Output := Protocol.PrivateService.State (Query Record k) (Fin k) × Result)
      (budget * tuning.epsilon) 0 (adjacent (N := N))
      (fun input => Protocol.Program.run (service tuning input budget) client) :=
  Protocol.PrivateService.run_privacy (adjacent (N := N))
    (fun input query => rationalAnswer tuning query input) tuning.epsilon
    (mul_nonneg (by norm_num) (Real.log_nonneg tuning.base_ge_one))
    (rational_privacy tuning) budget client

/-- Any selected public view of the protected full execution inherits the bound. -/
theorem view_privacy {View : Type} (tuning : Tuning) (budget : ℕ)
    (client : Protocol.Program (API Record k) Result)
    (view : Protocol.PrivateService.State (Query Record k) (Fin k) × Result → View) :
    Properties.DifferentialPrivacy (budget * tuning.epsilon) 0 (adjacent (N := N))
      (fun input => (Protocol.Program.run (service tuning input budget) client).map view) :=
  Properties.differential_postprocess _ _ view _ _ (client_privacy tuning budget client)

/-- The reference server's sampling code is an actual finite-sampling DSL tree.
No privileged state is exposed to the requesting client by this internal tree. -/
def samplerProgram (tuning : Tuning) (query : Query Record k) (input : Database N Record) :
    Protocol.Program (Protocol.commandInterface Unit) (Fin k) :=
  let w := rationalWeights tuning query input
  letI : NeZero (tickets w).length := ⟨ne_of_gt (tickets_positive w (rationalWeights_positive tuning query input))⟩
  .sample (tickets w).length (PMF.uniformOfFintype (Fin (tickets w).length))
    (fun seed => .pure (draw w seed))

theorem sampler_interpreter (tuning : Tuning) (query : Query Record k) (input : Database N Record) :
    (Protocol.Program.run (Protocol.commandService () (fun _ _ => ())) (samplerProgram tuning query input)).map Prod.snd =
      rationalAnswer tuning query input := by
  simp [Protocol.Program.run, Protocol.Program.eval, Protocol.commandService, samplerProgram,
    rationalAnswer, sampled, Sampling.law, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_pure_comp]
  rfl
end Dovetail.Privacy.PrivateSelection
