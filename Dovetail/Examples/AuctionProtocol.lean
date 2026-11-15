import Dovetail.Examples.AuctionControllers
import Dovetail.Examples.AuctionAccounting
import Dovetail.ControllerGame
import Dovetail.BoundedUtility
import Dovetail.Protocol.Verification
import Dovetail.Protocol.Cost
import Mathlib.Probability.Distributions.Uniform

noncomputable section
namespace Dovetail.Examples.Auction
open scoped Classical

/-- Recommended local code uses only its own value and declared view. -/
def honest : arena.Profile := fun _ value observation =>
  PMF.pure (if observation.1 = 0 then .submit 0 value else .silence)

def utility (values : arena.Types) (h : arena.Hist) (i : Player) : ℝ :=
  terminalUtility (values i) (History.current h) i

theorem utility_bounded (values : arena.Types) (h : arena.Hist) (i : Player) :
    |utility values h i| ≤ 3 := by
  have priceBound := price_bounded (reports (History.current h))
  have valueBound : (values i).val ≤ 3 := Nat.le_of_lt_succ (values i).isLt
  unfold utility terminalUtility reportUtility
  split
  · split
    · push_cast
      rw [abs_le]
      have hp : (price (reports (History.current h)) : ℝ) ≤ 3 := by exact_mod_cast priceBound
      have hv : ((values i).val : ℝ) ≤ 3 := by exact_mod_cast valueBound
      have hp0 : (0 : ℝ) ≤ price (reports (History.current h)) := Nat.cast_nonneg _
      have hv0 : (0 : ℝ) ≤ (values i).val := Nat.cast_nonneg _
      constructor <;> linarith
    · norm_num
  · norm_num

def context : OperationalContext arena where
  prior := PMF.uniformOfFintype (Player → Bid)
  environments := {service}
  environments_nonempty := ⟨service, rfl⟩
  horizon := 3
  utility := utility
  outside := fun _ _ => 0
  integrable θ σ η _ i := Probability.bounded_summable (arena.run θ σ η 3)
    (fun h => utility θ h i) 3 (fun h => utility_bounded θ h i)

abbrev verificationModel : Verification.Model 4 :=
  ⟨arena, context, honest,
    "Authenticated fixed bidder identities; sealed binding admission; atomic collectible settlement; enabled service rounds."⟩

theorem derived_ledger_invariant (values : arena.Types) : arena.Invariant values (fun s => ledgerTotal s = 12) :=
  ⟨fun s _ => derived_ledger_identity s, fun _ s _ _ => derived_ledger_identity s⟩

theorem all_memory_derived_ledger_identity {Memory : Player → Type} (values : arena.Types)
    (controllers : arena.ControllerProfile Memory) (environment : arena.Environment)
    (activation : arena.Activation) (time : ℕ) :
    ∀ w ∈ (arena.runControllers values controllers environment activation time).support,
      ledgerTotal (History.current w.1) = 12 :=
  arena.runControllers_invariant values controllers environment activation (derived_ledger_invariant values) time

theorem byzantine_derived_ledger_identity : context.StatefulByzantineCorrect honest 4
    (fun _ => true) (fun _ => .silence) (fun _ ρ => ∀ t, ledgerTotal (History.current (ρ t)) = 12) := by
  refine ⟨context.environments_nonempty, ?_⟩
  intro θ η _ C _ Memory attack ρ run
  exact arena.coalition_invariant_all_paths θ honest η attack _ _ (derived_ledger_invariant θ) run

theorem clock_service (s : State) (a : Player → Action) (before : s.clock < 3) :
    (transition s true a).clock = s.clock + 1 := by
  simp only [transition, Bool.not_true, Bool.false_or, decide_eq_true_eq, if_neg (Nat.not_le.mpr before)]
  split
  · rfl
  · change 3 = s.clock + 1
    omega

theorem clock_run (values : arena.Types) (σ : arena.Profile) (t : ℕ) (ht : t ≤ 3) :
    ∀ h ∈ (arena.run values σ service t).support, (History.current h).clock = t := by
  induction t with
  | zero =>
    intro h hh
    have eq : h = History.start initial := by simpa [Arena.run, arena] using hh
    subst h; rfl
  | succ t ih =>
    intro h hh
    obtain ⟨previous, hp, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    have clock := ih (by omega) previous hp
    obtain ⟨e, he, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    have ee : e = true := by simpa [service] using he
    subst e
    obtain ⟨actions, _, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    have eq : out = (transition (History.current previous) true actions, []) := by simpa [arena] using ho
    rw [History.current_advance, eq]
    simpa [clock] using clock_service (History.current previous) actions (by omega)

/-- The service-level authoring language executes the same auction transition. -/
abbrev roundInterface : Protocol.Interface := ⟨Bool × (Player → Action), fun _ => Unit⟩
abbrev roundService : Protocol.Service roundInterface where
  State := State
  initial := PMF.pure initial
  invoke request s := PMF.pure (transition s request.1 request.2, ())

def executionProgram (plans : Player → Plan) : Protocol.Program roundInterface Unit :=
  .call (true, firstActions plans) (fun _ =>
    .call (true, secondActions plans) (fun _ =>
      .call (true, fun _ => .silence) (fun _ => .pure ())))

theorem interpreter_agreement (plans : Player → Plan) :
    ((executionProgram plans).run roundService).map Prod.fst = PMF.pure (runPlans plans 3) := by
  simp [executionProgram, Protocol.Program.run, Protocol.Program.eval, roundService,
    PMF.pure_bind, PMF.pure_map, firstActions, secondActions, runPlans, transition, initial]

theorem three_service_calls (plans : Player → Plan) :
    ((executionProgram plans).run (roundService.metered (fun _ _ _ => 1))).map (fun out => out.1.2) =
      PMF.pure 3 := by
  simp [executionProgram, Protocol.Program.run, Protocol.Program.eval, Protocol.Service.metered,
    roundService, PMF.pure_map, PMF.pure_bind]

end Dovetail.Examples.Auction
