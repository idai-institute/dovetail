import Dovetail.Protocol.ProcessGame
import Dovetail.Protocol.Verification
import Dovetail.BoundedUtility
import Dovetail.IndependentLaws

/-! A reusable operational sealed mechanism. Participants can submit, abstain,
abort, send malformed input or remain silent. One enabled admission round is
followed by one enabled atomic settlement round. The trusted service supplies
privacy/authentication and settlement; applications supply the actual allocation,
payment and utility functions. Every off-protocol action still has a meaning. -/
noncomputable section
namespace Dovetail.Mechanisms
open scoped Classical

inductive Message (Report : Type) where
  | submit (report : Report)
  | abstain | abort | malformed | silence
  deriving DecidableEq, Fintype

inductive Phase where
  | admission | settlement | closed
  deriving DecidableEq

-- keep: Written by hand: Mathlib's derived `Fintype` instance for this enum fails to
-- elaborate under Lean 4.34.1.
instance : Fintype Phase :=
  ⟨{.admission, .settlement, .closed}, fun phase => by cases phase <;> simp⟩

def decode {Report : Type} : Message Report → Option Report
  | .submit report => some report
  | _ => none

structure Sealed (n : ℕ) where
  Private : Type
  Report : Type
  Outcome : Type
  settle : (Fin n → Option Report) → Outcome
  utility : (Fin n → Private) → Outcome → Fin n → ℚ
  recommend : Fin n → Private → Message Report

namespace Sealed
variable {n : ℕ} (M : Sealed n)

structure State where
  phase : Phase
  reports : Fin n → Option M.Report

def initial : M.State := ⟨.admission, fun _ => none⟩

def admit (old : Option M.Report) (action : Message M.Report) : Option M.Report :=
  old.or (decode action)

def transition (s : M.State) (enabled : Bool) (actions : Fin n → Message M.Report) : M.State :=
  if enabled then match s.phase with
    | .admission => ⟨.settlement, fun i => M.admit (s.reports i) (actions i)⟩
    | .settlement => {s with phase := .closed}
    | .closed => s
  else s

def outcome (s : M.State) : Option M.Outcome :=
  if s.phase = .closed then some (M.settle s.reports) else none

def view (s : M.State) (i : Fin n) := (s.phase, s.reports i, M.outcome s)

abbrev arena : Arena n where
  State := M.State
  Event := Unit
  Action := fun _ => Message M.Report
  EnvAction := Bool
  PrivateType := fun _ => M.Private
  View := fun _ => Phase × Option M.Report × Option M.Outcome
  EnvView := Phase
  initial _ := PMF.pure M.initial
  step s enabled actions := PMF.pure (M.transition s enabled actions, [])
  observe i h := M.view (History.current h) i
  envObserve h := (History.current h).phase

def honest : M.arena.Profile := fun i value observed =>
  PMF.pure (if observed.1 = .admission then M.recommend i value else .silence)

def service : M.arena.Environment := fun _ => PMF.pure true

def process (i : Fin n) : Protocol.Process (M.arena.PrivateType i) (M.arena.View i)
    (M.arena.Action i) Unit where
  initial _ := PMF.pure ()
  resume value _ := .observe fun observed =>
    if observed.1 = .admission then .emit (M.recommend i value) () else .wait ()

def activation : M.arena.Activation := ⟨fun _ _ => true, fun _ => .silence⟩

def honestReports (values : Fin n → M.Private) : Fin n → Option M.Report :=
  fun i => decode (M.recommend i (values i))

def finalState (reports : Fin n → Option M.Report) : M.State := ⟨.closed, reports⟩

def terminalUtility (values : Fin n → M.Private) (s : M.State) (i : Fin n) : ℚ :=
  (M.outcome s).elim 0 (fun result => M.utility values result i)

def reportUtility (values : Fin n → M.Private) (reports : Fin n → Option M.Report) (i : Fin n) : ℚ :=
  M.utility values (M.settle reports) i

/-- The entire report-stage deviation, including abstention, not just a bid subset. -/
def Dominant : Prop := ∀ values reports i alternative,
  M.reportUtility values (Function.update reports i alternative) i ≤
    M.reportUtility values (Function.update reports i (M.honestReports values i)) i

/-- Honest utility is at least the normalized zero. Nothing ties zero to what a
    participant gets by abstaining; `AbstentionRational` compares with the
    mechanism's own abstention report instead. -/
def IndividuallyRational : Prop := ∀ values i, 0 ≤ M.reportUtility values (M.honestReports values) i

/-- Participation measured against the in-mechanism abstention report `none`,
    while everyone else reports honestly. A mechanism that pays abstainers more
    than participants fails this, even when it is `IndividuallyRational`. An
    abstainer is still settled by the mechanism; leaving the player set entirely
    is not modeled. -/
def AbstentionRational : Prop := ∀ values i,
  M.reportUtility values (Function.update (M.honestReports values) i none) i ≤
    M.reportUtility values (M.honestReports values) i

/-- Dominant truthful reporting gives at least the payoff from abstaining against honest reports. -/
theorem dominant_abstentionRational (h : M.Dominant) : M.AbstentionRational := by
  intro values i
  simpa only [Function.update_eq_self] using h values (M.honestReports values) i none

theorem report_binds (report : M.Report) (action : Message M.Report) :
    M.admit (some report) action = some report := rfl

theorem closed_final (s : M.State) (closed : s.phase = .closed) (enabled : Bool)
    (actions : Fin n → Message M.Report) : M.transition s enabled actions = s := by
  cases enabled <;> simp [transition, closed]

theorem two_rounds (first second : Fin n → Message M.Report) :
    M.transition (M.transition M.initial true first) true second =
      M.finalState (fun i => decode (first i)) := rfl

theorem honest_law (values : M.arena.Types) :
    (M.arena.run values M.honest M.service 2).map History.current =
      PMF.pure (M.finalState (M.honestReports values)) := by
  simp [Arena.run, Arena.next, arena, honest, service, independent_pure,
    PMF.pure_bind, PMF.pure_map, PMF.map_comp, Function.comp_def,
    transition, initial, finalState, honestReports, view, outcome, admit,
    History.current, History.start, History.advance]
  rfl

theorem process_law (values : M.arena.Types) :
    (Protocol.Processes.run M.arena values M.process M.service M.activation 2).map
      (fun w => History.current w.1) = PMF.pure (M.finalState (M.honestReports values)) := by
  simp [Protocol.Processes.run, Protocol.Processes.next, process, activation,
    Protocol.Local.eval, arena, service, independent_pure, PMF.pure_bind,
    PMF.pure_map, PMF.map_comp, Function.comp_def, transition, initial,
    finalState, honestReports, view, outcome, admit, History.current, History.start, History.advance]
  rfl

def Admitted (values : Fin n → M.Private) (C : Set (Fin n)) (s : M.State) : Prop :=
  ∀ j, j ∉ C → s.reports j = M.honestReports values j

/-- The actual coalition execution is projected to the state, not replaced by a
synthetic report mixture. Honest reports bind in the first enabled round. -/
theorem coalition_settled {C : Set (Fin n)} {Memory : Type} (values : M.arena.Types)
    (attack : M.arena.CoalitionPolicy C Memory) :
    ∀ w ∈ (M.arena.runCoalition values M.honest M.service attack (fun _ => true)
      (fun _ => .silence) 2).support,
      (History.current w.1).phase = .closed ∧ M.Admitted values C (History.current w.1) := by
  intro w hw
  obtain ⟨w1, hw1, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨w0, hw0, hw1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw1
  simp only [Arena.runCoalition, Arena.coalitionInitial, arena, PMF.pure_bind] at hw0
  obtain ⟨memory, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw0
  simp only [Arena.coalitionNext, service, arena, honest, view, initial, History.current_start,
    if_pos rfl, independent_pure, PMF.pure_bind, Bool.true_eq, ↓reduceIte] at hw1
  obtain ⟨choice, _, hout⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw1
  have eq1 := (PMF.mem_support_map_iff _ _ _).mp hout
  obtain ⟨out, ho, rfl⟩ := eq1
  have outEq : out = (M.transition M.initial true
      (fun j => if hj : j ∈ C then choice.1 ⟨j, hj⟩ else M.recommend j (values j)), []) := by
    simpa [initial] using ho
  subst out
  simp only [Arena.coalitionNext, service, arena, honest, view, History.current_advance,
    transition, initial, Bool.true_eq, ↓reduceIte, independent_pure, PMF.pure_bind] at hw
  obtain ⟨choice2, _, hout2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨out2, ho2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout2
  have outEq2 : out2 = (⟨.closed, fun j => M.admit none
      (if hj : j ∈ C then choice.1 ⟨j, hj⟩ else M.recommend j (values j))⟩, []) := by
    simpa [transition, initial] using ho2
  rw [History.current_advance, outEq2]
  refine ⟨rfl, ?_⟩
  intro j hj
  simp [admit, hj, honestReports]

theorem settled_utility_bound (dominance : M.Dominant) (values : M.arena.Types) (i : Fin n)
    (s : M.State) (closed : s.phase = .closed) (admitted : M.Admitted values {i} s) :
    M.terminalUtility values s i ≤ M.reportUtility values (M.honestReports values) i := by
  have reports : s.reports = Function.update (M.honestReports values) i (s.reports i) := by
    funext j
    by_cases eq : j = i
    · subst j; simp
    · simp [Function.update_of_ne eq, admitted j eq]
  have bound := dominance values (M.honestReports values) i (s.reports i)
  rw [Function.update_eq_self, ← reports] at bound
  simpa [terminalUtility, outcome, closed, reportUtility] using bound

theorem terminal_bounded (bound : ℝ) (nonnegative : 0 ≤ bound)
    (bounded : ∀ values result i, |(M.utility values result i : ℝ)| ≤ bound)
    (values : M.arena.Types) (s : M.State) (i : Fin n) :
    |(M.terminalUtility values s i : ℝ)| ≤ bound := by
  unfold terminalUtility outcome
  split
  · exact bounded values _ i
  · simpa using nonnegative

/-- Every randomized private-memory unilateral attack has an actual execution
payoff bounded by truthful play, once report dominance has been established. -/
theorem memory_incentive (dominance : M.Dominant) (bound : ℝ) (nonnegative : 0 ≤ bound)
    (bounded : ∀ values result i, |(M.utility values result i : ℝ)| ≤ bound)
    (values : M.arena.Types) (i : Fin n) (Memory : Type)
    (attack : M.arena.CoalitionPolicy ({i} : Set (Fin n)) Memory) :
    M.arena.coalitionPayoff values M.honest M.service attack (fun _ => true) (fun _ => .silence) 2
      (fun h => M.terminalUtility values (History.current h) i)
      (Probability.bounded_summable _ _ bound
        (fun w => M.terminal_bounded bound nonnegative bounded values (History.current w.1) i)) ≤
      (M.reportUtility values (M.honestReports values) i : ℝ) := by
  apply Probability.expectation_upper
  intro w hw
  obtain ⟨closed, admitted⟩ := M.coalition_settled values attack w hw
  change (M.terminalUtility values (History.current w.1) i : ℝ) ≤ _
  exact Rat.cast_le.mpr (M.settled_utility_bound dominance values i _ closed admitted)

def context (prior : PMF M.arena.Types) (bound : ℝ) (nonnegative : 0 ≤ bound)
    (bounded : ∀ values result i, |(M.utility values result i : ℝ)| ≤ bound) : OperationalContext M.arena where
  prior := prior
  environments := {M.service}
  environments_nonempty := ⟨M.service, rfl⟩
  horizon := 2
  utility values h i := M.terminalUtility values (History.current h) i
  outside _ _ := 0
  integrable values _ _ _ i := Probability.bounded_summable _ _ bound
    (fun h => M.terminal_bounded bound nonnegative bounded values (History.current h) i)

abbrev model (prior : PMF M.arena.Types) (bound : ℝ) (nonnegative : 0 ≤ bound)
    (bounded : ∀ values result i, |(M.utility values result i : ℝ)| ≤ bound)
    (substrate : String) : Verification.Model n :=
  ⟨M.arena, M.context prior bound nonnegative bounded, M.honest, substrate⟩

/-- Concrete client program for a batch of raw participant messages. It uses the
same admission and settlement operations as the arena. -/
abbrev interface : Protocol.Interface := ⟨Bool × (Fin n → Message M.Report), fun _ => Unit⟩

abbrev roundService : Protocol.Service M.interface where
  State := M.State
  initial := PMF.pure M.initial
  invoke request s := PMF.pure (M.transition s request.1 request.2, ())

def program (messages : Fin n → Message M.Report) : Protocol.Program M.interface Unit :=
  .call (true, messages) (fun _ => .call (true, fun _ => .silence) (fun _ => .pure ()))

theorem interpreter_agreement (messages : Fin n → Message M.Report) :
    ((M.program messages).run M.roundService).map Prod.fst =
      PMF.pure (M.finalState (fun i => decode (messages i))) := by
  simp [program, Protocol.Program.run, Protocol.Program.eval, roundService,
    PMF.pure_bind, PMF.pure_map, transition, initial, finalState, admit]

theorem honest_utility_law (values : M.arena.Types) (i : Fin n) :
    (M.arena.run values M.honest M.service 2).map
      (fun h => (M.terminalUtility values (History.current h) i : ℝ)) =
      PMF.pure (M.reportUtility values (M.honestReports values) i : ℝ) := by
  have eq := congrArg (fun p => p.map (fun s => (M.terminalUtility values s i : ℝ))) (M.honest_law values)
  simp only [PMF.map_comp, PMF.pure_map, Function.comp_def] at eq
  exact eq

structure Setup where
  prior : PMF M.arena.Types
  bound : ℝ
  bound_nonnegative : 0 ≤ bound
  utility_bounded : ∀ values result i, |(M.utility values result i : ℝ)| ≤ bound
  substrate : String

namespace Setup
variable {M}

abbrev model (S : M.Setup) : Verification.Model n :=
  M.model S.prior S.bound S.bound_nonnegative S.utility_bounded S.substrate

/-- Honest payoff is derived from the same execution used by the generic property. -/
theorem honest_payoff (S : M.Setup) (values : M.arena.Types) (i : Fin n) :
    (S.model.context.game values M.service (by rfl)).payoff M.honest i =
      (M.reportUtility values (M.honestReports values) i : ℝ) := by
  apply Probability.expectation_of_constant_support _ _
    (S.model.context.integrable values M.honest M.service (by rfl) i)
  intro h hh
  have member : (M.terminalUtility values (History.current h) i : ℝ) ∈
      ((M.arena.run values M.honest M.service 2).map
        (fun h => (M.terminalUtility values (History.current h) i : ℝ))).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨h, hh, rfl⟩
  rw [M.honest_utility_law values i] at member
  exact (PMF.mem_support_pure_iff _ _).mp member

def MemoryIncentive (S : M.Setup) : Prop := S.model.Incentive (fun _ => .silence) 0

/-- Shared transport: a bound on each actual attack payoff establishes the
    generic operational incentive property, including integrability. -/
theorem memory_incentive_of_bound (S : M.Setup)
    (bound : ∀ (values : M.arena.Types) (i : Fin n) (Memory : Type)
      (attack : M.arena.CoalitionPolicy {i} Memory),
      M.arena.coalitionPayoff values M.honest M.service attack (fun _ => true)
        (fun _ => .silence) 2 (fun h => M.terminalUtility values (History.current h) i)
        (Probability.bounded_summable _ _ S.bound
          (fun w => M.terminal_bounded S.bound S.bound_nonnegative S.utility_bounded values
            (History.current w.1) i)) ≤ (M.reportUtility values (M.honestReports values) i : ℝ)) :
    S.MemoryIncentive := by
  refine ⟨le_rfl, ?_, ?_⟩
  · obtain ⟨θ, _⟩ := S.prior.support_nonempty
    exact ⟨θ, Set.mem_univ _⟩
  · intro values _ η hη i Memory attack
    have env : η = M.service := hη
    subst η
    refine ⟨Probability.bounded_summable _ _ S.bound
      (fun w => M.terminal_bounded S.bound S.bound_nonnegative S.utility_bounded values
        (History.current w.1) i), ?_⟩
    change _ ≤ (S.model.context.game values M.service (by rfl)).payoff M.honest i + 0
    rw [add_zero]
    exact (bound values i Memory attack).trans_eq (S.honest_payoff values i).symm

theorem memory_incentive (S : M.Setup) (dominance : M.Dominant) : S.MemoryIncentive :=
  S.memory_incentive_of_bound
    (M.memory_incentive dominance S.bound S.bound_nonnegative S.utility_bounded)

def core (S : M.Setup) : List (Verification.Requirement S.model) := [
  ⟨"admission/binding", ∀ report action, M.admit (some report) action = some report⟩,
  ⟨"settlement/finality", ∀ s, s.phase = .closed → ∀ enabled actions, M.transition s enabled actions = s⟩,
  ⟨"semantics/independent-participant-programs", ∀ values,
    (Protocol.Processes.run M.arena values M.process M.service M.activation 2).map
      (fun w => History.current w.1) = PMF.pure (M.finalState (M.honestReports values))⟩,
  ⟨"semantics/service-interpreter", ∀ messages,
    ((M.program messages).run M.roundService).map Prod.fst =
      PMF.pure (M.finalState (fun i => decode (messages i)))⟩,
  ⟨"settlement/arbitrary-memory-coalitions", ∀ (C : Set (Fin n)) (Memory : Type)
    (values : M.arena.Types) (attack : M.arena.CoalitionPolicy C Memory),
    ∀ w ∈ (M.arena.runCoalition values M.honest M.service attack (fun _ => true)
      (fun _ => .silence) 2).support, (History.current w.1).phase = .closed⟩,
  ⟨"payoffs/actual-honest-execution", ∀ values i,
    (M.arena.run values M.honest M.service 2).map
      (fun h => (M.terminalUtility values (History.current h) i : ℝ)) =
      PMF.pure (M.reportUtility values (M.honestReports values) i : ℝ)⟩]

theorem core_certificate (S : M.Setup) : ∀ r ∈ S.core, r.statement := by
  intro r member
  simp only [core, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact M.report_binds
  · exact M.closed_final
  · exact M.process_law
  · exact M.interpreter_agreement
  · intro C Memory values attack w hw
    exact (M.coalition_settled values attack w hw).1
  · exact M.honest_utility_law

abbrev bundle (S : M.Setup) (extra : List (Verification.Requirement S.model))
    (unique : ((S.core ++ extra).map Verification.Requirement.name).Nodup) : Verification.Bundle n where
  model := S.model
  requirements := S.core ++ extra
  nonempty := by simp [core]
  unique_names := unique

theorem certificate (S : M.Setup) (extra : List (Verification.Requirement S.model))
    (unique : ((S.core ++ extra).map Verification.Requirement.name).Nodup)
    (proofs : ∀ r ∈ extra, r.statement) : Verification.Certificate (S.bundle extra unique) :=
  Verification.certify_append _ _ S.core_certificate proofs
end Setup

end Sealed
end Dovetail.Mechanisms
