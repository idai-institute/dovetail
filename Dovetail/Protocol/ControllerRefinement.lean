import Dovetail.Controllers

/-! A change of private program representation must preserve execution in an
arbitrary arena, including history-dependent environments and activations.
Neither the substrate nor any participant's information interface is changed. -/
noncomputable section
namespace Dovetail

theorem independent_map {n : Nat} {M N : Fin n → Type}
    (p : (i : Fin n) → PMF (M i)) (f : (i : Fin n) → M i → N i) :
    (independent p).map (fun m i => f i (m i)) = independent (fun i => (p i).map (f i)) := by
  induction n with
  | zero =>
    simp only [independent, PMF.pure_map]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [independent, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext a
    rw [← ih]
    simp only [PMF.map_comp]
    congr 1
    funext m i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

namespace Protocol
variable {n : Nat} (A : Arena n) {M N : Fin n → Type}

abbrev mapPrivateMemory (erase : (i : Fin n) → M i → N i)
    (w : A.ControllerWorld M) : A.ControllerWorld N := (w.1, fun i => erase i (w.2 i))

theorem controller_initial_map (target : A.ControllerProfile M) (source : A.ControllerProfile N)
    (erase : (i : Fin n) → M i → N i)
    (initial : ∀ i θ, ((target i).initial θ).map (erase i) = (source i).initial θ)
    (θ : A.Types) :
    (A.controllerInitial θ target).map (mapPrivateMemory A erase) = A.controllerInitial θ source := by
  simp only [Arena.controllerInitial, PMF.map_bind, PMF.map_comp]
  congr 1
  funext s
  have h : (independent (fun i => (target i).initial (θ i))).map (fun m i => erase i (m i)) =
      independent (fun i => (source i).initial (θ i)) := by
    rw [independent_map]
    simp_rw [initial]
  have eq := congrArg (fun law => law.map (fun m => ((History.start s : A.Hist), m))) h
  simpa only [PMF.map_comp, Function.comp_def, mapPrivateMemory] using eq

theorem controller_next_map (target : A.ControllerProfile M) (source : A.ControllerProfile N)
    (erase : (i : Fin n) → M i → N i)
    (move : ∀ i θ view memory,
      ((target i).move θ view memory).map (fun out => (out.1, erase i out.2)) =
        (source i).move θ view (erase i memory))
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation) (w : A.ControllerWorld M) :
    (A.controllerNext θ target environment schedule w).map (mapPrivateMemory A erase) =
      A.controllerNext θ source environment schedule (mapPrivateMemory A erase w) := by
  let project := fun (choices : (i : Fin n) → A.Action i × M i) i => ((choices i).1, erase i (choices i).2)
  have choices :
      (independent (fun i => if schedule.active w.1 i then
        (target i).move (θ i) (A.observe i w.1) (w.2 i) else PMF.pure (schedule.idle i, w.2 i))).map project =
      independent (fun i => if schedule.active w.1 i then
        (source i).move (θ i) (A.observe i w.1) (erase i (w.2 i)) else PMF.pure (schedule.idle i, erase i (w.2 i))) := by
    dsimp only [project]
    rw [independent_map (f := fun i (out : A.Action i × M i) => (out.1, erase i out.2))]
    congr 1
    funext i
    split <;> simp only [move, PMF.pure_map]
  simp only [Arena.controllerNext, PMF.map_bind, mapPrivateMemory]
  congr 1
  funext e
  rw [← choices, PMF.bind_map]
  simp only [PMF.map_comp, project, mapPrivateMemory, Function.comp_def]

theorem controller_run_map (target : A.ControllerProfile M) (source : A.ControllerProfile N)
    (erase : (i : Fin n) → M i → N i)
    (initial : ∀ i θ, ((target i).initial θ).map (erase i) = (source i).initial θ)
    (move : ∀ i θ view memory,
      ((target i).move θ view memory).map (fun out => (out.1, erase i out.2)) =
        (source i).move θ view (erase i memory))
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation) (time : Nat) :
    (A.runControllers θ target environment schedule time).map (mapPrivateMemory A erase) =
      A.runControllers θ source environment schedule time := by
  induction time with
  | zero => exact controller_initial_map A target source erase initial θ
  | succ time ih =>
    simp only [Arena.runControllers, PMF.map_bind]
    simp_rw [controller_next_map A target source erase move]
    rw [← ih, PMF.bind_map]
    rfl

/-- Replacing any selected controllers leaves their code, memory, inputs and
observations unrestricted. The sum tag is private bookkeeping, never a view. -/
def withDeviations {D : Fin n → Type} (honest : A.ControllerProfile M)
    (deviations : A.ControllerProfile D) (selected : Fin n → Bool) :
    A.ControllerProfile (fun i => M i ⊕ D i) := fun i => {
  initial := fun θ => if selected i then ((deviations i).initial θ).map Sum.inr
    else ((honest i).initial θ).map Sum.inl
  move := fun θ view memory => match memory with
    | .inl m => ((honest i).move θ view m).map (fun out => (out.1, Sum.inl out.2))
    | .inr m => ((deviations i).move θ view m).map (fun out => (out.1, Sum.inr out.2)) }

section Correspondence
variable (target : A.ControllerProfile M) (source : A.ControllerProfile N)
    (erase : (i : Fin n) → M i → N i)
    (initial : ∀ i θ, ((target i).initial θ).map (erase i) = (source i).initial θ)
    (move : ∀ i θ view memory,
      ((target i).move θ view memory).map (fun out => (out.1, erase i out.2)) =
        (source i).move θ view (erase i memory))
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation)
include initial move

/-- Every supported infinite concrete path maps to an abstract path with exactly
its history. Any history-based fairness or temporal premise is consequently kept. -/
theorem controller_execution_map (ρ : Trace (A.ControllerWorld M))
    (execution : Temporal.Execution
      (fun w => w ∈ (A.controllerInitial θ target).support)
      (fun w w' => w' ∈ (A.controllerNext θ target environment schedule w).support) ρ) :
    Temporal.Execution
      (fun w => w ∈ (A.controllerInitial θ source).support)
      (fun w w' => w' ∈ (A.controllerNext θ source environment schedule w).support)
      (fun t => mapPrivateMemory A erase (ρ t)) := by
  constructor
  · rw [← controller_initial_map A target source erase initial θ]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ρ 0, execution.1, rfl⟩
  · intro t
    rw [← controller_next_map A target source erase move θ environment schedule]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ρ (t + 1), execution.2 t, rfl⟩

/-- The same arbitrary attacker runs on both sides; only honest private memory
is erased. This includes all unilateral private-memory deviations and independent
multi-player deviations, not a separately pooled coalition interface. -/
theorem deviation_run_map {D : Fin n → Type} (deviations : A.ControllerProfile D)
    (selected : Fin n → Bool) (time : Nat) :
    (A.runControllers θ (withDeviations A target deviations selected) environment schedule time).map
        (mapPrivateMemory A (fun i => Sum.map (erase i) id)) =
      A.runControllers θ (withDeviations A source deviations selected) environment schedule time := by
  apply controller_run_map
  · intro i p
    simp only [withDeviations]
    split
    · simp [PMF.map_comp, Function.comp_def]
    · have h := congrArg (fun law => law.map (Sum.inl : N i → N i ⊕ D i)) (initial i p)
      simpa only [PMF.map_comp, Function.comp_def, Sum.map_inl] using h
  · intro i p view memory
    cases memory with
    | inl m =>
      have h := congrArg (fun law => law.map (fun out => (out.1, (Sum.inl out.2 : N i ⊕ D i))))
        (move i p view m)
      simpa only [withDeviations, PMF.map_comp, Function.comp_def, Sum.map_inl] using h
    | inr m => simp [withDeviations, PMF.map_comp, Function.comp_def]

/-- Includes the full history and every deviator's private memory. -/
theorem deviation_observation_law {D : Fin n → Type} (deviations : A.ControllerProfile D)
    (selected : Fin n → Bool) (time : Nat) :
    (A.runControllers θ (withDeviations A target deviations selected) environment schedule time).map
        (fun w => (w.1, fun i => (w.2 i).getRight?)) =
      (A.runControllers θ (withDeviations A source deviations selected) environment schedule time).map
        (fun w => (w.1, fun i => (w.2 i).getRight?)) := by
  rw [← deviation_run_map A target source erase initial move θ environment schedule deviations selected time,
    PMF.map_comp]
  congr 1
  funext w
  congr 1
  funext i
  dsimp only [mapPrivateMemory, Function.comp_def]
  cases w.2 i <;> rfl

theorem deviation_history_law {D : Fin n → Type} (deviations : A.ControllerProfile D)
    (selected : Fin n → Bool) (time : Nat) :
    (A.runControllers θ (withDeviations A target deviations selected) environment schedule time).map Prod.fst =
      (A.runControllers θ (withDeviations A source deviations selected) environment schedule time).map Prod.fst := by
  rw [← deviation_run_map A target source erase initial move θ environment schedule deviations selected time,
    PMF.map_comp]
  rfl

/-- Utilities are evaluated on the actual history law, with explicit summability.
This preserves expected utility for every represented deviation, not just honest play. -/
theorem deviation_payoff {D : Fin n → Type} (deviations : A.ControllerProfile D)
    (selected : Fin n → Bool) (time : Nat) (utility : A.Hist → ℝ)
    (targetIntegrable : Summable (fun h =>
      ((A.runControllers θ (withDeviations A target deviations selected) environment schedule time).map
        Prod.fst h).toReal * utility h))
    (sourceIntegrable : Summable (fun h =>
      ((A.runControllers θ (withDeviations A source deviations selected) environment schedule time).map
        Prod.fst h).toReal * utility h)) :
    Probability.expectation
      ((A.runControllers θ (withDeviations A target deviations selected) environment schedule time).map Prod.fst)
      utility targetIntegrable =
    Probability.expectation
      ((A.runControllers θ (withDeviations A source deviations selected) environment schedule time).map Prod.fst)
      utility sourceIntegrable := by
  unfold Probability.expectation
  rw [deviation_history_law A target source erase initial move θ environment schedule deviations selected time]

end Correspondence

/-! Stateful honest controllers alongside a single pooled coalition. The attack
receives exactly the coalition's types/views and its own memory, and may correlate
all coalition actions. Honest memory at coalition indices is inert bookkeeping;
it is never shown to the attack and never determines a coalition action. -/

abbrev CoalitionControllerWorld (D : Type) := A.ControllerWorld M × D

def coalitionControllerInitial {C : Set (Fin n)} {D : Type} (θ : A.Types)
    (honest : A.ControllerProfile M) (attack : A.CoalitionPolicy C D) :
    PMF (CoalitionControllerWorld A (M := M) D) :=
  (A.controllerInitial θ honest).bind fun w =>
    (attack.initial (fun i => θ i.val)).map fun d => (w, d)

def coalitionControllerNext {C : Set (Fin n)} {D : Type} (θ : A.Types)
    (honest : A.ControllerProfile M) (environment : A.Environment)
    (schedule : A.Activation) (attack : A.CoalitionPolicy C D)
    (active : A.Hist → Bool) (w : CoalitionControllerWorld A (M := M) D) :
    PMF (CoalitionControllerWorld A (M := M) D) := by
  classical
  exact (environment (A.envObserve w.1.1)).bind fun e =>
    (independent (fun i => if i ∉ C ∧ schedule.active w.1.1 i then
      (honest i).move (θ i) (A.observe i w.1.1) (w.1.2 i)
      else PMF.pure (schedule.idle i, w.1.2 i))).bind fun choices =>
    (if active w.1.1 then
      attack.move (fun i => θ i.val) (fun i => A.observe i.val w.1.1) w.2
      else PMF.pure ((fun i => schedule.idle i.val), w.2)).bind fun b =>
    let joint := fun i => if hi : i ∈ C then b.1 ⟨i, hi⟩ else (choices i).1
    (A.step (History.current w.1.1) e joint).map fun out =>
      ((History.advance w.1.1 e joint out, fun i => (choices i).2), b.2)

def runCoalitionControllers {C : Set (Fin n)} {D : Type} (θ : A.Types)
    (honest : A.ControllerProfile M) (environment : A.Environment)
    (schedule : A.Activation) (attack : A.CoalitionPolicy C D) (active : A.Hist → Bool) :
    Nat → PMF (CoalitionControllerWorld A (M := M) D)
  | 0 => coalitionControllerInitial A θ honest attack
  | t + 1 => (runCoalitionControllers θ honest environment schedule attack active t).bind
      (coalitionControllerNext A θ honest environment schedule attack active)

section PooledCorrespondence
variable (target : A.ControllerProfile M) (source : A.ControllerProfile N)
    (erase : (i : Fin n) → M i → N i)
    (initial : ∀ i θ, ((target i).initial θ).map (erase i) = (source i).initial θ)
    (move : ∀ i θ view memory,
      ((target i).move θ view memory).map (fun out => (out.1, erase i out.2)) =
        (source i).move θ view (erase i memory))
    {C : Set (Fin n)} {D : Type} (attack : A.CoalitionPolicy C D)
    (θ : A.Types) (environment : A.Environment) (schedule : A.Activation)
    (active : A.Hist → Bool)

include initial in
theorem coalition_controller_initial_map :
    (coalitionControllerInitial A θ target attack).map
        (fun w => (mapPrivateMemory A erase w.1, w.2)) =
      coalitionControllerInitial A θ source attack := by
  simp only [coalitionControllerInitial, PMF.map_bind, PMF.map_comp]
  rw [← controller_initial_map A target source erase initial θ, PMF.bind_map]
  rfl

include move in
theorem coalition_controller_next_map (w : CoalitionControllerWorld A (M := M) D) :
    (coalitionControllerNext A θ target environment schedule attack active w).map
        (fun w => (mapPrivateMemory A erase w.1, w.2)) =
      coalitionControllerNext A θ source environment schedule attack active
        (mapPrivateMemory A erase w.1, w.2) := by
  classical
  let project := fun (choices : (i : Fin n) → A.Action i × M i) i =>
    ((choices i).1, erase i (choices i).2)
  have choices :
      (independent (fun i => if i ∉ C ∧ schedule.active w.1.1 i then
        (target i).move (θ i) (A.observe i w.1.1) (w.1.2 i)
        else PMF.pure (schedule.idle i, w.1.2 i))).map project =
      independent (fun i => if i ∉ C ∧ schedule.active w.1.1 i then
        (source i).move (θ i) (A.observe i w.1.1) (erase i (w.1.2 i))
        else PMF.pure (schedule.idle i, erase i (w.1.2 i))) := by
    dsimp only [project]
    rw [independent_map (f := fun i (out : A.Action i × M i) => (out.1, erase i out.2))]
    congr 1
    funext i
    split <;> simp only [move, PMF.pure_map]
  simp only [coalitionControllerNext, PMF.map_bind, mapPrivateMemory]
  congr 1
  funext e
  rw [← choices, PMF.bind_map]
  simp only [PMF.map_bind, PMF.map_comp, project, mapPrivateMemory, Function.comp_def]

include initial move

theorem coalition_controller_run_map (time : Nat) :
    (runCoalitionControllers A θ target environment schedule attack active time).map
        (fun w => (mapPrivateMemory A erase w.1, w.2)) =
      runCoalitionControllers A θ source environment schedule attack active time := by
  induction time with
  | zero => exact coalition_controller_initial_map A target source erase initial attack θ
  | succ time ih =>
    simp only [runCoalitionControllers, PMF.map_bind]
    simp_rw [coalition_controller_next_map A target source erase move]
    rw [← ih, PMF.bind_map]
    rfl

/-- Exact history and pooled-attacker memory laws, for arbitrary correlated joint
actions. Consequently every function of the permitted pooled view has the same law. -/
theorem coalition_controller_observation_law (time : Nat) :
    (runCoalitionControllers A θ target environment schedule attack active time).map
        (fun w => (w.1.1, w.2)) =
      (runCoalitionControllers A θ source environment schedule attack active time).map
        (fun w => (w.1.1, w.2)) := by
  rw [← coalition_controller_run_map A target source erase initial move attack θ
    environment schedule active time, PMF.map_comp]
  rfl

theorem coalition_controller_execution_map
    (ρ : Trace (CoalitionControllerWorld A (M := M) D))
    (execution : Temporal.Execution
      (fun w => w ∈ (coalitionControllerInitial A θ target attack).support)
      (fun w w' => w' ∈ (coalitionControllerNext A θ target environment schedule attack active w).support) ρ) :
    Temporal.Execution
      (fun w => w ∈ (coalitionControllerInitial A θ source attack).support)
      (fun w w' => w' ∈ (coalitionControllerNext A θ source environment schedule attack active w).support)
      (fun t => (mapPrivateMemory A erase (ρ t).1, (ρ t).2)) := by
  constructor
  · rw [← coalition_controller_initial_map A target source erase initial attack θ]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ρ 0, execution.1, rfl⟩
  · intro t
    rw [← coalition_controller_next_map A target source erase move attack θ environment schedule active]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ρ (t + 1), execution.2 t, rfl⟩

end PooledCorrespondence

end Protocol
end Dovetail
