import Dovetail.Computational

noncomputable section
namespace Dovetail.Resources

/-- Unlike a stateless oracle, this interface retains protected state across calls.
    The adversary sees the response bits and never receives the protected state. -/
abbrev StatefulOracle (State : Type) := State → ℕ → Bits → PMF (State × Bits)
abbrev World (State : Type) := Config × State

def interactiveStep {State : Type} (code : Program) (oracle : StatefulOracle State)
    (w : World State) : PMF (World State) :=
  if stopped w.1 then PMF.pure w else
  match code[w.1.pc]? with
  | some (.query port _) =>
    (oracle w.2 port w.1.queryTape.serialize).map (fun out => (transition code w.1 out.2, out.1))
  | _ => PMF.pure (transition code w.1 [], w.2)

def interactiveRun {State : Type} (code : Program) (oracle : StatefulOracle State) :
    ℕ → World State → PMF (World State)
  | 0, w => PMF.pure w
  | fuel + 1, w => (interactiveStep code oracle w).bind (interactiveRun code oracle fuel)

theorem interactiveStep_cost {State : Type} (code : Program) (oracle : StatefulOracle State)
    (w z : World State) (h : z ∈ (interactiveStep code oracle w).support)
    (budget : w.1.queries ≤ w.1.work) :
    w.1.work ≤ z.1.work ∧ z.1.queries ≤ z.1.work := by
  unfold interactiveStep at h
  split at h
  · have he : z = w := by simpa using h
    subst z
    exact ⟨le_rfl, budget⟩
  · split at h
    · obtain ⟨out, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      subst z
      exact ⟨transition_work_monotone code w.1 out.2, transition_query_budget code w.1 out.2 budget⟩
    · have he : z = (transition code w.1 [], w.2) := by simpa using h
      subst z
      exact ⟨transition_work_monotone code w.1 [], transition_query_budget code w.1 [] budget⟩

theorem interactiveRun_cost {State : Type} (code : Program) (oracle : StatefulOracle State)
    (fuel : ℕ) (w z : World State) (h : z ∈ (interactiveRun code oracle fuel w).support)
    (budget : w.1.queries ≤ w.1.work) :
    w.1.work ≤ z.1.work ∧ z.1.queries ≤ z.1.work := by
  induction fuel generalizing w z with
  | zero =>
    have he : z = w := by simpa [interactiveRun] using h
    subst z
    exact ⟨le_rfl, budget⟩
  | succ fuel ih =>
    obtain ⟨middle, hm, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have hs := interactiveStep_cost code oracle w middle hm budget
    have ht := ih middle z hz hs.2
    exact ⟨hs.1.trans ht.1, ht.2⟩

/-- Uniform finite code and an explicit worst-case polynomial witness for stateful
    interaction. Oracle work is accounted for by the separate primitive contract. -/
structure InteractiveAdversary (State : Type) (allowed : StatefulOracle State → Prop)
    (inputBound : ℕ → ℕ) where
  code : Program
  budget : PolynomialBudget
  terminates : ∀ security input, input.length ≤ inputBound security →
    ∀ oracle, allowed oracle → ∀ initialState w,
      w ∈ (interactiveRun code oracle (budget.bound security)
        ((initialConfig input), initialState)).support →
      w.1.result.isSome = true ∧ w.1.faulted = false ∧ w.1.work ≤ budget.bound security

structure InteractiveContext (State : Type) where
  oracle : ℕ → StatefulOracle State
  input : ℕ → Bits

def InteractiveContext.Allowed {State : Type} (C : InteractiveContext State)
    (allowed : StatefulOracle State → Prop) (inputBound : ℕ → ℕ) : Prop :=
  ∀ security, allowed (C.oracle security) ∧ (C.input security).length ≤ inputBound security

abbrev interactiveExperiment {State : Type} (initial : ℕ → PMF State)
    (allowed : StatefulOracle State → Prop) (inputBound : ℕ → ℕ) :
    Primitives.Experiment (InteractiveContext State) where
  Attack := InteractiveAdversary State allowed inputBound
  allowedAttack := fun _ => True
  run security adversary context := ((initial security).bind (fun state =>
    interactiveRun adversary.code (context.oracle security) (adversary.budget.bound security)
      ((initialConfig (context.input security)), state))).map
        (fun w => w.1.result.getD false)

/-- Nonempty, terminating machine class even for an arbitrary protected state. -/
def interactiveHalt {State : Type} (answer : Bool) (allowed : StatefulOracle State → Prop)
    (inputBound : ℕ → ℕ) : InteractiveAdversary State allowed inputBound where
  code := [.halt answer]
  budget := ⟨1, 0⟩
  terminates := by
    intro security input _ oracle _ initialState w hw
    have he : w = ({initialConfig input with work := 1, result := some answer}, initialState) := by
      simpa [PolynomialBudget.bound, interactiveRun, interactiveStep, transition, stopped, initialConfig] using hw
    subst w
    simp [PolynomialBudget.bound, initialConfig]
end Dovetail.Resources
