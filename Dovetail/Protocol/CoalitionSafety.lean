import Dovetail.ControllerGame
import Dovetail.Properties.Trace

/-! Finite execution support inherits an invariant for arbitrary randomized
coalition policies and private memory, using the actual iterated execution law.
Persistent decisions bridge snapshot safety to the original cross-time agreement. -/
namespace Dovetail.Properties
variable {S Player Value : Type}

/-- Equal decisions at each time and persistent decisions imply agreement across times. -/
theorem agreement_of_persistence (honest : Set Player) (decision : S → Player → Option Value)
    (trace : Trace S)
    (snapshot : ∀ t, ∀ i ∈ honest, ∀ j ∈ honest, ∀ x y,
      decision (trace t) i = some x → decision (trace t) j = some y → x = y)
    (persistent : ∀ t i value, decision (trace t) i = some value →
      decision (trace (t+1)) i = some value) : Agreement honest decision trace := by
  have keeps : ∀ t u, t ≤ u → ∀ i value, decision (trace t) i = some value →
      decision (trace u) i = some value := by
    intro t u le i value old
    induction u, le using Nat.le_induction with
    | base => exact old
    | succ k hk ih => exact persistent k i value ih
  intro t u i hi j hj x y hx hy
  rcases le_total t u with order | order
  · exact snapshot u i hi j hj x y (keeps t u order i x hx) hy
  · exact snapshot t i hi j hj x y hx (keeps u t order j y hy)
end Dovetail.Properties

noncomputable section
namespace Dovetail.Arena
variable {n : ℕ} (A : Arena n)
theorem coalitionInitial_invariant {C : Set (Fin n)} {Memory : Type} (values : A.Types)
    (attack : A.CoalitionPolicy C Memory) {I : A.State → Prop} (inv : A.Invariant values I) :
    ∀ w ∈ (A.coalitionInitial values attack).support, I (History.current w.1) := by
  intro w hw
  obtain ⟨s, hs, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨memory, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact inv.initial s hs

theorem runCoalition_invariant {C : Set (Fin n)} {Memory : Type} (values : A.Types)
    (outsiders : A.Profile) (environment : A.Environment) (attack : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val)
    {I : A.State → Prop} (inv : A.Invariant values I) (time : ℕ) :
    ∀ w ∈ (A.runCoalition values outsiders environment attack active idle time).support,
      I (History.current w.1) := by
  induction time with
  | zero => exact A.coalitionInitial_invariant values attack inv
  | succ time ih =>
    intro w hw
    obtain ⟨previous, possible, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    exact A.coalitionNext_invariant values outsiders environment attack active idle inv
      (ih previous possible) w hw
/-- Every supported coalition transition is a transition of the underlying arena. -/
theorem coalitionNext_possible {C : Set (Fin n)} {Memory : Type} (values : A.Types)
    (outsiders : A.Profile) (environment : A.Environment) (attack : A.CoalitionPolicy C Memory)
    (active : A.Hist → Bool) (idle : (i : C) → A.Action i.val)
    {w w' : A.CoalitionWorld Memory}
    (possible : w' ∈ (A.coalitionNext values outsiders environment attack active idle w).support) :
    A.PossibleStep (History.current w.1) (History.current w'.1) := by
  classical
  obtain ⟨e, _, possible⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨a, _, possible⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨b, _, possible⟩ := (PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
  exact ⟨e, _, out.2, ho⟩
end Dovetail.Arena
