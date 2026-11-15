import Dovetail.Protocol.Assumptions

/-! Reusable theoretical assumptions with operational meanings. Responsiveness
does not assert honest choices, and code/data integrity does not imply secrecy or
rollback resistance. Applications instantiate the projections and trace predicates. -/
namespace Dovetail.Assumptions
variable {State Attack Code Data View Player Request : Type}

def Preserves (project : State → Data) (interfere : State → Attack → State) : Prop :=
  ∀ state attack, project (interfere state attack) = project state

def NoRollback (version : State → ℕ) (interfere : State → Attack → State) : Prop :=
  ∀ state attack, version state ≤ version (interfere state attack)

def ObservationBoundary («public» : State → Data) (observe : State → View) : Prop :=
  ∀ left right, «public» left = «public» right → observe left = observe right

def Responsive (requested : Player → Request → ℕ → Prop)
    (responded : Player → Request → ℕ → Prop) : Prop :=
  ∀ player request time, requested player request time →
    ∃ later, time ≤ later ∧ responded player request later

def ResponsiveWithin (bound : ℕ) (requested : Player → Request → ℕ → Prop)
    (responded : Player → Request → ℕ → Prop) : Prop :=
  ∀ player request time, requested player request time →
    ∃ later, time ≤ later ∧ later ≤ time + bound ∧ responded player request later

theorem ResponsiveWithin.responsive {bound : ℕ}
    {requested : Player → Request → ℕ → Prop} {responded : Player → Request → ℕ → Prop}
    (bounded : ResponsiveWithin bound requested responded) : Responsive requested responded := by
  intro player request time issued
  obtain ⟨later, future, _, reply⟩ := bounded player request time issued
  exact ⟨later, future, reply⟩

theorem preserves_noRollback {version : State → ℕ} {interfere : State → Attack → State}
    (same : Preserves version interfere) : NoRollback version interfere := by
  intro state attack
  rw [same state attack]

theorem observation_factor («public» : State → Data) (read : Data → View) :
    ObservationBoundary «public» (read ∘ «public») := fun _ _ equal => congrArg read equal
end Dovetail.Assumptions
