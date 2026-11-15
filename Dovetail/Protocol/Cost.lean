import Dovetail.Protocol.Refinement

noncomputable section
namespace Dovetail.Protocol.Service
variable {I : Interface}

/-- Metering accumulates the actual supplied per-call cost in persistent state.
    Use a vector-valued service state for distinct byte/work/money ledgers. -/
abbrev metered (S : Service I) (charge : (c : I.Call) → S.State → I.Reply c → ℕ) : Service I where
  State := S.State × ℕ
  initial := S.initial.map (fun s => (s, 0))
  invoke c s := (S.invoke c s.1).map (fun out => ((out.1, s.2 + charge c s.1 out.2), out.2))

def eraseMeter (S : Service I) (charge : (c : I.Call) → S.State → I.Reply c → ℕ) :
    ServiceRefinement (S.metered charge) S where
  project := Prod.fst
  initial := by
    simp only [metered, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _
  invoke c s := by
    simp only [metered, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _

theorem cost_monotone (S : Service I) (charge : (c : I.Call) → S.State → I.Reply c → ℕ)
    (c : I.Call) (s : (S.metered charge).State) :
    ∀ out ∈ ((S.metered charge).invoke c s).support, s.2 ≤ out.1.2 := by
  intro out h
  obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact Nat.le_add_right _ _
end Dovetail.Protocol.Service
