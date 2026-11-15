import Dovetail.ThreatContext
import Dovetail.Protocol.AdaptiveThreat

/-! Explicit finite versus all-time privacy on complete declared transcripts.
The same inputs, observer, attacker and environment are compared at every time.
Empty coalitions and time zero remain meaningful requester-selectable cases. -/
noncomputable section
namespace Dovetail.Verification.ThreatContext
variable {n : ℕ} {M : Model n} (T : ThreatContext M)

def AllTimeConfidentiality (publicEquivalent : ℕ → M.arena.Types → M.arena.Types → Prop) : Prop :=
  ∀ C ∈ T.coalitions, ∀ (Memory : Type)
    (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory),
    ∀ η ∈ M.context.environments, ∀ time,
    ∀ θ ∈ T.types, ∀ θ' ∈ T.types, publicEquivalent time θ θ' →
    (∀ i ∈ C, θ i = θ' i) →
    (T.run C attack θ η time).map (T.observation C θ) =
      (T.run C attack θ' η time).map (T.observation C θ')

theorem allTime_bounded {«public» : ℕ → M.arena.Types → M.arena.Types → Prop}
    (h : T.AllTimeConfidentiality «public») : T.BoundedConfidentiality «public» :=
  fun C hC Memory attack η hη time _ => h C hC Memory attack η hη time
end Dovetail.Verification.ThreatContext

namespace Dovetail.Protocol.Adaptive.Machine.Request
variable {n : ℕ} {M : Machine n} (R : M.Request)
def AllTimeConfidentiality (publicEquivalent : ℕ → M.Input → M.Input → Prop) : Prop :=
  ∀ (Memory : Type) (attack : M.Policy Memory), ∀ environment ∈ R.environments,
    ∀ time, ∀ x ∈ R.inputs, ∀ y ∈ R.inputs, publicEquivalent time x y →
      (M.run R.toContext attack environment x time).map M.observation =
        (M.run R.toContext attack environment y time).map M.observation

theorem allTime_bounded {«public» : ℕ → M.Input → M.Input → Prop}
    (h : R.AllTimeConfidentiality «public») : R.BoundedConfidentiality «public» :=
  fun Memory attack η hη time _ => h Memory attack η hη time
end Dovetail.Protocol.Adaptive.Machine.Request
