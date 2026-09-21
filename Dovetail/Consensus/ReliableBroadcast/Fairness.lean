import Dovetail.Consensus.ReliableBroadcast.Liveness

/-! Independent delivery and local-processing assumptions. Neither predicate
mentions a quorum, a chosen value, or an eventual output. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value]

def deliveryTask : Action n Value → Bool
  | .receive _ _ => true
  | _ => false

def localTask : Action n Value → Bool
  | .start | .echo _ _ | .ready _ _ | .deliver _ _ => true
  | _ => false

def DeliveryFair {C : Config n Value} (run : Run C) : Prop :=
  run.WeakFair (fun s a => deliveryTask a = true ∧ Enabled C s a)
def ProcessingFair {C : Config n Value} (run : Run C) : Prop :=
  run.WeakFair (fun s a => localTask a = true ∧ Enabled C s a)

theorem fair_iff_parts {C : Config n Value} (run : Run C) : Fair run ↔ DeliveryFair run ∧ ProcessingFair run := by
  constructor
  · intro fair
    exact ⟨fun a t h => fair a t (fun u hu => (h u hu).2),
      fun a t h => fair a t (fun u hu => (h u hu).2)⟩
  · rintro ⟨delivery, processing⟩ a t enabled
    cases a with
    | receive i m => exact delivery (.receive i m) t (fun u hu => ⟨rfl, enabled u hu⟩)
    | start => exact processing .start t (fun u hu => ⟨rfl, enabled u hu⟩)
    | echo i v => exact processing (.echo i v) t (fun u hu => ⟨rfl, enabled u hu⟩)
    | ready i v => exact processing (.ready i v) t (fun u hu => ⟨rfl, enabled u hu⟩)
    | deliver i v => exact processing (.deliver i v) t (fun u hu => ⟨rfl, enabled u hu⟩)
    | inject _ => exact (enabled t (le_refl _)).elim
    | idle => exact (enabled t (le_refl _)).elim
end Dovetail.Consensus.ReliableBroadcast
