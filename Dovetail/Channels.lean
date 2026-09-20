import Dovetail.Core

noncomputable section
namespace Dovetail
open scoped Classical

/-- Heterogeneous FIFO channels. Access policies are checked by the machine's
    transition rule; the queue type alone supplies neither authentication nor secrecy. -/
structure ChannelSystem (Player Channel : Type) where
  Message : Channel → Type
  maySend : Player → Channel → Prop
  mayReceive : Player → Channel → Prop

namespace ChannelSystem
variable {Player Channel : Type} (C : ChannelSystem Player Channel)
abbrev Queues := (c : Channel) → List (C.Message c)
def empty : C.Queues := fun _ => []
def send (q : C.Queues) (c : Channel) (m : C.Message c) : C.Queues :=
  Function.update q c (q c ++ [m])
def receive (q : C.Queues) (c : Channel) : Option (C.Message c × C.Queues) :=
  match q c with
  | [] => none
  | m :: tail => some (m, Function.update q c tail)

theorem send_here (q : C.Queues) (c : Channel) (m : C.Message c) :
    C.send q c m c = q c ++ [m] := by simp [send]
theorem send_elsewhere (q : C.Queues) (c d : Channel) (m : C.Message c) (h : d ≠ c) :
    C.send q c m d = q d := by simp [send, h]
theorem receive_empty (c : Channel) : C.receive C.empty c = none := rfl
theorem receive_head (q : C.Queues) (c : Channel) (m : C.Message c) (tail : List (C.Message c))
    (h : q c = m :: tail) : C.receive q c = some (m, Function.update q c tail) := by
  simp [receive, h]

/-- An authorized action carries a proof of the capability. For an untrusted byte
    interface, parse/check the action and reject failed checks before constructing it. -/
inductive Authorized (i : Player) where
  | send (c : Channel) (permission : C.maySend i c) (m : C.Message c)
  | receive (c : Channel) (permission : C.mayReceive i c)
  | idle

def act {i : Player} (q : C.Queues) : C.Authorized i → C.Queues
  | .send c _ m => C.send q c m
  | .receive c _ => match C.receive q c with | none => q | some (_, q') => q'
  | .idle => q

end ChannelSystem

/-- A channel-machine product state. Shared objects have their own transition laws.
    A deviating local controller is not constrained to follow the honest program. -/
structure MachineState {Player Channel : Type} (C : ChannelSystem Player Channel)
    (Local : Player → Type) (Shared Resource : Type) where
  locals : (i : Player) → Local i
  queues : C.Queues
  shared : Shared
  clock : ℕ
  resource : Resource

/-- Independent component-step composition. Shared-resource interleavings must
    instead be represented by an explicit scheduler and shared transition law. -/
def parallelStep {S T A B E F : Type}
    (left : S → A → PMF (S × List E)) (right : T → B → PMF (T × List F))
    (s : S × T) (a : A × B) : PMF ((S × T) × (List E × List F)) :=
  (left s.1 a.1).bind fun l =>
  (right s.2 a.2).map fun r => ((l.1, r.1), (l.2, r.2))

end Dovetail
