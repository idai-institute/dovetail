import Dovetail.Consensus.Reconfiguration
import Dovetail.Protocol.TraceCertificate

/-! Checked intermediate states for committee handover. Factoring the trace into
single transitions avoids exponential reduction of nested state updates. -/
namespace Dovetail.Examples.UseCases.CommitteeHandover
open Consensus.Reconfiguration
open Consensus.Quorum (Node)
def handover (value : Bool) : List Command := [
  (0, .vote 7 value), (1, .vote 7 value), (2, .vote 7 value),
  (0, .oldCommit 7 value [0,1]),
  (3, .installJoint 7 value [1,2]), (3, .newCommit 7 value [1,2])]

def unsafePrefix : List Command := [
  (0, .vote 7 true), (1, .vote 7 true), (2, .vote 7 false), (3, .vote 7 false),
  (0, .oldCommit 7 true [0,1])]

def naiveNewCommit (s : State) (i : Node) (value : Bool) (signers : List Node) : State :=
  if Authentic s value signers ∧ NewQuorum signers.toFinset then
    {s with decided := Function.update s.decided i ((s.decided i).or (some value))} else s

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem state_ext {s t : State}
    (issued : ∀ i, s.board.issued i = t.board.issued i)
    (boardDecided : ∀ i, s.board.decided i = t.board.decided i)
    (installed : ∀ i, s.installed i = t.installed i)
    (decided : ∀ i, s.decided i = t.decided i) : s = t := by
  rcases s with ⟨⟨a,b⟩,c,d⟩
  rcases t with ⟨⟨e,f⟩,g,h⟩
  cases funext issued
  cases funext boardDecided
  cases funext installed
  cases funext decided
  rfl

def trueTrace1 : State := ⟨⟨![{true},∅,∅,∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem trueTraceStep1 : step initial (0, .vote 7 true) = trueTrace1 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def trueTrace2 : State := ⟨⟨![{true},{true},∅,∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem trueTraceStep2 : step trueTrace1 (1, .vote 7 true) = trueTrace2 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def trueTrace3 : State := ⟨⟨![{true},{true},{true},∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem trueTraceStep3 : step trueTrace2 (2, .vote 7 true) = trueTrace3 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def trueTrace4 : State := ⟨⟨![{true},{true},{true},∅], fun _ => none⟩, ![none,none,none,none], ![some true,none,none,none]⟩
theorem trueTraceStep4 : step trueTrace3 (0, .oldCommit 7 true [0,1]) = trueTrace4 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def trueTrace5 : State := ⟨⟨![{true},{true},{true},∅], fun _ => none⟩, ![none,none,none,some true], ![some true,none,none,none]⟩
theorem trueTraceStep5 : step trueTrace4 (3, .installJoint 7 true [1,2]) = trueTrace5 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def trueTrace6 : State := ⟨⟨![{true},{true},{true},∅], fun _ => none⟩, ![none,none,none,some true], ![some true,none,none,some true]⟩
theorem trueTraceStep6 : step trueTrace5 (3, .newCommit 7 true [1,2]) = trueTrace6 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

theorem trueTrace : Protocol.Steps step initial (handover true) trueTrace6 :=
  .next trueTraceStep1 (.next trueTraceStep2 (.next trueTraceStep3 (.next trueTraceStep4 (.next trueTraceStep5 (.next trueTraceStep6 (.refl trueTrace6))))))

def falseTrace1 : State := ⟨⟨![{false},∅,∅,∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem falseTraceStep1 : step initial (0, .vote 7 false) = falseTrace1 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def falseTrace2 : State := ⟨⟨![{false},{false},∅,∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem falseTraceStep2 : step falseTrace1 (1, .vote 7 false) = falseTrace2 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def falseTrace3 : State := ⟨⟨![{false},{false},{false},∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem falseTraceStep3 : step falseTrace2 (2, .vote 7 false) = falseTrace3 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def falseTrace4 : State := ⟨⟨![{false},{false},{false},∅], fun _ => none⟩, ![none,none,none,none], ![some false,none,none,none]⟩
theorem falseTraceStep4 : step falseTrace3 (0, .oldCommit 7 false [0,1]) = falseTrace4 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def falseTrace5 : State := ⟨⟨![{false},{false},{false},∅], fun _ => none⟩, ![none,none,none,some false], ![some false,none,none,none]⟩
theorem falseTraceStep5 : step falseTrace4 (3, .installJoint 7 false [1,2]) = falseTrace5 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def falseTrace6 : State := ⟨⟨![{false},{false},{false},∅], fun _ => none⟩, ![none,none,none,some false], ![some false,none,none,some false]⟩
theorem falseTraceStep6 : step falseTrace5 (3, .newCommit 7 false [1,2]) = falseTrace6 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

theorem falseTrace : Protocol.Steps step initial (handover false) falseTrace6 :=
  .next falseTraceStep1 (.next falseTraceStep2 (.next falseTraceStep3 (.next falseTraceStep4 (.next falseTraceStep5 (.next falseTraceStep6 (.refl falseTrace6))))))

def splitTrace1 : State := ⟨⟨![{true},∅,∅,∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem splitTraceStep1 : step initial (0, .vote 7 true) = splitTrace1 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def splitTrace2 : State := ⟨⟨![{true},{true},∅,∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem splitTraceStep2 : step splitTrace1 (1, .vote 7 true) = splitTrace2 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def splitTrace3 : State := ⟨⟨![{true},{true},{false},∅], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem splitTraceStep3 : step splitTrace2 (2, .vote 7 false) = splitTrace3 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def splitTrace4 : State := ⟨⟨![{true},{true},{false},{false}], fun _ => none⟩, ![none,none,none,none], ![none,none,none,none]⟩
theorem splitTraceStep4 : step splitTrace3 (3, .vote 7 false) = splitTrace4 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

def splitTrace5 : State := ⟨⟨![{true},{true},{false},{false}], fun _ => none⟩, ![none,none,none,none], ![some true,none,none,none]⟩
theorem splitTraceStep5 : step splitTrace4 (0, .oldCommit 7 true [0,1]) = splitTrace5 := by
  apply state_ext <;> intro i <;> fin_cases i <;> decide +kernel

theorem splitTrace : Protocol.Steps step initial (unsafePrefix) splitTrace5 :=
  .next splitTraceStep1 (.next splitTraceStep2 (.next splitTraceStep3 (.next splitTraceStep4 (.next splitTraceStep5 (.refl splitTrace5)))))

def DeliveredHandover : Prop := ∀ value : Bool,
    (execute (handover value)).decided 0 = some value ∧
      (execute (handover value)).installed 3 = some value ∧
      (execute (handover value)).decided 3 = some value

theorem delivered_handover : DeliveredHandover := by
  intro value
  cases value
  · rw [execute, falseTrace.fold_eq]; decide +kernel
  · rw [execute, trueTrace.fold_eq]; decide +kernel

def NaiveSwitchForks : Prop :=
    (naiveNewCommit (execute unsafePrefix) 3 false [2,3]).decided 0 = some true ∧
    (naiveNewCommit (execute unsafePrefix) 3 false [2,3]).decided 3 = some false

theorem naive_committee_switch_forks : NaiveSwitchForks := by
  unfold NaiveSwitchForks
  rw [execute, splitTrace.fold_eq]
  decide +kernel

def GuardedSwitchRejects : Prop :=
    (invoke (execute unsafePrefix) 3 (.newCommit 7 false [2,3])).decided 0 = some true ∧
    (invoke (execute unsafePrefix) 3 (.newCommit 7 false [2,3])).decided 3 = none

theorem guarded_switch_rejects : GuardedSwitchRejects := by
  unfold GuardedSwitchRejects
  rw [execute, splitTrace.fold_eq]
  decide +kernel
end Dovetail.Examples.UseCases.CommitteeHandover
