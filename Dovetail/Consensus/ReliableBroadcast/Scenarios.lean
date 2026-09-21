import Dovetail.Consensus.ReliableBroadcast.Guarantees
import Dovetail.Protocol.TraceCertificate

/-! Executable reference schedules, including a Byzantine sender which splits
honest ECHOs and then withholds messages. These complement the unbounded proofs;
they are not used to establish the generic protocol properties. -/
namespace Dovetail.Consensus.ReliableBroadcast.Scenarios
abbrev Node := Fin 4
abbrev Command := Action 4 Bool

def correct : Config 4 Bool := ⟨11, 0, true, {3}, 1, fun _ => true⟩
def malicious : Config 4 Bool := ⟨11, 0, true, {0}, 1, fun _ => true⟩
def excessive : Config 4 Bool := ⟨11, 0, true, {0,1}, 1, fun _ => true⟩

def receives (C : Config 4 Bool) (receivers senders : List Node) (p : Phase) (v : Bool) : List Command :=
  receivers.flatMap (fun i => senders.map (fun j => .receive i (message C j p v)))

def honestScript : List Command :=
  [.start] ++ receives correct [0,1,2] [0] .init true ++
  [0,1,2].map (fun i => .echo i true) ++ receives correct [0,1,2] [0,1,2] .echo true ++
  [0,1,2].map (fun i => .ready i true) ++ receives correct [0,1,2] [0,1,2] .ready true ++
  [0,1,2].map (fun i => .deliver i true)

/-- Honest node 3 echoes false. Nodes 1 and 2 see enough true ECHOs to READY
true. Only node 1 initially receives the faulty party's READY and delivers. -/
def splitPrefix : List Command :=
  [.inject (message malicious 0 .init true), .inject (message malicious 0 .init false)] ++
  receives malicious [1,2] [0] .init true ++ receives malicious [3] [0] .init false ++
  [.echo 1 true, .echo 2 true, .echo 3 false, .inject (message malicious 0 .echo true)] ++
  receives malicious [1,2] [0,1,2] .echo true ++ [.ready 1 true, .ready 2 true,
    .inject (message malicious 0 .ready true)] ++
  receives malicious [1] [0,1,2] .ready true ++ [.deliver 1 true]

/-- Every command after the first acceptance uses only honest sends. Node 3
must relay READY(true) despite its own ECHO(false). -/
def recoverySuffix : List Command :=
  receives malicious [1,2,3] [1,2] .echo true ++
  receives malicious [1,2,3] [3] .echo false ++
  receives malicious [1,2,3] [1,2] .ready true ++ [.ready 3 true] ++
  receives malicious [1,2,3] [1,2,3] .ready true ++
  [.deliver 1 true, .deliver 2 true, .deliver 3 true]

def recoveredScript : List Command := splitPrefix ++ recoverySuffix

def floodingScript : List Command :=
  [.inject (message malicious 0 .ready true), .inject (message malicious 0 .echo true)] ++
  List.replicate 10 (.receive 1 (message malicious 0 .ready true)) ++
  List.replicate 10 (.receive 1 (message malicious 0 .echo true)) ++ [.ready 1 true, .deliver 1 true]

def forkScript : List Command :=
  [false,true].flatMap (fun v => [.inject (message excessive 0 .init v)]) ++
  receives excessive [2] [0] .init true ++ receives excessive [3] [0] .init false ++
  [.echo 2 true, .echo 3 false] ++
  [false,true].flatMap (fun v => [0,1].map (fun i => .inject (message excessive i .echo v))) ++
  receives excessive [2] [0,1,2] .echo true ++ receives excessive [3] [0,1,3] .echo false ++
  [.ready 2 true, .ready 3 false] ++
  [false,true].flatMap (fun v => [0,1].map (fun i => .inject (message excessive i .ready v))) ++
  receives excessive [2] [0,1,2] .ready true ++ receives excessive [3] [0,1,3] .ready false ++
  [.deliver 2 true, .deliver 3 false]

/-- A deliberately broken implementation omits the READY amplification rule. -/
def noRelayStep (C : Config 4 Bool) (s : State 4 Bool) (a : Command) : State 4 Bool :=
  match a with
  | .ready i v => if C.faultBound + 1 ≤ (voters C s i .ready v).card ∧
      ¬ (4 - C.faultBound ≤ (voters C s i .echo v).card) then s else step C s a
  | _ => step C s a
def outputs (s : State 4 Bool) : List (Option Bool) := (List.finRange 4).map s.delivered

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem honest_delivery : outputs (execute correct honestScript) = [some true, some true, some true, none] := by decide +kernel
theorem split_first_acceptance :
    outputs (execute malicious splitPrefix) = [none, some true, none, none] ∧
      (execute malicious splitPrefix).echoed 3 = some false := by decide +kernel
theorem recovery_after_equivocation :
    outputs (execute malicious recoveredScript) = [none, some true, some true, some true] ∧
      (execute malicious recoveredScript).echoed 3 = some false := by decide +kernel
theorem duplicate_flood_rejected :
    (voters malicious (execute malicious floodingScript) 1 .ready true).card = 1 ∧
      outputs (execute malicious floodingScript) = [none, none, none, none] := by decide +kernel
theorem excessive_faults_fork :
    outputs (execute excessive forkScript) = [none, none, some true, some false] := by decide +kernel
theorem relay_removal_breaks_recovery :
    outputs (recoveredScript.foldl (noRelayStep malicious) initial) = [none, some true, none, none] := by decide +kernel

theorem recovered_interpreter :
    Protocol.Program.run (Protocol.commandService initial (step malicious)) (Protocol.script recoveredScript) =
      PMF.pure (execute malicious recoveredScript, ()) := interpreter_eq malicious recoveredScript
end Dovetail.Consensus.ReliableBroadcast.Scenarios
