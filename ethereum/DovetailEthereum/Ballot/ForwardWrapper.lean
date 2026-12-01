import DovetailEthereum.Ballot.ForwardBody
import DovetailEthereum.Ballot.ForwardEntry

/-! Bounded successful execution through the public ABI wrapper. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

/-- The wrapper composes exact ABI decoding, the complete body and the final STOP. -/
theorem wrapper_forward (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (call : Dovetail.Ethereum.Ballot.Attestation)
    (environment : Sevm) (before : Devm) (chain : Nat) (valid : config.Valid chain)
    (fork : CoveredFork environment.benvStat.fork) (dynamic : environment.isStatic = false)
    (represented : Represents config state environment before)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call)
    (lengthGuard : B256.sltCheck (environment.data.length.toB256 - 4) 64 = 0)
    (rootRead : Sevm.dataWord environment 4 = call.root.val.toB256)
    (choiceRead : Sevm.dataWord environment 36 = call.choice.val.toB256) :
    let updated := Dovetail.Ethereum.Ballot.record config state call
    let oldDone := (state.signed 0 && state.signed 1) && state.signed 2
    let newDone := (updated.signed 0 && updated.signed 1) && updated.signed 2
    ∃ charge, charge ≤ 221000 ∧ ∃ after outputMemory,
      Represents config updated environment after ∧
      after.logs = before.logs ++ [attestedLog environment call.root.val.toB256 call.choice.val.toB256] ++
        (if newDone && !oldDone then [finalizedLog environment call.root.val.toB256 call.choice.val.toB256] else []) ∧
      ∀ gas, 2301 ≤ gas → SFunc.RunExact cert.prog environment
        (St before [0xd1143450] (Mem.empty.write 64 (128 : B256).toBytes) (gas + charge))
        t_017b_c40 (.halted (St after [0xd1143450] outputMemory (gas + 0))) := by
  obtain ⟨cb, bb, after, outputMemory, representedAfter, logs, body⟩ :=
    body_forward config state call environment before (Mem.empty.write 64 (128 : B256).toBytes)
      0x018e [0xd1143450] (by decide) chain valid fork dynamic represented caller accepted (FpM.init 128)
  obtain ⟨cd, bd, decoded⟩ := decoder_forward environment before
    (Mem.empty.write 64 (128 : B256).toBytes) environment.data.length.toB256 0x0189
    call.root.val.toB256 call.choice.val.toB256 [0x018e, 0xd1143450] (by decide) lengthGuard
    rootRead choiceRead (choice_mask_canonical call.choice)
  refine ⟨_, ?_, after, outputMemory, representedAfter, logs, by
    intro gas enough
    xrun
    refine' rx_callK (hj := by rfl) (hc := decoded) ?_
    rotate_left
    xrun
    refine' rx_callKT (hj := by rfl) (hc := body) ?_ ?_
    rotate_left
    · xrun
      exact rx_stop
    · omega⟩
  omega

end DovetailEthereum.Ballot
