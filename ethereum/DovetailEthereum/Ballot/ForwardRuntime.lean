import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardWrapper

/-! Sufficient-gas progress for the exact deployed runtime. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

/-- Actual ABI guards and accepted model fields have a successful runtime execution within 1,000,000 frame gas. -/
theorem runtime_forward (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (call : Dovetail.Ethereum.Ballot.Attestation)
    (environment : Sevm) (before : Devm) (chain : Nat) (valid : config.Valid chain)
    (fork : SupportedFork environment.benvStat.fork) (frame : FrameStart before)
    (represented : Represents config state environment before)
    (codeMatches : environment.code = code) (zeroValue : environment.value = 0)
    (dynamic : environment.isStatic = false)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (lengthGuard : B256.ltCheck environment.data.length.toB256 4 = 0)
    (decoderGuard : B256.sltCheck (environment.data.length.toB256 - 4) 64 = 0)
    (rootRead : Sevm.dataWord environment 4 = call.root.val.toB256)
    (choiceRead : Sevm.dataWord environment 36 = call.choice.val.toB256)
    (enough : 1000000 ≤ before.gasLeft) :
    let updated := Dovetail.Ethereum.Ballot.record config state call
    let oldDone := (state.signed 0 && state.signed 1) && state.signed 2
    let newDone := (updated.signed 0 && updated.signed 1) && updated.signed 2
    ∃ after, Nonempty (Exec 0 environment before (.ok after)) ∧
      Represents config updated environment after ∧
      after.logs = [attestedLog environment call.root.val.toB256 call.choice.val.toB256] ++
        (if newDone && !oldDone then [finalizedLog environment call.root.val.toB256 call.choice.val.toB256] else []) := by
  obtain ⟨cw, bw, credit, after, outputMemory, representedAfter, logs, wrapper⟩ :=
    wrapper_forward config state call environment before chain valid fork dynamic represented caller accepted
      decoderGuard rootRead choiceRead
  obtain ⟨cd, bd, dispatcher⟩ := dispatch_forward environment before fork zeroValue lengthGuard selector
  have run := compose_forward (fun gas _ => dispatcher gas) wrapper
  have chargeBound : cd + cw ≤ before.gasLeft := by omega
  have reserve : 2301 ≤ before.gasLeft - (cd + cw) := by omega
  have executed := run (before.gasLeft - (cd + cw)) reserve
  rw [Nat.sub_add_cancel chargeBound, ← St.self frame.1 frame.2.1] at executed
  refine ⟨_, runtime_realizes codeMatches ⟨_, rfl, executed⟩, ?_, ?_⟩
  · exact representedAfter
  · change after.logs = _
    simpa only [frame.2.2.1, List.nil_append] using logs

/-- Every accepted bounded canonical call succeeds with a conservative 1,000,000 frame-gas allowance. -/
theorem attestation_progress_bounded
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (call : Dovetail.Ethereum.Ballot.Attestation) (environment : Sevm) (before : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (input : CallInput environment call) (accepted : Dovetail.Ethereum.Ballot.Accepts config state call)
    (bounded : environment.data.length ≤ 1_048_576) (enough : 1000000 ≤ before.gasLeft) :
    ∃ after, Nonempty (Exec 0 environment before (.ok after)) ∧
      Represents config (Dovetail.Ethereum.Ballot.step config state call) environment after := by
  obtain ⟨chain, valid⟩ := configured
  obtain ⟨suffix, data⟩ := input.2.2.2.2
  obtain ⟨lengthGuard, decoderGuard⟩ := calldata_length_guards data bounded
  have zeroValue : environment.value = 0 := input.2.2.1.trans (by rw [accepted.1]; rfl)
  have dynamic : environment.isStatic = false := by
    have writable := input.2.2.2.1.trans accepted.2.1
    cases h : environment.isStatic
    · rfl
    · rw [h] at writable
      cases writable
  obtain ⟨after, executed, result, _⟩ := runtime_forward config state call environment before chain valid
    fork frame represented input.1 zeroValue dynamic input.2.1 accepted (calldata_selector data)
    lengthGuard decoderGuard (calldata_root data) (calldata_choice data) enough
  refine ⟨after, executed, ?_⟩
  simpa only [Dovetail.Ethereum.Ballot.step, ite_true, accepted] using result

/-- The original public sufficient-gas obligation follows from the tighter runtime bound. -/
theorem attestation_progress : AttestationProgress := by
  intro config state call environment before configured fork frame represented input accepted bounded enough
  exact attestation_progress_bounded config state call environment before configured fork frame represented
    input accepted bounded (by omega)

end DovetailEthereum.Ballot
