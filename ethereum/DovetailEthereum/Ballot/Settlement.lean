import DovetailEthereum.Ballot.Arbitrary
import Jaune.MessageExecution

/-! Persistent-state refinement through the actual message entry and settlement. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

/-- The selected forks initialize every contract frame with the fresh local state
required by the runtime theorem. No initial access-list contents are assumed. -/
theorem initial_frame (msg : Msg) (fork : CoveredFork msg.benv.stat.fork) :
    FrameStart (initDevm msg) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  change (match msg.benv.stat.rules.stateGas with
    | none => []
    | some _ => _) = []
  rw [fork.rules_stateGas_none]

/-- On the selected forks, a failed raw frame rolls persistent state back to the
message entry snapshot. This follows the EVM settlement, not a local model convention. -/
theorem failed_frame_rollback (msg : Msg) (raw post : Devm) (error : EvmError)
    (fork : CoveredFork msg.benv.stat.fork)
    (settled : (Frame.ofCall msg).settle (.error (error, raw)) = .ok post) :
    post.state = msg.benv.state ∧ post.error.isSome = true := by
  simp only [Frame.settle, Frame.settleMsg, Frame.ofCall, Bool.false_eq_true, ite_false,
    fork.rules_stateGas_none, executeCode.handleErrorWith] at settled
  cases error <;>
    simp only [executeCode.handleError, processMessage.settle, Except.bind_ok,
      Except.bind_error, Devm.withError, Devm.withGasLeft, Devm.setMeta, Devm.error,
      Option.isSome_some, ite_true, Except.ok.injEq] at settled
  all_goals cases settled
  all_goals rw [Devm.recordTouch_state, Devm.recordTouch_error]; exact ⟨rfl, rfl⟩

/-- Clean raw settlement keeps its executed state; dirty raw settlement restores
entry state even if the raw execution happened to return an `.ok` constructor. -/
theorem successful_frame_settlement (msg : Msg) (raw post : Devm)
    (fork : CoveredFork msg.benv.stat.fork)
    (settled : (Frame.ofCall msg).settle (.ok raw) = .ok post) :
    post.error = raw.error ∧
      post.state = if raw.error.isSome then msg.benv.state else raw.state := by
  simp only [Frame.settle, Frame.settleMsg, Frame.ofCall, Bool.false_eq_true, ite_false,
    fork.rules_stateGas_none, executeCode.handleErrorWith, executeCode.handleError,
    processMessage.settle, Except.bind_ok] at settled
  split at settled <;> simp only [Except.ok.injEq] at settled <;> subst post
  · rw [Devm.recordTouch_error, Devm.recordTouch_state, ite_eq_left ‹_›]
    exact ⟨rfl, rfl⟩
  · rw [Devm.recordTouch_error, Devm.recordTouch_state, ite_eq_right ‹_›]
    exact ⟨rfl, rfl⟩

/-- The model records only clean, settled attest calls; getters and failed calls
contribute no registry transition. -/
def settledCalls (msg : Msg) (post : Devm) : List Dovetail.Ethereum.Ballot.Attestation :=
  if post.error.isNone && decide (Sevm.selector (initSevm msg) = (0xd1143450 : B256)) then
    [observedCall (initSevm msg)] else []

/-- Actual EVM message processing refines the registry, including value transfer,
ABI dispatch, exceptional halts and rollback. The protected-account premise
prevents entry transfers from creating a replacement for the deployed account. -/
theorem message_refinement
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (post : Devm) (configured : ∃ chain, config.Valid chain)
    (fork : CoveredFork msg.benv.stat.fork) (codeMatches : msg.code = code)
    (codeAddress : msg.codeAddress = some msg.currentTarget)
    (ordinary : ¬ msg.benv.stat.rules.isPrecomp msg.currentTarget)
    (preserved : msg.value = 0 ∨ State.Protected msg.benv.state msg.currentTarget)
    (represented : Represents config state (initSevm msg) (initDevm msg))
    (processed : processMessage msg = .ok post) :
    Represents config (Dovetail.Ethereum.Ballot.run config state (settledCalls msg post))
      (initSevm msg) post := by
  cases transfer : msg.benvAfterTransfer with
  | error error =>
      simp only [processMessage, runFrame, Frame.enter, Frame.ofCall, transfer,
        Frame.settleMsg, processMessage.settle, Except.bind_error, Bool.false_eq_true,
        ite_false] at processed
      cases processed
  | ok benv =>
      have stat : benv.stat = msg.benv.stat := benvAfterTransfer_stat transfer
      have fork' : CoveredFork (msg.withBenv benv).benv.stat.fork := by
        change CoveredFork benv.stat.fork
        rw [stat]
        exact fork
      rw [MessageExecution.processMessage_eq_settle_exec_afterTransfer_of_notPrecompile
        msg benv msg.currentTarget transfer codeAddress (by rw [stat]; exact ordinary)] at processed
      have preRep : Represents config state (initSevm (msg.withBenv benv)) (initDevm (msg.withBenv benv)) := by
        intro slot
        change (benv.state.getStor msg.currentTarget).get slot = _
        rw [benvAfterTransfer_ok_getStor transfer msg.currentTarget preserved]
        exact represented slot
      have initial : RepresentsWorld config state (initSevm msg) msg.benv.state := represented
      cases rawEq : exec (initEvm (msg.withBenv benv)) with
      | error error =>
          rw [rawEq] at processed
          obtain ⟨world, dirty⟩ := failed_frame_rollback msg error.2 post error.1 fork processed
          have empty : settledCalls msg post = [] := by
            unfold settledCalls
            cases equal : post.error <;> simp_all
          rw [empty, Dovetail.Ethereum.Ballot.run]
          change RepresentsWorld config state (initSevm msg) post.state
          rw [world]
          exact initial
      | ok raw =>
          rw [rawEq] at processed
          obtain ⟨errorEq, world⟩ := successful_frame_settlement msg raw post fork processed
          cases clean : raw.error with
          | some error =>
              have empty : settledCalls msg post = [] := by simp [settledCalls, errorEq, clean]
              rw [empty, Dovetail.Ethereum.Ballot.run]
              change RepresentsWorld config state (initSevm msg) post.state
              rw [world, clean]
              exact initial
          | none =>
              obtain ⟨execution⟩ := (exec_iff_exec_eq 0 (initSevm (msg.withBenv benv))
                (initDevm (msg.withBenv benv)) (.ok raw)).mpr rawEq
              have result := runtime_refinement config state (initSevm (msg.withBenv benv))
                (initDevm (msg.withBenv benv)) raw configured fork' (initial_frame _ fork')
                preRep codeMatches execution
              have sameCall : observedCall (initSevm (msg.withBenv benv)) = observedCall (initSevm msg) := rfl
              have sameSelector : Sevm.selector (initSevm (msg.withBenv benv)) = Sevm.selector (initSevm msg) := rfl
              rw [sameCall, sameSelector] at result
              by_cases selector : Sevm.selector (initSevm msg) = (0xd1143450 : B256)
              · rw [ite_eq_left selector] at result
                simp only [settledCalls, errorEq, clean, Option.isNone_none, selector, decide_true,
                  Bool.and_self, ite_true, Dovetail.Ethereum.Ballot.run]
                change RepresentsWorld config (Dovetail.Ethereum.Ballot.step config state
                  (observedCall (initSevm msg))) (initSevm msg) post.state
                rw [world, clean]
                exact result.2
              · rw [ite_eq_right selector] at result
                simp only [settledCalls, errorEq, clean, Option.isNone_none, selector, decide_false,
                  Bool.and_false, Bool.false_eq_true, ite_false, Dovetail.Ethereum.Ballot.run]
                change RepresentsWorld config state (initSevm msg) post.state
                rw [world, clean]
                exact result

end DovetailEthereum.Ballot
