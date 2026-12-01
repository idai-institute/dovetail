import DovetailEthereum.Ballot.Events
import DovetailEthereum.Ballot.OtherLogs
import DovetailEthereum.Ballot.Settlement

/-! Model event correspondence through actual message processing and transaction output. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

private theorem recordTouch_logs (rules : ForkRules) (condition : Bool) (address : Adr) (before : Devm) :
    (before.recordTouch rules condition address).logs = before.logs := by
  unfold Devm.recordTouch
  split <;> rfl

/-- Clean raw frame settlement preserves all executed logs. -/
theorem successful_frame_logs (msg : Msg) (raw post : Devm)
    (fork : CoveredFork msg.benv.stat.fork)
    (settled : (Frame.ofCall msg).settle (.ok raw) = .ok post) (clean : raw.error = none) :
    post.logs = raw.logs := by
  simp only [Frame.settle, Frame.settleMsg, Frame.ofCall, Bool.false_eq_true, ite_false,
    fork.rules_stateGas_none, executeCode.handleErrorWith, executeCode.handleError,
    processMessage.settle, Except.bind_ok, clean, Option.isSome_none, Bool.false_eq_true,
    ite_false, Except.ok.injEq] at settled
  subst post
  exact recordTouch_logs _ _ _ _

/-- Clean actual message processing emits the model's attest events, or no logs for other selectors. -/
theorem message_events
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (post : Devm) (configured : ∃ chain, config.Valid chain)
    (fork : CoveredFork msg.benv.stat.fork) (codeMatches : msg.code = code)
    (codeAddress : msg.codeAddress = some msg.currentTarget)
    (ordinary : ¬ msg.benv.stat.rules.isPrecomp msg.currentTarget)
    (preserved : msg.value = 0 ∨ State.Protected msg.benv.state msg.currentTarget)
    (represented : Represents config state (initSevm msg) (initDevm msg))
    (processed : processMessage msg = .ok post) (clean : post.error = none) :
    post.logs = if Sevm.selector (initSevm msg) = (0xd1143450 : B256) then
      (Dovetail.Ethereum.Ballot.events config state (observedCall (initSevm msg))).map
        (eventLog msg.currentTarget) else [] := by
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
      cases rawEq : exec (initEvm (msg.withBenv benv)) with
      | error error =>
          rw [rawEq] at processed
          have dirty := (failed_frame_rollback msg error.2 post error.1 fork processed).2
          rw [clean] at dirty
          cases dirty
      | ok raw =>
          rw [rawEq] at processed
          have rawClean := (successful_frame_settlement msg raw post fork processed).1.symm.trans clean
          have logs := successful_frame_logs msg raw post fork processed rawClean
          obtain ⟨execution⟩ := (exec_iff_exec_eq 0 (initSevm (msg.withBenv benv))
            (initDevm (msg.withBenv benv)) (.ok raw)).mpr rawEq
          by_cases selector : Sevm.selector (initSevm msg) = (0xd1143450 : B256)
          · rw [ite_eq_left selector, logs]
            exact arbitrary_attestation_events config state (initSevm (msg.withBenv benv))
              (initDevm (msg.withBenv benv)) raw configured fork' (initial_frame _ fork') preRep
              codeMatches selector execution
          · rw [ite_eq_right selector, logs]
            have unchanged := runtime_other_preserves_logs (environment := initSevm (msg.withBenv benv)) codeMatches (initial_frame _ fork').1 selector execution
            exact unchanged.trans (initial_frame _ fork').2.2.1

private theorem resolve_exact_code (msg : Msg) (codeMatches : msg.code = code) :
    msg.resolveCodeDelegation = msg := by
  unfold Msg.resolveCodeDelegation ForkRules.delegatedCodeAddress
  rw [codeMatches]
  have exactCode : getDelegatedCodeAddress code = none := by decide +kernel
  simp only [exactCode, ite_self]

/-- A non-creation transaction without authorization-list changes exposes exactly the committed model
logs. Failed transactions expose no logs, even if a raw frame had already emitted some. -/
theorem transaction_events
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (world : Jaune.State) (output : MsgCallOutput) (configured : ∃ chain, config.Valid chain)
    (fork : CoveredFork msg.benv.stat.fork) (codeMatches : msg.code = code)
    (target : msg.target.isNone = false) (noAuthorizations : msg.tenv.stat.auths.isEmpty = true)
    (codeAddress : msg.codeAddress = some msg.currentTarget)
    (ordinary : ¬ msg.benv.stat.rules.isPrecomp msg.currentTarget)
    (preserved : msg.value = 0 ∨ State.Protected msg.benv.state msg.currentTarget)
    (represented : Represents config state (initSevm msg) (initDevm msg))
    (processed : processMessageCall msg = .ok (world, output)) :
    output.logs = if output.error.isNone && decide (Sevm.selector (initSevm msg) = (0xd1143450 : B256)) then
      (Dovetail.Ethereum.Ballot.events config state (observedCall (initSevm msg))).map
        (eventLog msg.currentTarget) else [] := by
  have authorized : processMessageCall.legacyAuthorization msg = .ok (msg, 0) := by
    simp only [processMessageCall.legacyAuthorization, noAuthorizations, Bool.or_true, ite_true]
  simp only [processMessageCall, target, Bool.false_eq_true, ite_false, processMessageCall.call,
    fork.rules_stateGas_none, authorized, Except.bind_ok, resolve_exact_code msg codeMatches] at processed
  cases frame : processMessage msg with
  | error error =>
      simp only [frame, Except.bimap, Except.bind_error] at processed
      cases processed
  | ok post =>
      simp only [frame, Except.bimap, Except.bind_ok, id] at processed
      by_cases clean : post.error.isNone = true
      · rw [ite_eq_left clean] at processed
        obtain ⟨refund, _, final⟩ := Except.bind_eq_ok processed
        cases final
        have logs := message_events config state msg post configured fork codeMatches codeAddress ordinary
          preserved represented frame (Option.isNone_iff_eq_none.mp clean)
        simpa only [clean, Bool.true_and, decide_eq_true_eq, ite_true] using logs
      · rw [ite_eq_right clean] at processed
        cases processed
        simp only [clean, Bool.false_eq_true, Bool.false_and, ite_false]

end DovetailEthereum.Ballot
