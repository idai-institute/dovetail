import Blanc.Lift.SystemCallAmsterdam
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Events
import DovetailEthereum.Ballot.OtherLogs
import DovetailEthereum.Ballot.Settlement

/-! Model event correspondence through actual message processing and transaction output. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift
open private msgCallOutputAmsterdam from Jaune.Transaction

private theorem recordTouch_logs (rules : ForkRules) (condition : Bool) (address : Adr) (before : Devm) :
    (before.recordTouch rules condition address).logs = before.logs := by
  unfold Devm.recordTouch
  split <;> rfl

/-- Clean raw frame settlement preserves all executed logs. -/
theorem successful_frame_logs (msg : Msg) (raw post : Devm)
    (_fork : SupportedFork msg.benv.stat.fork)
    (settled : (Frame.ofCall msg).settle (.ok raw) = .ok post) (clean : raw.error = none) :
    post.logs = raw.logs := by
  simp only [Frame.settle, Frame.settleMsg, Frame.ofCall, Bool.false_eq_true, ite_false,
    handle_success,
    processMessage.settle, Except.bind_ok, clean, Option.isSome_none, Bool.false_eq_true,
    ite_false, Except.ok.injEq] at settled
  subst post
  exact recordTouch_logs _ _ _ _

/-- Clean actual message processing emits the model's attest events, or no logs for other selectors. -/
theorem message_events
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (post : Devm) (configured : ∃ chain, config.Valid chain)
    (fork : SupportedFork msg.benv.stat.fork) (codeMatches : msg.code = code)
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
      have fork' : SupportedFork (msg.withBenv benv).benv.stat.fork := by
        change SupportedFork benv.stat.fork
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
          have zero := runtime_requires_zero_value codeMatches rfl execution
          by_cases selector : Sevm.selector (initSevm msg) = (0xd1143450 : B256)
          · rw [ite_eq_left selector, logs]
            exact arbitrary_attestation_events config state (initSevm (msg.withBenv benv))
              (initDevm (msg.withBenv benv)) raw configured fork' (initial_frame _ fork' zero) preRep
              codeMatches selector execution
          · rw [ite_eq_right selector, logs]
            have unchanged := runtime_other_preserves_logs (environment := initSevm (msg.withBenv benv)) codeMatches (initial_frame _ fork' zero).1 selector execution
            exact unchanged.trans (initial_frame _ fork' zero).2.2.1

private theorem resolve_exact_code (msg : Msg) (codeMatches : msg.code = code) :
    msg.resolveCodeDelegation = msg := by
  unfold Msg.resolveCodeDelegation ForkRules.delegatedCodeAddress
  rw [codeMatches]
  have exactCode : getDelegatedCodeAddress code = none := by decide +kernel
  simp only [exactCode, ite_self]

/-- A non-creation transaction without authorization-list changes exposes exactly the committed model
logs. Failed transactions expose no logs, even if a raw frame had already emitted some. -/
private theorem legacy_transaction_events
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
        have logs := message_events config state msg post configured (Or.inl fork) codeMatches codeAddress ordinary
          preserved represented frame (Option.isNone_iff_eq_none.mp clean)
        simpa only [clean, Bool.true_and, decide_eq_true_eq, ite_true] using logs
      · rw [ite_eq_right clean] at processed
        cases processed
        simp only [clean, Bool.false_eq_true, Bool.false_and, ite_false]


private theorem failed_amsterdam_logs (rules : StateGasRules) (msg : Msg) (world : Jaune.State)
    (output : MsgCallOutput) (failed : output.error ≠ none)
    (processed : processTopLevelAmsterdam rules msg Frame.ofCall = .ok (world, output)) :
    output.logs = [] := by
  unfold processTopLevelAmsterdam at processed
  cases preparation : prepareTopLevelAmsterdam rules msg with
  | error error =>
      rw [preparation] at processed
      rcases error with ⟨error, machine⟩
      cases error <;> simp only [settleTopLevelPreparationFailure] at processed
      all_goals cases processed
      rfl
  | ok pair =>
      rw [preparation] at processed
      obtain ⟨machine, _, processed⟩ := Except.bind_eq_ok processed
      unfold msgCallOutputAmsterdam at processed
      split at processed
      all_goals obtain ⟨refund, _, final⟩ := Except.bind_eq_ok processed
      all_goals cases final
      all_goals simp_all

/-- Amsterdam preparation changes access tracking without changing fresh frame-local fields. -/
theorem prepared_frame (msg : Msg) (fork : msg.benv.stat.fork = .amsterdam) (zero : msg.value = 0) :
    FrameStart (userEntry msg msg.benv) := by
  have initial := initial_frame msg (Or.inr fork) zero
  unfold userEntry systemCallBase Devm.balReadAccount
  by_cases access : msg.benv.stat.rules.bal.isSome = true
  all_goals simp only [access, ite_true]
  all_goals exact initial

/-- A zero-value transaction with the exact installed code exposes only committed model events,
including Amsterdam's prepared execution and failed-transaction log suppression. -/
theorem transaction_events
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (world : Jaune.State) (output : MsgCallOutput) (configured : ∃ chain, config.Valid chain)
    (fork : SupportedFork msg.benv.stat.fork) (codeMatches : msg.code = code)
    (installed : msg.benv.state.getCode msg.currentTarget = code) (zero : msg.value = 0)
    (target : msg.target.isNone = false) (noAuthorizations : msg.tenv.stat.auths.isEmpty = true)
    (codeAddress : msg.codeAddress = some msg.currentTarget)
    (ordinary : ¬ msg.benv.stat.rules.isPrecomp msg.currentTarget)
    (preserved : msg.value = 0 ∨ State.Protected msg.benv.state msg.currentTarget)
    (represented : Represents config state (initSevm msg) (initDevm msg))
    (processed : processMessageCall msg = .ok (world, output)) :
    output.logs = if output.error.isNone && decide (Sevm.selector (initSevm msg) = (0xd1143450 : B256)) then
      (Dovetail.Ethereum.Ballot.events config state (observedCall (initSevm msg))).map
        (eventLog msg.currentTarget) else [] := by
  rcases fork with old | current
  · exact legacy_transaction_events config state msg world output configured old codeMatches target
      noAuthorizations codeAddress ordinary preserved represented processed
  · by_cases clean : output.error = none
    · have ordinary' : ¬ amsterdamRules.isPrecomp msg.currentTarget := by
        simpa only [amsterdam_rules current] using ordinary
      obtain ⟨raw, execution, _, _, same⟩ := processMessageCall_inv current noAuthorizations target
        installed (by decide +kernel) (by decide +kernel) ordinary'
        (Msg.benvAfterTransfer_of_value_zero zero) processed clean
      obtain ⟨execution⟩ := (exec_iff_exec_eq 0 (userSevm msg code msg.benv)
        (userEntry msg msg.benv) (.ok raw)).mpr execution
      have start := prepared_frame msg current zero
      have represented' : Represents config state (userSevm msg code msg.benv) (userEntry msg msg.benv) := by
        intro slot
        change (msg.benv.state.getStor msg.currentTarget).get slot = _
        exact represented slot
      rw [same]
      simp only [systemCallOutputA, Option.isNone_none, Bool.true_and, decide_eq_true_eq]
      by_cases selector : Sevm.selector (initSevm msg) = (0xd1143450 : B256)
      · rw [ite_eq_left selector]
        exact arbitrary_attestation_events config state (userSevm msg code msg.benv)
          (userEntry msg msg.benv) raw configured (Or.inr current) start represented' rfl selector execution
      · rw [ite_eq_right selector]
        have unchanged := runtime_other_preserves_logs (environment := userSevm msg code msg.benv)
          rfl start.1 selector execution
        exact unchanged.trans start.2.2.1
    · have dirty : output.error.isNone = false := by
        cases h : output.error with
        | none => exact (clean h).elim
        | some error => rfl
      simp only [dirty, Bool.false_and, Bool.false_eq_true, ite_false]
      simp only [processMessageCall, target, Bool.false_eq_true, ite_false,
        processMessageCall.call, amsterdam_stateGas current] at processed
      exact failed_amsterdam_logs amsterdamStateGasRules msg world output clean processed

end DovetailEthereum.Ballot
