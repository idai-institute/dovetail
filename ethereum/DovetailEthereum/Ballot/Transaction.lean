import DovetailEthereum.Ballot.MessageEvents
import DovetailEthereum.Ballot.Trace

/-! Persistent storage correspondence through actual transaction message processing. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift
open private resolve_exact_code from DovetailEthereum.Ballot.MessageEvents
open private processMessageCall_prepared from Blanc.Lift.SystemCallAmsterdam
open private msgCallOutputAmsterdam from Jaune.Transaction

/-- Only clean transaction attestations contribute a model transition. -/
def committedCalls (msg : Msg) (output : MsgCallOutput) : List Dovetail.Ethereum.Ballot.Attestation :=
  if output.error.isNone && decide (Sevm.selector (initSevm msg) = (0xd1143450 : B256)) then
    [observedCall (initSevm msg)] else []

private theorem legacy_transaction_refinement
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (world : Jaune.State) (output : MsgCallOutput) (configured : ∃ chain, config.Valid chain)
    (fork : CoveredFork msg.benv.stat.fork) (codeMatches : msg.code = code)
    (target : msg.target.isNone = false) (noAuthorizations : msg.tenv.stat.auths.isEmpty = true)
    (codeAddress : msg.codeAddress = some msg.currentTarget)
    (ordinary : ¬ msg.benv.stat.rules.isPrecomp msg.currentTarget) (zero : msg.value = 0)
    (represented : Represents config state (initSevm msg) (initDevm msg))
    (processed : processMessageCall msg = .ok (world, output)) :
    StorageAt config (Dovetail.Ethereum.Ballot.run config state (committedCalls msg output)) msg.currentTarget world := by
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
        exact message_refinement config state msg post configured (Or.inl fork) codeMatches codeAddress
          ordinary (Or.inl zero) represented frame
      · rw [ite_eq_right clean] at processed
        cases processed
        exact message_refinement config state msg post configured (Or.inl fork) codeMatches codeAddress
          ordinary (Or.inl zero) represented frame

private theorem output_state (msg : Msg) (post : Devm) (world : Jaune.State) (output : MsgCallOutput)
    (processed : msgCallOutputAmsterdam msg post = .ok (world, output)) :
    world = post.state ∧ output.error = post.error := by
  unfold msgCallOutputAmsterdam at processed
  split at processed
  all_goals obtain ⟨refund, _, final⟩ := Except.bind_eq_ok processed
  all_goals cases final
  all_goals exact ⟨rfl, rfl⟩

/-- Actual zero-value transaction messages preserve exactly the modeled registry state,
including Amsterdam preparation, gas settlement and rollback of failed execution. -/
theorem transaction_refinement
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (msg : Msg) (world : Jaune.State) (output : MsgCallOutput) (configured : ∃ chain, config.Valid chain)
    (fork : SupportedFork msg.benv.stat.fork) (codeMatches : msg.code = code)
    (installed : msg.benv.state.getCode msg.currentTarget = code) (zero : msg.value = 0)
    (target : msg.target.isNone = false) (noAuthorizations : msg.tenv.stat.auths.isEmpty = true)
    (codeAddress : msg.codeAddress = some msg.currentTarget)
    (ordinary : ¬ msg.benv.stat.rules.isPrecomp msg.currentTarget)
    (represented : Represents config state (initSevm msg) (initDevm msg))
    (processed : processMessageCall msg = .ok (world, output)) :
    StorageAt config (Dovetail.Ethereum.Ballot.run config state (committedCalls msg output)) msg.currentTarget world := by
  rcases fork with old | current
  · exact legacy_transaction_refinement config state msg world output configured old codeMatches target
      noAuthorizations codeAddress ordinary zero represented processed
  · have ordinary' : ¬ amsterdamRules.isPrecomp msg.currentTarget := by
      simpa only [amsterdam_rules current] using ordinary
    rw [processMessageCall_prepared current noAuthorizations target installed
      (by simp only [zero, bne_self_eq_false, Bool.false_and]) (by decide +kernel) ordinary'
      (Msg.benvAfterTransfer_of_value_zero zero)] at processed
    cases frame : (Frame.ofCall (userMsg msg code)).settle
        (exec ⟨0, userSevm msg code msg.benv, userEntry msg msg.benv⟩) with
    | error error =>
        simp only [frame, Except.bimap, Except.bind_error] at processed
        cases processed
    | ok post =>
        simp only [frame, Except.bimap, Except.bind_ok, id] at processed
        obtain ⟨worldEq, outputError⟩ := output_state (userMsg msg code) post world output processed
        rw [worldEq]
        unfold committedCalls
        rw [outputError]
        have fork' : SupportedFork (userMsg msg code).benv.stat.fork := Or.inr current
        cases rawEq : exec ⟨0, userSevm msg code msg.benv, userEntry msg msg.benv⟩ with
        | error error =>
            rw [rawEq] at frame
            obtain ⟨world, dirty⟩ := failed_frame_rollback (userMsg msg code) error.2 post error.1 fork' frame
            have none : post.error.isNone = false := by cases h : post.error <;> simp_all
            simp only [ none, Bool.false_and, Bool.false_eq_true, ite_false, Dovetail.Ethereum.Ballot.run]
            rw [world]
            exact represented
        | ok raw =>
            rw [rawEq] at frame
            obtain ⟨errorEq, world⟩ := successful_frame_settlement (userMsg msg code) raw post fork' frame
            cases clean : raw.error with
            | some error =>
                simp only [ errorEq, clean, Option.isNone_some, Bool.false_and,
                  Bool.false_eq_true, ite_false, Dovetail.Ethereum.Ballot.run, world, Option.isSome_some, ite_true]
                exact represented
            | none =>
                obtain ⟨execution⟩ := (exec_iff_exec_eq 0 (userSevm msg code msg.benv)
                  (userEntry msg msg.benv) (.ok raw)).mpr rawEq
                have start := prepared_frame msg current zero
                have represented' : Represents config state (userSevm msg code msg.benv) (userEntry msg msg.benv) := by
                  intro slot
                  change (msg.benv.state.getStor msg.currentTarget).get slot = _
                  exact represented slot
                have result := runtime_refinement config state (userSevm msg code msg.benv)
                  (userEntry msg msg.benv) raw configured (Or.inr current) start represented' rfl execution
                simp only [ errorEq, clean, Option.isNone_none, Bool.true_and,
                  decide_eq_true_eq, world, Option.isSome_none, Bool.false_eq_true, ite_false]
                have sameSelector : Sevm.selector (userSevm msg code msg.benv) = Sevm.selector (initSevm msg) := rfl
                rw [sameSelector] at result
                by_cases selector : Sevm.selector (initSevm msg) = (0xd1143450 : B256)
                · rw [ite_eq_left selector, Dovetail.Ethereum.Ballot.run]
                  rw [ite_eq_left selector] at result
                  exact result.2
                · rw [ite_eq_right selector, Dovetail.Ethereum.Ballot.run]
                  rw [ite_eq_right selector] at result
                  exact result

end DovetailEthereum.Ballot
