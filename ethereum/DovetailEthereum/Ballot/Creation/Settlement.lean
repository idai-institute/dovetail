import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Creation.Refinement
import DovetailEthereum.Ballot.Settlement

/-! Clean CREATE settlement installs the proved runtime and its initialized registry. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc

set_option maxRecDepth 4096

private theorem initial_creation_storage (msg : Msg) :
    (processCreateMessage.msg msg).benv.state.getStor msg.currentTarget = Stor.empty := by
  change (((msg.benv.state.setStor msg.currentTarget .empty).incrNonce
    msg.currentTarget).get msg.currentTarget).stor = .empty
  rw [State.incrNonce_get_stor]
  split
  · rfl
  · unfold State.setStor
    dsimp only
    split
    · rw [State.get_setPresent_self]
    · rw [State.get_set_self]

private theorem runtime_size : DovetailEthereum.Ballot.code.size = 1634 := by decide +kernel

private theorem bytes_rebuild (bytes : ByteArray) : (⟨⟨bytes.toList⟩⟩ : ByteArray) = bytes := by
  rw [ByteArray.toList_eq_toList_data]

private theorem clean_deposit (msg : Msg) (raw post : Devm)
    (_fork : SupportedFork msg.benv.stat.fork)
    (settled : processCreateMessage.settle msg (.ok raw) = .ok post)
    (clean : post.error = none) :
    raw.error = none ∧ ∃ charged,
      processCreateMessage.chargeCodeGas msg.benv.stat.rules raw = .ok charged ∧
      post = charged.setCode msg.currentTarget ⟨⟨charged.output⟩⟩ := by
  cases rawClean : raw.error with
  | some error =>
      simp only [processCreateMessage.settle, Except.bind_ok, rawClean,
        Option.isNone_some, Bool.false_eq_true, ite_false] at settled
      cases settled
      change raw.error = none at clean
      rw [rawClean] at clean
      cases clean
  | none =>
      refine ⟨rfl, ?_⟩
      simp only [processCreateMessage.settle, Except.bind_ok, rawClean,
        Option.isNone_none, ite_true] at settled
      cases chargedEq : processCreateMessage.chargeCodeGas msg.benv.stat.rules raw with
      | ok charged =>
          rw [chargedEq] at settled
          exact ⟨charged, rfl, (Except.ok.inj settled).symm⟩
      | error error =>
          rw [chargedEq] at settled
          obtain ⟨error, charged⟩ := error
          cases error with
          | halt reason =>
              cases selected : msg.benv.stat.rules.stateGas <;> simp only [selected] at settled
              all_goals cases settled
              all_goals change some (SettledHalt.halt reason) = none at clean
              all_goals cases clean
          | revert => cases settled
          | crypto reason => cases settled
          | internal reason => cases settled

/-- Clean code-deposit settlement retains the constructor's storage and installs its exact output. -/
theorem deployment_settlement (msg : Msg) (raw post : Devm)
    (fork : SupportedFork msg.benv.stat.fork)
    (settled : processCreateMessage.settle msg (.ok raw) = .ok post)
    (clean : post.error = none)
    (output : raw.output = DovetailEthereum.Ballot.code.toList) :
    post.getCode msg.currentTarget = DovetailEthereum.Ballot.code ∧
      post.getStor msg.currentTarget = raw.getStor msg.currentTarget := by
  obtain ⟨_, charged, charge, same⟩ := clean_deposit msg raw post fork settled clean
  have machine := processCreateMessage.chargeCodeGas_ok_eq_setMach charge
  have world : charged.state = raw.state := by rw [machine]; rfl
  have bytes : charged.output = DovetailEthereum.Ballot.code.toList :=
    (congrArg Devm.output machine).trans output
  subst post
  have account : ((charged.setCode msg.currentTarget ⟨⟨charged.output⟩⟩).state.get
      msg.currentTarget) =
      ({ raw.state.get msg.currentTarget with code := DovetailEthereum.Ballot.code } : Acct).clearIfEmpty := by
    change (charged.state.setCode msg.currentTarget _).get msg.currentTarget = _
    unfold State.setCode
    rw [State.setAccount_get_self, world, bytes, bytes_rebuild]
  have occupied : ¬ ({ raw.state.get msg.currentTarget with
      code := DovetailEthereum.Ballot.code } : Acct).Empty := by
    intro empty
    have impossible := empty.1
    change DovetailEthereum.Ballot.code.size = 0 at impossible
    rw [runtime_size] at impossible
    omega
  constructor
  · unfold Devm.getCode Devm.getAcct
    rw [account, Acct.clearIfEmpty_code]
  · unfold Devm.getStor Devm.getAcct
    rw [account, Acct.clearIfEmpty_stor, ite_eq_right occupied]

/-- A clean deployment of the approved creation input installs the proved runtime
with the empty represented registry, including CREATE preparation and code-deposit settlement. -/
theorem deployment_refinement (config : Dovetail.Ethereum.Ballot.Config)
    (msg : Msg) (post : Devm)
    (fork : SupportedFork msg.benv.stat.fork)
    (valid : config.Valid msg.benv.stat.chainId.toNat)
    (codeMatches : msg.code = inputCode config)
    (codeAddress : msg.codeAddress = none) (zero : msg.value = 0)
    (processed : processCreateMessage msg = .ok post) (clean : post.error = none) :
    post.getCode msg.currentTarget = DovetailEthereum.Ballot.code ∧
      Represents config {} (initSevm msg) post := by
  let creation := processCreateMessage.msg msg
  have creationFork : SupportedFork creation.benv.stat.fork := fork
  have transfer : creation.benvAfterTransfer = .ok creation.benv :=
    Msg.benvAfterTransfer_of_value_zero zero
  have self : creation.withBenv creation.benv = creation := by
    cases creation
    rfl
  rw [processCreateMessage_eq] at processed
  cases innerEq : processMessage creation with
  | error error =>
      rw [innerEq] at processed
      cases processed
  | ok inner =>
      rw [innerEq] at processed
      have innerClean := (clean_deposit msg inner post fork processed clean).1
      rw [MessageExecution.processMessage_eq_settle_exec_afterTransfer_of_noCodeAddress
        creation creation.benv transfer codeAddress, self] at innerEq
      cases rawEq : exec (initEvm creation) with
      | error error =>
          rw [rawEq] at innerEq
          have dirty := (failed_frame_rollback creation error.2 inner error.1 creationFork innerEq).2
          rw [innerClean] at dirty
          cases dirty
      | ok raw =>
          rw [rawEq] at innerEq
          have settlement := successful_frame_settlement creation raw inner creationFork innerEq
          have rawClean : raw.error = none := settlement.1.symm.trans innerClean
          obtain ⟨execution⟩ := (exec_iff_exec_eq 0 (initSevm creation)
            (initDevm creation) (.ok raw)).mpr rawEq
          have result := constructor_refinement config (initSevm creation) (initDevm creation) raw
            creationFork valid codeMatches rfl rfl
            (initial_creation_storage msg) execution
          have same : inner = raw.recordTouch creation.benv.stat.rules true creation.currentTarget := by
            simp only [Frame.settle, Frame.settleMsg, Frame.ofCall, Bool.false_eq_true, ite_false,
              handle_success,
              processMessage.settle, Except.bind_ok, rawClean, Option.isSome_none,
              Except.ok.injEq] at innerEq
            exact innerEq.symm
          have output : inner.output = DovetailEthereum.Ballot.code.toList := by
            rw [same, Devm.recordTouch_output]
            exact result.2.2
          obtain ⟨installed, retained⟩ := deployment_settlement msg inner post fork processed clean output
          refine ⟨installed, ?_⟩
          intro slot
          change (post.getStor msg.currentTarget).get slot = _
          rw [retained]
          change (inner.state.getStor msg.currentTarget).get slot = _
          rw [settlement.2, rawClean]
          exact result.2.1 slot

end DovetailEthereum.Ballot.Creation
