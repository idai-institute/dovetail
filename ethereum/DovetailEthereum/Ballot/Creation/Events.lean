import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Creation.Settlement
import DovetailEthereum.Ballot.MessageEvents

/-! Absence of constructor events through clean CREATE settlement. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc
open private clean_deposit from DovetailEthereum.Ballot.Creation.Settlement

private theorem deposit_logs (msg : Msg) (raw post : Devm)
    (fork : SupportedFork msg.benv.stat.fork)
    (settled : processCreateMessage.settle msg (.ok raw) = .ok post) (clean : post.error = none) :
    post.logs = raw.logs := by
  obtain ⟨_, charged, charge, same⟩ := clean_deposit msg raw post fork settled clean
  have machine := processCreateMessage.chargeCodeGas_ok_eq_setMach charge
  have kept : charged.logs = raw.logs := by rw [machine]; rfl
  subst post
  change (charged.setCode msg.currentTarget _).logs = raw.logs
  unfold Devm.setCode Devm.clearStorageWritesIfEmpty
  split <;> exact kept

/-- Clean execution and CREATE code deposit of the exact approved input emits no deployment logs. -/
theorem deployment_preserves_logs (config : Dovetail.Ethereum.Ballot.Config)
    (msg : Msg) (post : Devm) (fork : SupportedFork msg.benv.stat.fork)
    (codeMatches : msg.code = inputCode config)
    (codeAddress : msg.codeAddress = none) (zero : msg.value = 0)
    (processed : processCreateMessage msg = .ok post) (clean : post.error = none) : post.logs = [] := by
  let creation := processCreateMessage.msg msg
  have creationFork : SupportedFork creation.benv.stat.fork := fork
  have transfer : creation.benvAfterTransfer = .ok creation.benv := Msg.benvAfterTransfer_of_value_zero zero
  have self : creation.withBenv creation.benv = creation := by cases creation; rfl
  rw [processCreateMessage_eq] at processed
  cases innerEq : processMessage creation with
  | error error =>
      rw [innerEq] at processed
      cases processed
  | ok inner =>
      rw [innerEq] at processed
      have innerClean := (clean_deposit msg inner post fork processed clean).1
      have deposited := deposit_logs msg inner post fork processed clean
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
          have rawClean := (successful_frame_settlement creation raw inner creationFork innerEq).1.symm.trans innerClean
          have settled := successful_frame_logs creation raw inner creationFork innerEq rawClean
          obtain ⟨execution⟩ := (exec_iff_exec_eq 0 (initSevm creation)
            (initDevm creation) (.ok raw)).mpr rawEq
          have silent := constructor_preserves_logs config codeMatches execution
          exact deposited.trans (settled.trans (silent.trans (initial_frame creation creationFork zero).2.2.1))

end DovetailEthereum.Ballot.Creation
