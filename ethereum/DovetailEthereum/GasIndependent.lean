import DovetailEthereum.StorageGas
import Blanc.GasErasure
import Blanc.Lift.Silent
import Blanc.CompiledFixedInvariance
import Batteries.Tactic.OpenPrivate

/-! Successful instruction effects agree when only remaining gas differs. -/

namespace DovetailEthereum.GasIndependent

open Jaune Blanc Blanc.Lift
open private Blanc.run_add Blanc.run_mul Blanc.run_sub Blanc.run_div Blanc.run_lt Blanc.run_gt Blanc.run_eq Blanc.run_iszero Blanc.run_and Blanc.run_xor Blanc.run_shr Blanc.run_caller Blanc.run_callvalue Blanc.run_calldataload Blanc.run_calldatasize Blanc.run_timestamp Blanc.run_pop Blanc.run_mload Blanc.run_mstore Blanc.run_sload Blanc.run_sstore Blanc.run_dup Blanc.run_swap from Blanc.GasErasure
open private Blanc.applyBinary_eqModGas Blanc.applyUnary_eqModGas from Blanc.GasErasure

/-- The extra word operations used by this runtime do not inspect remaining gas. -/
def extraWord : Rinst → Bool
  | .or | .not | .shl | .slt => true
  | _ => false

/-- Successful executions of the extra word operations agree outside remaining gas. -/
theorem word_congr {environment : Sevm} {before after other result : Devm} {instruction : Rinst}
    {pc otherPc : Nat} (supported : extraWord instruction = true)
    (left : Rinst.run ⟨pc, environment, before⟩ instruction = .ok after)
    (right : Rinst.run ⟨otherPc, environment, other⟩ instruction = .ok result)
    (same : Devm.EqModGas before other) : Devm.EqModGas after result := by
  cases instruction <;> simp only [extraWord] at supported
  case or =>
    simp only [Rinst.run, Rinst.runCore] at left right
    exact Blanc.applyBinary_eqModGas left right same
  case not =>
    simp only [Rinst.run, Rinst.runCore] at left right
    exact Blanc.applyUnary_eqModGas left right same
  case slt =>
    simp only [Rinst.run, Rinst.runCore] at left right
    exact Blanc.applyBinary_eqModGas left right same
  case shl =>
    simp only [Rinst.run, Rinst.runCore] at left right
    split at left
    · rename_i enabled
      simp only [enabled, ite_true] at right
      exact Blanc.applyBinary_eqModGas left right same
    · cases left
  all_goals exact absurd supported (by decide +kernel)

/-- Appending the same event preserves agreement outside remaining gas. -/
theorem add_log_congr {left right : Devm} (same : Devm.EqModGas left right) (event : Log) :
    Devm.EqModGas (left.addLog event) (right.addLog event) := by
  exact { same with logs := (by
    change left.logs ++ [event] = right.logs ++ [event]
    rw [same.logs]) }

/-- A fixed-length stack pop produces the same topics and equivalent residual states. -/
theorem pop_many_congr {left right after result : Devm} {xs ys : List B256} {n : Nat}
    (same : Devm.EqModGas left right)
    (first : left.popN n = .ok (xs, after))
    (second : right.popN n = .ok (ys, result)) :
    xs = ys ∧ Devm.EqModGas after result := by
  obtain ⟨xsLength, p⟩ := Devm.pop_of_popN first
  obtain ⟨ysLength, q⟩ := Devm.pop_of_popN second
  have stack : xs ++ after.stack = ys ++ result.stack := p.stack.symm.trans (same.stack.trans q.stack)
  have words : xs = ys := by
    calc
      xs = (xs ++ after.stack).take n := by rw [← xsLength]; simp
      _ = (ys ++ result.stack).take n := congrArg (List.take n) stack
      _ = ys := by rw [← ysLength]; simp
  refine ⟨words, ?_⟩
  have rest : after.stack = result.stack := by rw [words] at stack; exact List.append_cancel_left stack
  refine ⟨rest, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p.memory.symm.trans (same.memory.trans q.memory)
  · exact p.logs.symm.trans (same.logs.trans q.logs)
  · exact p.refundCounter.symm.trans (same.refundCounter.trans q.refundCounter)
  · exact p.output.symm.trans (same.output.trans q.output)
  · exact p.accountsToDelete.symm.trans (same.accountsToDelete.trans q.accountsToDelete)
  · exact p.returnData.symm.trans (same.returnData.trans q.returnData)
  · exact p.error.symm.trans (same.error.trans q.error)
  · exact p.accessedAddresses.symm.trans (same.accessedAddresses.trans q.accessedAddresses)
  · exact p.accessedStorageKeys.symm.trans (same.accessedStorageKeys.trans q.accessedStorageKeys)
  · exact p.state.symm.trans (same.state.trans q.state)
  · exact p.createdAccounts.symm.trans (same.createdAccounts.trans q.createdAccounts)
  · exact p.transientStorage.symm.trans (same.transientStorage.trans q.transientStorage)
  · exact p.stateGas.symm.trans (same.stateGas.trans q.stateGas)
  · exact p.accountReads.symm.trans (same.accountReads.trans q.accountReads)
  · exact p.storageReads.symm.trans (same.storageReads.trans q.storageReads)
  · exact p.storageWrites.symm.trans (same.storageWrites.trans q.storageWrites)
  · exact p.touchedAccounts.symm.trans (same.touchedAccounts.trans q.touchedAccounts)

/-- Equal-length control-flow pops select the same path and preserve gas-independent agreement. -/
theorem pop_burn_congr {left right after result : Devm} {xs ys : List B256}
    (same : Devm.EqModGas left right)
    (p : Devm.PopBurn xs left after) (q : Devm.PopBurn ys right result)
    (lengths : xs.length = ys.length) :
    xs = ys ∧ Devm.EqModGas after result := by
  have stack : xs ++ after.stack = ys ++ result.stack := p.stack.symm.trans (same.stack.trans q.stack)
  have words : xs = ys := by
    calc
      xs = (xs ++ after.stack).take xs.length := by simp
      _ = (ys ++ result.stack).take xs.length := congrArg (List.take xs.length) stack
      _ = ys := by rw [lengths]; simp
  refine ⟨words, ?_⟩
  have rest : after.stack = result.stack := by rw [words] at stack; exact List.append_cancel_left stack
  refine ⟨rest, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p.memory.symm.trans (same.memory.trans q.memory)
  · exact p.logs.symm.trans (same.logs.trans q.logs)
  · exact p.refundCounter.symm.trans (same.refundCounter.trans q.refundCounter)
  · exact p.output.symm.trans (same.output.trans q.output)
  · exact p.accountsToDelete.symm.trans (same.accountsToDelete.trans q.accountsToDelete)
  · exact p.returnData.symm.trans (same.returnData.trans q.returnData)
  · exact p.error.symm.trans (same.error.trans q.error)
  · exact p.accessedAddresses.symm.trans (same.accessedAddresses.trans q.accessedAddresses)
  · exact p.accessedStorageKeys.symm.trans (same.accessedStorageKeys.trans q.accessedStorageKeys)
  · exact p.state.symm.trans (same.state.trans q.state)
  · exact p.createdAccounts.symm.trans (same.createdAccounts.trans q.createdAccounts)
  · exact p.transientStorage.symm.trans (same.transientStorage.trans q.transientStorage)
  · exact p.stateGas.symm.trans (same.stateGas.trans q.stateGas)
  · exact p.accountReads.symm.trans (same.accountReads.trans q.accountReads)
  · exact p.storageReads.symm.trans (same.storageReads.trans q.storageReads)
  · exact p.storageWrites.symm.trans (same.storageWrites.trans q.storageWrites)
  · exact p.touchedAccounts.symm.trans (same.touchedAccounts.trans q.touchedAccounts)

/-- Successful LOG instructions append the same bytes and topics when only gas differs. -/
theorem log_congr {environment : Sevm} {before after other result : Devm} {count : Fin 5}
    {pc otherPc : Nat}
    (left : Rinst.run ⟨pc, environment, before⟩ (.log count) = .ok after)
    (right : Rinst.run ⟨otherPc, environment, other⟩ (.log count) = .ok result)
    (same : Devm.EqModGas before other) : Devm.EqModGas after result := by
  simp only [Rinst.run, Rinst.runCore] at left right
  obtain ⟨⟨offset, a⟩, popA, left⟩ := Except.bind_eq_ok left
  obtain ⟨⟨offset', b⟩, popB, right⟩ := Except.bind_eq_ok right
  obtain ⟨rfl, same⟩ := same.of_popToNat popA popB
  obtain ⟨⟨size, a'⟩, popA', left⟩ := Except.bind_eq_ok left
  obtain ⟨⟨size', b'⟩, popB', right⟩ := Except.bind_eq_ok right
  obtain ⟨rfl, same⟩ := same.of_popToNat popA' popB'
  obtain ⟨⟨topics, a''⟩, popA'', left⟩ := Except.bind_eq_ok left
  obtain ⟨⟨topics', b''⟩, popB'', right⟩ := Except.bind_eq_ok right
  obtain ⟨rfl, same⟩ := pop_many_congr same popA'' popB''
  obtain ⟨chargedA, chargeA, left⟩ := Except.bind_eq_ok left
  obtain ⟨chargedB, chargeB, right⟩ := Except.bind_eq_ok right
  have same := same.of_burn (Devm.burn_of_chargeGas chargeA) (Devm.burn_of_chargeGas chargeB)
  obtain ⟨_, _, left⟩ := Except.bind_eq_ok left
  obtain ⟨_, _, right⟩ := Except.bind_eq_ok right
  have memory := same.memRead_congr (i := offset) (n := size)
  cases left
  cases right
  rw [memory.1]
  exact add_log_congr memory.2 _

/-- The runtime instruction whitelist excludes operations that inspect remaining gas. -/
def instructionFree (instruction : Ninst) : Bool :=
  Blanc.Ninst.gasFree instruction || match instruction with
    | .reg (.log _) => true
    | .reg regular => extraWord regular
    | _ => false

/-- The original opcode whitelist remains gas-congruent with state-gas storage semantics enabled. -/
theorem original_instruction_congr {environment : Sevm} {before after other result : Devm} {instruction : Ninst}
    (supported : Ninst.gasFree instruction = true)
    (left : Ninst.Run environment before instruction after)
    (right : Ninst.Run environment other instruction result)
    (same : Devm.EqModGas before other) : Devm.EqModGas after result := by
  cases instruction with
  | reg regular =>
    have leftRun := left
    have rightRun := right
    obtain ⟨pc, left⟩ := of_run_reg left
    obtain ⟨pc', right⟩ := of_run_reg right
    simp only [Ninst.gasFree] at supported
    cases regular <;> simp only [Rinst.gasFree] at supported
    case add => exact Blanc.run_add left right same
    case mul => exact Blanc.run_mul left right same
    case sub => exact Blanc.run_sub left right same
    case div => exact Blanc.run_div left right same
    case lt => exact Blanc.run_lt left right same
    case gt => exact Blanc.run_gt left right same
    case eq => exact Blanc.run_eq left right same
    case iszero => exact Blanc.run_iszero left right same
    case and => exact Blanc.run_and left right same
    case xor => exact Blanc.run_xor left right same
    case shr => exact Blanc.run_shr left right same
    case caller => exact Blanc.run_caller left right same
    case callvalue => exact Blanc.run_callvalue left right same
    case calldataload => exact Blanc.run_calldataload left right same
    case calldatasize => exact Blanc.run_calldatasize left right same
    case timestamp => exact Blanc.run_timestamp left right same
    case pop => exact Blanc.run_pop left right same
    case mload => exact Blanc.run_mload left right same
    case mstore => exact Blanc.run_mstore left right same
    case sload => exact Blanc.run_sload left right same
    case sstore =>
      cases rules : environment.benvStat.rules.stateGas with
      | none => exact Blanc.run_sstore left right same rules
      | some state => exact state_gas_store_congr rules leftRun rightRun same
    case dup => exact Blanc.run_dup left right same
    case swap => exact Blanc.run_swap left right same
    all_goals exact absurd supported (by decide +kernel)
  | push bytes bounded => exact same.of_pushBurn (of_run_push left) (of_run_push right)
  | exec operation => simp [Ninst.gasFree] at supported
  | dupn operation => simp [Ninst.gasFree] at supported
  | swapn operation => simp [Ninst.gasFree] at supported
  | exchange operation => simp [Ninst.gasFree] at supported

/-- Successful whitelisted instructions agree on every component except remaining gas. -/
theorem instruction_congr {environment : Sevm} {before after other result : Devm} {instruction : Ninst}
    (supported : instructionFree instruction = true)
    (left : Ninst.Run environment before instruction after)
    (right : Ninst.Run environment other instruction result)
    (same : Devm.EqModGas before other) : Devm.EqModGas after result := by
  simp only [instructionFree, Bool.or_eq_true] at supported
  rcases supported with original | extra
  · exact original_instruction_congr original left right same
  · cases instruction with
    | reg regular =>
      obtain ⟨pc, left⟩ := of_run_reg left
      obtain ⟨pc', right⟩ := of_run_reg right
      cases regular <;> simp only [extraWord, Bool.false_eq_true] at extra
      all_goals first
        | exact word_congr rfl left right same
        | exact log_congr left right same
    | _ => cases extra

/-- A structured program is gas-independent only when every regular instruction is admitted,
and it has no selfdestruction or explicit program-counter nodes. -/
def treeFree : SFunc → Bool
  | .branch first second => treeFree first && treeFree second
  | .branchTo first _ => treeFree first
  | .last terminal => terminal != .selfdestruct
  | .next instruction next => instructionFree instruction && treeFree next
  | .dest next => treeFree next
  | .jump _ => true
  | .callNext _ next => treeFree next
  | .ret => true
  | .pcAt _ _ => false
  | .undefined => true

/-- Returned internal frames agree outside gas; completed frames emit identical log sequences. -/
def OutcomeAgreement : Outcome → Outcome → Prop
  | .returned left, .returned right => Devm.EqModGas left right
  | .halted left, .halted right => left.logs = right.logs
  | _, _ => False

private theorem terminal_logs {environment : Sevm} {before after : Devm} {instruction : Linst}
    (noDestruct : instruction ≠ .selfdestruct)
    (executed : Linst.Run environment before instruction (.ok after)) : after.logs = before.logs := by
  open scoped LogOutputHinv in
    cases instruction <;> first
      | exact (noDestruct rfl).elim
      | exact (Linst.Hinv.inv (f := Devm.logs) executed).symm

/-- Two successful runs of the same admitted program take the same branches and emit the same logs,
even when their initial gas allowances differ. -/
theorem run_congr {fs : List SFunc} {environment : Sevm}
    (closed : ∀ {index : Nat} {entry : SFunc}, fs[index]? = some entry → treeFree entry = true)
    {before other : Devm} {tree : SFunc} {outcome result : Outcome}
    (left : SFunc.Run fs environment before tree outcome)
    (supported : treeFree tree = true) (same : Devm.EqModGas before other)
    (right : SFunc.Run fs environment other tree result) : OutcomeAgreement outcome result := by
  induction left generalizing other result with
  | zero d pop tail ih =>
    simp only [treeFree, Bool.and_eq_true] at supported
    cases right with
    | zero d' pop' tail' =>
      exact ih supported.1 (pop_burn_congr same pop pop' rfl).2 tail'
    | succ d' flag nonzero pop' tail' =>
      have words := (pop_burn_congr same pop pop' rfl).1
      have flagZero : flag = 0 := (List.cons.inj (List.cons.inj words).2).1.symm
      exact (nonzero flagZero).elim
  | succ d flag nonzero pop tail ih =>
    simp only [treeFree, Bool.and_eq_true] at supported
    cases right with
    | zero d' pop' tail' =>
      have words := (pop_burn_congr same pop pop' rfl).1
      have flagZero : flag = 0 := (List.cons.inj (List.cons.inj words).2).1
      exact (nonzero flagZero).elim
    | succ d' flag' nonzero' pop' tail' =>
      exact ih supported.2 (pop_burn_congr same pop pop' rfl).2 tail'
  | toZero d pop tail ih =>
    cases right with
    | toZero d' pop' tail' =>
      exact ih supported (pop_burn_congr same pop pop' rfl).2 tail'
    | toSucc d' flag nonzero lookup pop' tail' =>
      have words := (pop_burn_congr same pop pop' rfl).1
      have flagZero : flag = 0 := (List.cons.inj (List.cons.inj words).2).1.symm
      exact (nonzero flagZero).elim
  | toSucc d flag nonzero lookup pop tail ih =>
    cases right with
    | toZero d' pop' tail' =>
      have words := (pop_burn_congr same pop pop' rfl).1
      have flagZero : flag = 0 := (List.cons.inj (List.cons.inj words).2).1
      exact (nonzero flagZero).elim
    | toSucc d' flag' nonzero' lookup' pop' tail' =>
      have equal := Option.some.inj (lookup.symm.trans lookup')
      subst equal
      exact ih (closed lookup) (pop_burn_congr same pop pop' rfl).2 tail'
  | last executed =>
    cases right with
    | last executed' =>
      have terminal := supported
      simp only [treeFree, bne_iff_ne] at terminal
      exact (terminal_logs terminal executed).trans
        (same.logs.trans (terminal_logs terminal executed').symm)
  | next step tail ih =>
    simp only [treeFree, Bool.and_eq_true] at supported
    cases right with
    | next step' tail' =>
      exact ih supported.2 (instruction_congr supported.1 step step' same) tail'
  | dest burned tail ih =>
    cases right with
    | dest burned' tail' => exact ih supported (same.of_burn burned burned') tail'
  | jump d lookup pop tail ih =>
    cases right with
    | jump d' lookup' pop' tail' =>
      have equal := Option.some.inj (lookup.symm.trans lookup')
      subst equal
      exact ih (closed lookup) (same.of_popBurn pop pop').2 tail'
  | ret d pop =>
    cases right with
    | ret d' pop' => exact (same.of_popBurn pop pop').2
  | callHalt d lookup pop callee ih =>
    cases right with
    | callHalt d' lookup' pop' callee' =>
      have equal := Option.some.inj (lookup.symm.trans lookup')
      subst equal
      exact ih (closed lookup) (same.of_popBurn pop pop').2 callee'
    | callRet d' lookup' pop' callee' tail' =>
      have equal := Option.some.inj (lookup.symm.trans lookup')
      subst equal
      exact (ih (closed lookup) (same.of_popBurn pop pop').2 callee').elim
  | callRet d lookup pop callee tail ihCallee ihTail =>
    cases right with
    | callHalt d' lookup' pop' callee' =>
      have equal := Option.some.inj (lookup.symm.trans lookup')
      subst equal
      exact (ihCallee (closed lookup) (same.of_popBurn pop pop').2 callee').elim
    | callRet d' lookup' pop' callee' tail' =>
      have equal := Option.some.inj (lookup.symm.trans lookup')
      subst equal
      exact ihTail supported (ihCallee (closed lookup) (same.of_popBurn pop pop').2 callee') tail'
  | pcAt step pc tail ih => cases supported

end DovetailEthereum.GasIndependent
