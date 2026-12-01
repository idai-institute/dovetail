import DovetailEthereum.StorageSteps
import Blanc.Lift.GasErasureRun

/-! Gas congruence includes Amsterdam's state-gas meter and block access observations. -/

namespace DovetailEthereum

open Jaune Blanc Blanc.Lift

/-- Agreement outside gas makes the complete states equal after replacing gas by the same value. -/
theorem gas_agreement_eq {left right : Devm} (same : Devm.EqModGas left right) (gas : Nat) :
    left.withGasLeft gas = right.withGasLeft gas := by
  obtain ⟨hs, hm, _, hl, hr, ho, hd, hrd, he, ha, hk, hst, hc, ht, hg, har, hsr, hsw, htouch⟩ := same
  rcases left with ⟨⟨s, m, g, sg⟩, ⟨l, rc, o, del, rd, e, ad, ks, cr, ar, sr, touch⟩, ⟨st, tr, sw⟩⟩
  rcases right with ⟨⟨s0, m0, g0, sg0⟩, ⟨l0, rc0, o0, del0, rd0, e0, ad0, ks0, cr0, ar0, sr0, touch0⟩,
    ⟨st0, tr0, sw0⟩⟩
  simp only [Devm.stack, Devm.memory, Devm.logs, Devm.refundCounter, Devm.output,
    Devm.accountsToDelete, Devm.returnData, Devm.error, Devm.accessedAddresses,
    Devm.accessedStorageKeys, Devm.state, Devm.createdAccounts, Devm.transientStorage,
    Devm.stateGas, Devm.Rels.eq] at *
  subst hs hm hl hr ho hd hrd he ha hk hst hc ht hg har hsr hsw htouch
  rfl

/-- The non-gas successor of an Amsterdam write is independent of the initial gas value. -/
theorem write_base_gas (state : StateGasRules) (environment : Sevm) (before : Devm)
    (key value : B256) (stack : List B256) (memory : Mem) (gas inputGas : Nat) :
    St (afterSstoreA state environment (before.withGasLeft inputGas) key value) stack memory gas =
      St (afterSstoreA state environment before key value) stack memory gas := by
  unfold afterSstoreA Devm.balReadAccount Devm.balReadStorage
  simp only [show isColdA environment (before.withGasLeft inputGas) key =
    isColdA environment before key from rfl]
  split <;> split <;> rfl

/-- Two successful state-gas storage writes from gas-equivalent states retain identical meters and effects. -/
theorem state_gas_store_congr {state : StateGasRules} {environment : Sevm} {before after other result : Devm}
    (rules : environment.benvStat.rules.stateGas = some state)
    (left : Ninst.Run environment before (.reg .sstore) after)
    (right : Ninst.Run environment other (.reg .sstore) result)
    (same : Devm.EqModGas before other) : Devm.EqModGas after result := by
  obtain ⟨pc, raw⟩ := of_run_reg left
  simp only [Rinst.run, Rinst.runCore, rules] at raw
  obtain ⟨_, _, raw⟩ := Except.bind_eq_ok raw
  obtain ⟨⟨key, first⟩, popKey, raw⟩ := Except.bind_eq_ok raw
  obtain ⟨⟨value, second⟩, popValue, _⟩ := Except.bind_eq_ok raw
  have p := Devm.pop_of_pop popKey
  have q := Devm.pop_of_pop popValue
  have stack : before.stack = key :: value :: second.stack := by
    have firstStack := p.stack
    have secondStack := q.stack
    simp only [Stack.Pop, Split, List.cons_append, List.nil_append] at firstStack secondStack
    rw [secondStack] at firstStack
    exact firstStack
  have otherStack : other.stack = key :: value :: second.stack := same.stack.symm.trans stack
  rw [St.self stack rfl] at left
  rw [St.self otherStack rfl] at right
  obtain ⟨leftGas, rfl⟩ := ri_sstoreA rules left
  obtain ⟨rightGas, rfl⟩ := ri_sstoreA rules right
  have equal := gas_agreement_eq same 0
  have bases : St (afterSstoreA state environment before key value) second.stack before.memory rightGas =
      St (afterSstoreA state environment other key value) second.stack other.memory rightGas := by
    rw [← write_base_gas state environment before key value second.stack before.memory rightGas 0,
      ← write_base_gas state environment other key value second.stack other.memory rightGas 0, equal, same.memory]
  rw [← bases]
  exact ⟨rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DovetailEthereum
