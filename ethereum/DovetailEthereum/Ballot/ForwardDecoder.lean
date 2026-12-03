import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Inputs
import DovetailEthereum.Ballot.GetterWords
import Blanc.Lift.WalkCost

/-! Gas-exact construction of successful canonical ABI decoding. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

private theorem rx_signed_less {fs : List SFunc} {environment : Sevm} {before : Devm}
    {stack : List B256} {memory : Mem} {gas : Nat} {next : SFunc} {outcome : Outcome}
    {left right value : B256} (equal : B256.sltCheck left right = value)
    (room : stack.length < 1024)
    (continuation : SFunc.RunExact fs environment (St before (value :: stack) memory gas) next outcome) :
    SFunc.RunExact fs environment (St before (left :: right :: stack) memory (gas + 3))
      (.next (.reg .slt) next) outcome :=
  rx_binary (fn := B256.sltCheck) (c := gVerylow) (by rintro ⟨⟩) (fun _ => rfl) equal room continuation

/-- The actual ABI decoder has a successful exact execution under its explicit word guards. -/
theorem decoder_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (size tag root choice : B256) (tail : List B256)
    (room : tail.length ≤ 980)
    (lengthGuard : B256.sltCheck (size - 4) 64 = 0)
    (rootRead : Sevm.dataWord environment 4 = root)
    (choiceRead : Sevm.dataWord environment 36 = choice)
    (canonical : choice &&& 255 = choice) :
    ∃ charge, charge ≤ 200 ∧ ∀ gas,
      SFunc.RunExact cert.prog environment (St before (4 :: size :: tag :: tail) memory (gas + charge))
        t_0616_c34 (.returned (St before (choice :: root :: tail) memory gas)) := by
  refine ⟨_, ?_, by
    intro gas
    bxrun
    apply rk
    refine rx_signed_less (value := 0) lengthGuard (by xroom) ?_
    bxrun
    simp only [show Bytes.toB256 [32] = (32 : B256) from rfl,
      show (4 : B256) + 32 = (36 : B256) from rfl,
      show Bytes.toB256 [255] = (255 : B256) from rfl,
      rootRead, choiceRead, canonical, B256.eqCheck, ite_true]
    bxrun⟩
  xcost []

end DovetailEthereum.Ballot
