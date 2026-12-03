import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardModel
import DovetailEthereum.Ballot.ForwardCompose
import DovetailEthereum.Ballot.ForwardAuthorization
import DovetailEthereum.Ballot.ForwardValidation
import DovetailEthereum.Ballot.ForwardSnapshot
import DovetailEthereum.Ballot.ForwardLock
import DovetailEthereum.Ballot.ForwardAgreement
import DovetailEthereum.Ballot.ForwardMarks
import DovetailEthereum.Ballot.ForwardFinalized
import DovetailEthereum.Ballot.ForwardPreservation
import DovetailEthereum.Ballot.ForwardSignerAssertions
import DovetailEthereum.Ballot.ForwardRootAssertion
import DovetailEthereum.Ballot.ForwardEvents

/-! Complete bounded execution of the internal attestation body. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

/-- Every model-accepted call has a bounded successful internal execution with the exact model storage
and event effects, including the gas sentries of every storage write. -/
theorem body_forward (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (call : Dovetail.Ethereum.Ballot.Attestation)
    (environment : Sevm) (before : Devm) (memory : Mem) (tag : B256) (tail : List B256)
    (room : tail.length ≤ 960) (chain : Nat) (valid : config.Valid chain)
    (fork : SupportedFork environment.benvStat.fork) (dynamic : environment.isStatic = false)
    (represented : Represents config state environment before)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call) (layout : FpM 128 96 memory) :
    let updated := Dovetail.Ethereum.Ballot.record config state call
    let oldDone := (state.signed 0 && state.signed 1) && state.signed 2
    let newDone := (updated.signed 0 && updated.signed 1) && updated.signed 2
    ∃ charge, charge ≤ 660000 ∧ ∃ credit after outputMemory,
      Represents config updated environment after ∧
      after.logs = before.logs ++ [attestedLog environment call.root.val.toB256 call.choice.val.toB256] ++
        (if newDone && !oldDone then [finalizedLog environment call.root.val.toB256 call.choice.val.toB256] else []) ∧
      ∀ gas, 2301 ≤ gas → SFunc.RunExact cert.prog environment
        (St before (call.choice.val.toB256 :: call.root.val.toB256 :: tag :: tail) memory (gas + charge))
        t_0204_c35 (.returned (St after tail outputMemory (gas + credit))) := by
  let updated := Dovetail.Ethereum.Ballot.record config state call
  let oldDone := (state.signed 0 && state.signed 1) && state.signed 2
  let newDone := (updated.signed 0 && updated.signed 1) && updated.signed 2
  let oldC := abiBool (state.signed 2)
  let oldB := abiBool (state.signed 1)
  let oldA := abiBool (state.signed 0)
  let oldChoice := state.choice.val.toB256
  let oldRoot := state.root.val.toB256
  let choice := call.choice.val.toB256
  let root := call.root.val.toB256
  let saved := abiBool oldDone :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: tag :: tail
  have tailRoom : (tag :: tail).length ≤ 980 := by simp only [List.length_cons]; omega
  have savedRoom : saved.length ≤ 980 := by simp only [saved, List.length_cons]; omega
  obtain ⟨ca, ba, a, wa, la, ha⟩ := authorization_forward environment before memory choice root (tag :: tail)
    tailRoom fork (accepted_authorization chain valid represented caller accepted)
  have ra := represents_same_state represented wa
  obtain ⟨rootNonzero, inRange⟩ := accepted_word_guards chain valid ra accepted
  obtain ⟨cv, bv, v, wv, lv, hv⟩ := validation_forward environment a memory choice root (tag :: tail)
    tailRoom fork rootNonzero inRange
  have rv := represents_same_state ra wv
  obtain ⟨cs, bs, s, ws, ls, hs⟩ := snapshot_forward state environment v memory choice root (tag :: tail)
    tailRoom fork (represented_root_word rv) (rv 5)
  have rs := represents_same_state rv ws
  obtain ⟨cl, bl, rl, l, wl, ll, hl⟩ := lock_forward environment s memory (abiBool oldDone) 0
    oldC oldB oldA oldChoice oldRoot choice root (tag :: tail) tailRoom fork dynamic
  have locked : Represents config {state with root := call.root, choice := call.choice} environment l := by
    change RepresentsWorld config {state with root := call.root, choice := call.choice} environment l.state
    rw [wl]
    exact lock_represents rs call.root call.choice (accepted_compatible rs accepted)
  have lockedChoice : l.getStorVal environment.currentTarget 5 &&& 255 = choice &&& 255 := by
    have word := represented_choice_word locked
    exact word.trans (choice_mask_canonical call.choice).symm
  have lockedRoot := represented_root_word locked
  obtain ⟨cg, bg, g, wg, lg, hg⟩ := agreement_forward environment l memory (abiBool oldDone)
    oldC oldB oldA oldChoice oldRoot choice root (tag :: tail) tailRoom fork
    lockedRoot lockedChoice
  obtain ⟨cm0, bm0, r0m, m0, wm0, lm0, hm0⟩ := signer_forward 0 environment g memory saved savedRoom fork dynamic
  obtain ⟨cm1, bm1, r1m, m1, wm1, lm1, hm1⟩ := signer_forward 1 environment m0 memory saved savedRoom fork dynamic
  obtain ⟨cm2, bm2, r2m, m2, wm2, lm2, hm2⟩ := signer_forward 2 environment m1 memory saved savedRoom fork dynamic
  have rm2 : Represents config updated environment m2 := by
    change m0.state = markWorld environment g.state 1 65280 256 at wm0
    change m1.state = markWorld environment m0.state 2 16711680 65536 at wm1
    change m2.state = markWorld environment m1.state 3 4278190080 16777216 at wm2
    change RepresentsWorld config updated environment m2.state
    rw [wm2, wm1, wm0, wg, wl]
    exact record_represents chain valid call caller rs (accepted_compatible rs accepted)
  obtain ⟨cf, bf, f, wf, lf, hf⟩ := finalized_forward updated environment m2 memory saved savedRoom fork (rm2 5)
  have rf := represents_same_state rm2 wf
  have rootPreserved : oldRoot = 0 ∨ oldRoot = root := by
    rcases accepted.2.2.2.2.2 with empty | ⟨same, _⟩
    · exact Or.inl (by simp only [oldRoot, empty]; rfl)
    · exact Or.inr (by simp only [oldRoot, root, same])
  have choicePreserved : oldRoot = 0 ∨ oldChoice &&& 255 = choice &&& 255 := by
    rcases accepted.2.2.2.2.2 with empty | ⟨_, same⟩
    · exact Or.inl (by simp only [oldRoot, empty]; rfl)
    · exact Or.inr (by simp only [oldChoice, choice, same])
  have readChoice : f.getStorVal environment.currentTarget 5 &&& 255 = choice &&& 255 := by
    have word := represented_choice_word rf
    exact word.trans (choice_mask_canonical call.choice).symm
  have finalRoot := represented_root_word rf
  obtain ⟨cp, bp, p, wp, lp, hp⟩ := preservation_forward environment f memory oldDone newDone
    oldC oldB oldA oldChoice oldRoot choice root (tag :: tail) tailRoom fork
    finalRoot readChoice rootPreserved choicePreserved
    (record_conjunction_monotone config state call)
  have rp := represents_same_state rf wp
  have flag0 := represented_flag_word rp 0
  have expect0 := recorded_flag_expected chain valid rp caller 0
  obtain ⟨c0, b0, q0, w0, l0, h0⟩ := signer_assertion_forward 0 environment p memory state.signed (updated.signed 0)
    (abiBool newDone) (abiBool oldDone) oldChoice oldRoot choice root (tag :: tail) tailRoom fork
    flag0 expect0
  have r0 := represents_same_state rp w0
  have flag1 := represented_flag_word r0 1
  have expect1 := recorded_flag_expected chain valid r0 caller 1
  obtain ⟨c1, b1, q1, w1, l1, h1⟩ := signer_assertion_forward 1 environment q0 memory state.signed (updated.signed 1)
    (abiBool newDone) (abiBool oldDone) oldChoice oldRoot choice root (tag :: tail) tailRoom fork
    flag1 expect1
  have r1 := represents_same_state r0 w1
  have flag2 := represented_flag_word r1 2
  have expect2 := recorded_flag_expected chain valid r1 caller 2
  obtain ⟨c2, b2, q2, w2, l2, h2⟩ := signer_assertion_forward 2 environment q1 memory state.signed (updated.signed 2)
    (abiBool newDone) (abiBool oldDone) oldChoice oldRoot choice root (tag :: tail) tailRoom fork
    flag2 expect2
  have r2 := represents_same_state r1 w2
  have storedNonzero : q2.getStorVal environment.currentTarget 4 ≠ 0 := by
    rw [represented_root_word r2]
    exact rootNonzero
  obtain ⟨cr, br, r, wr, lr, hr⟩ := root_assertion_forward environment q2 memory newDone
    (abiBool oldDone) oldC oldB oldA oldChoice oldRoot choice root (tag :: tail) tailRoom fork storedNonzero
  have rr := represents_same_state r2 wr
  have eventRoot := represented_root_word rr
  have eventChoice := represented_choice_word rr
  obtain ⟨ce, be, e, outputMemory, we, le, he⟩ := events_forward environment r memory oldDone newDone
    oldC oldB oldA oldChoice oldRoot choice root tag tail (by omega) fork dynamic layout
    eventRoot eventChoice (choice_mask_canonical call.choice)
  have re := represents_same_state rr we
  have execution := compose_forward (fun gas _ => hr gas) (fun gas (_ : 2301 ≤ gas) => he gas)
  have execution := compose_forward (fun gas _ => h2 gas) execution
  have execution := compose_forward (fun gas _ => h1 gas) execution
  have execution := compose_forward (fun gas _ => h0 gas) execution
  have execution := compose_forward (fun gas _ => hp gas) execution
  have execution := compose_forward (fun gas _ => hf gas) execution
  have execution := compose_credited hm2 execution
  have execution := compose_credited hm1 execution
  have execution := compose_credited hm0 execution
  have execution := compose_forward (fun gas _ => hg gas) execution
  have execution := compose_credited hl execution
  have execution := compose_forward (fun gas _ => hs gas) execution
  have execution := compose_forward (fun gas _ => hv gas) execution
  have execution := compose_forward (fun gas _ => ha gas) execution
  refine ⟨ca + cv + cs + cl + cg + cm0 + cm1 + cm2 + cf + cp + c0 + c1 + c2 + cr + ce,
    ?_, rl + r0m + r1m + r2m, e, outputMemory, re, ?_, ?_⟩
  · omega
  · rw [le, lr, l2, l1, l0, lp, lf, lm2, lm1, lm0, lg, ll, ls, lv, la]
  · simpa only [Nat.add_assoc] using execution

end DovetailEthereum.Ballot
