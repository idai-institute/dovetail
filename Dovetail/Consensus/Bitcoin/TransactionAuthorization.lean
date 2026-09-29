import Dovetail.Consensus.Bitcoin.ScriptVerify

/-! Successful transaction execution checks every consumed coin. For native
Taproot key-path witnesses under active witness/Taproot flags, this entails the
concrete Schnorr predicate on the signature hash of the spending transaction
and its ordered pre-spend outputs. This is an authorization extraction theorem,
not a cryptographic unforgeability assumption or theorem. -/
namespace Dovetail.Consensus.Bitcoin

theorem takeCoin_member (key : OutPoint) (u : UTXO) (c : Coin) (rest : UTXO)
    (h : takeCoin key u = some (c, rest)) : (key, c) ∈ u := by
  induction u generalizing rest with
  | nil => simp [takeCoin] at h
  | cons x xs ih =>
      simp only [takeCoin] at h
      split at h
      · rename_i eq
        cases h
        exact List.mem_cons.mpr (Or.inl (Prod.ext eq.symm rfl))
      · cases e : takeCoin key xs with
        | none => simp [e] at h
        | some out =>
            simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact List.mem_cons_of_mem _ (ih out.2 e)

theorem unique_coin (u : UTXO) (key : OutPoint) (a b : Coin) (hu : unique u)
    (ha : (key, a) ∈ u) (hb : (key, b) ∈ u) : a = b := by
  induction u with
  | nil => simp at ha
  | cons x xs ih =>
      have hn := List.nodup_cons.mp hu
      rcases List.mem_cons.mp ha with ha' | ha'
      · rcases List.mem_cons.mp hb with hb' | hb'
        · exact (Prod.mk.inj (ha'.trans hb'.symm)).2
        · have hk : key = x.1 := congrArg Prod.fst ha'
          exact False.elim (hn.1 (List.mem_map.mpr ⟨_, hb', hk⟩))
      · rcases List.mem_cons.mp hb with hb' | hb'
        · have hk : key = x.1 := congrArg Prod.fst hb'
          exact False.elim (hn.1 (List.mem_map.mpr ⟨_, ha', hk⟩))
        · exact ih hn.2 ha' hb'

/-- Each input of a successful spend was checked at its actual offset, against
a coin in the original UTXO. This also accounts for coins removed earlier. -/
theorem spendInputs_checked (verify : ScriptChecker) (tx : Transaction) (height : ℕ)
    (inputs : List Input) (start : ℕ) (u rest : UTXO) (amount : ℕ)
    (h : spendInputs verify tx height inputs start u = some (rest, amount))
    (index : ℕ) (input : Input) (hi : inputs[index]? = some input) :
    ∃ coin, (input.previous, coin) ∈ u ∧
      mature height coin = true ∧ verify tx (start + index) coin = true := by
  induction inputs generalizing start u rest amount index with
  | nil => simp at hi
  | cons i inputs ih =>
      simp only [spendInputs] at h
      cases e : takeCoin i.previous u with
      | none => simp [e] at h
      | some out =>
          simp only [e, bind, Option.bind] at h
          split at h
          · rename_i checked
            have hc : mature height out.1 = true ∧ verify tx start out.1 = true := by
              simpa only [Bool.and_eq_true] using checked
            cases f : spendInputs verify tx height inputs (start + 1) out.2 with
            | none => simp [f] at h
            | some tail =>
                cases index with
                | zero =>
                    have he : i = input := by simpa using hi
                    subst input
                    exact ⟨out.1, takeCoin_member _ _ _ _ e, hc.1, by simpa using hc.2⟩
                | succ index =>
                    have hi' : inputs[index]? = some input := by simpa using hi
                    obtain ⟨coin, hm, hmat, hv⟩ :=
                      ih (start + 1) out.2 tail.1 tail.2 f index hi'
                    exact ⟨coin, (takeCoin_subset _ _ _ _ e).subset hm, hmat,
                      by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv⟩
          · contradiction

theorem transaction_checked_input (identify : Transaction → Digest) (verify : ScriptChecker)
    (height time : ℕ) (tx : Transaction) (u final : UTXO) (fee : ℕ)
    (h : applyTransaction identify verify height time tx u = some (final, fee))
    (index : ℕ) (input : Input) (hi : tx.inputs[index]? = some input) :
    ∃ coin, (input.previous, coin) ∈ u ∧
      mature height coin = true ∧ verify tx index coin = true := by
  unfold applyTransaction at h
  split at h
  · contradiction
  · cases e : spendInputs verify tx height tx.inputs 0 u with
    | none => simp [e] at h
    | some out =>
        simpa using spendInputs_checked verify tx height tx.inputs 0 u out.1 out.2 e index input hi

namespace Script

/-- BIP341's key-path witness shapes, including an optional marked annex. -/
inductive KeyPathWitness : List Bytes → Bytes → Option Bytes → Prop
  | plain (signature : Bytes) : KeyPathWitness [signature] signature none
  | withAnnex (signature annex : Bytes) (marked : annex.head? = some 0x50) :
      KeyPathWitness [signature, annex] signature (some annex)

def KeyPathAuthorized (tx : Transaction) (index : ℕ) (u : UTXO)
    (key signature : Bytes) (annex : Option Bytes) : Prop :=
  (signature.length = 64 ∨ signature.length = 65 ∧ signature.getLastD 0 ≠ 0) ∧
  ∃ spent digest, spentOutputs tx u = some spent ∧
    SigHash.taproot tx index spent
      (if signature.length = 64 then 0 else signature.getLastD 0) {annex} = some digest ∧
    Secp256k1.verifySchnorr key digest (signature.take 64) = true

theorem native_witness_checked (c : Context) (scriptSig scriptPubKey : Bytes)
    (witness : List Bytes) (version : ℕ) (program : Bytes)
    (hw : c.flags.witness = true)
    (hp : witnessProgram scriptPubKey = some (version, program))
    (h : verify c scriptSig scriptPubKey witness = true) :
    scriptSig = [] ∧ verifyWitness c version program false witness = true := by
  unfold verify at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases he : evaluate {c with version := .base} scriptSig [] with
      | none => simp [he] at h
      | some initial =>
          simp only [he, bind, Option.bind] at h
          cases hl : evaluate {c with version := .base} scriptPubKey initial.stack with
          | none => simp [hl] at h
          | some locking =>
              simp only [hl, bind, Option.bind] at h
              split at h
              · contradiction
              · simp only [hw, Bool.true_eq, ↓reduceIte, hp] at h
                split at h
                · rename_i hs
                  exact ⟨List.isEmpty_iff.mp hs, h⟩
                · contradiction

theorem keyPath_checked (c : Context) (key signature : Bytes) (witness : List Bytes)
    (annex : Option Bytes) (ht : c.flags.taproot = true) (hk : key.length = 32)
    (shape : KeyPathWitness witness signature annex)
    (h : verifyWitness c 1 key false witness = true) :
    schnorrCheck {c with tap := {annex}} {} signature key = true := by
  cases shape with
  | plain => simpa [verifyWitness, hk, ht] using h
  | withAnnex signature extra marked => simpa [verifyWitness, hk, ht, marked] using h

theorem schnorrCheck_evidence (c : Context) (s : Machine) (signature key : Bytes)
    (h : schnorrCheck c s signature key = true) :
    (signature.length = 64 ∨ signature.length = 65 ∧ signature.getLastD 0 ≠ 0) ∧
    ∃ digest, SigHash.taproot c.transaction c.inputIndex c.spent
      (if signature.length = 64 then 0 else signature.getLastD 0)
      {c.tap with codeSeparator := s.codeSeparator} = some digest ∧
      Secp256k1.verifySchnorr key digest (signature.take 64) = true := by
  unfold schnorrCheck at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    cases hd : SigHash.taproot c.transaction c.inputIndex c.spent
        (if signature.length = 64 then 0 else signature.getLastD 0)
        {c.tap with codeSeparator := s.codeSeparator} with
    | none => simp only [hd, Bool.false_eq_true] at h
    | some digest => exact ⟨digest, rfl, by simpa only [hd] using h⟩
  · contradiction

theorem checker_keyPath_authorized (flags : VerifyFlags) (u : UTXO)
    (tx : Transaction) (index : ℕ) (input : Input) (coin : Coin)
    (key signature : Bytes) (annex : Option Bytes)
    (hw : flags.witness = true) (ht : flags.taproot = true)
    (hi : tx.inputs[index]? = some input) (hk : key.length = 32)
    (hp : coin.output.script = [0x51, 0x20] ++ key)
    (shape : KeyPathWitness input.witness signature annex)
    (h : checker flags u tx index coin = true) :
    input.scriptSig = [] ∧ KeyPathAuthorized tx index u key signature annex := by
  unfold checker at h
  rw [hi] at h
  cases hs : spentOutputs tx u with
  | none => simp [hs] at h
  | some spent =>
      simp only [hs] at h
      have hprogram : witnessProgram coin.output.script = some (1, key) := by
        simp [hp, witnessProgram, hk]
      obtain ⟨hempty, hcheck⟩ := native_witness_checked _ _ _ _ _ _ hw hprogram h
      have hsig := keyPath_checked _ _ _ _ _ ht hk shape hcheck
      obtain ⟨hlen, digest, hd, hv⟩ := schnorrCheck_evidence _ _ _ _ hsig
      exact ⟨hempty, hlen, spent, digest, hs, hd, hv⟩

/-- Any selected key-path input of an accepted transaction has passed the
concrete signature predicate for that same transaction and pre-spend UTXO.
Uniqueness identifies the checked coin with the specified output policy. -/
theorem transaction_keyPath_authorized (identify : Transaction → Digest)
    (flags : VerifyFlags) (height time : ℕ) (tx : Transaction) (u final : UTXO) (fee : ℕ)
    (index : ℕ) (input : Input) (coin : Coin) (key signature : Bytes) (annex : Option Bytes)
    (hu : unique u) (hw : flags.witness = true) (ht : flags.taproot = true)
    (hi : tx.inputs[index]? = some input) (hc : (input.previous, coin) ∈ u)
    (hk : key.length = 32) (hp : coin.output.script = [0x51, 0x20] ++ key)
    (shape : KeyPathWitness input.witness signature annex)
    (h : applyTransaction identify (checker flags u) height time tx u = some (final, fee)) :
    input.scriptSig = [] ∧ KeyPathAuthorized tx index u key signature annex := by
  obtain ⟨actual, hm, _, checked⟩ :=
    transaction_checked_input identify (checker flags u) height time tx u final fee h index input hi
  have he := unique_coin u input.previous actual coin hu hm hc
  subst actual
  exact checker_keyPath_authorized flags u tx index input coin key signature annex
    hw ht hi hk hp shape checked

end Script
end Dovetail.Consensus.Bitcoin
