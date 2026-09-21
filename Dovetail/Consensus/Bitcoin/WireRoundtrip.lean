import Dovetail.Consensus.Bitcoin.Wire

/-! Completeness of Bitcoin wire parsing on representable consensus candidates.
These results complement the checked re-encoding soundness guard; none uses the
conclusion that parsing succeeds as a well-formedness premise. -/
namespace Dovetail.Consensus.Bitcoin.Wire

variable {α β : Type}

theorem byte_append (b : UInt8) (rest : Bytes) : byte (b :: rest) = some (b, rest) := by
  have h : number 1 (b :: rest) = some (b.toNat, rest) := by
    simpa [littleEndian, Nat.mod_eq_of_lt b.toNat_lt] using number_append 1 b.toNat rest b.toNat_lt
  simp [byte, bind, pure, StateT.bind, StateT.pure, h]

theorem size_append (n : ℕ) (rest : Bytes) (h : n ≤ 0x02000000) :
    size (Encoding.compactSize n ++ rest) = some (n, rest) := by
  by_cases small : n < 253
  · have byteval : (UInt8.ofNat n).toNat = n := UInt8.toNat_ofNat_of_lt' (by change n < 256; omega)
    simp [size, Encoding.compactSize, small, byte_append, bind, pure, StateT.bind,
      StateT.pure, byteval, h]
  · by_cases medium : n ≤ 65535
    · have minimum : 253 ≤ n := by omega
      simp [minimum, size, Encoding.compactSize, small, medium, byte_append, bind, pure, StateT.bind,
        StateT.pure, number_append 2 n rest (by omega), h]
    · have wide : n ≤ 4294967295 := by omega
      have minimum : 65536 ≤ n := by omega
      simp [minimum, size, Encoding.compactSize, small, medium, wide, byte_append, bind, pure,
        StateT.bind, StateT.pure, number_append 4 n rest (by omega), h]

theorem bytes_append (value rest : Bytes) (h : value.length ≤ 0x02000000) :
    bytes (Encoding.serializeBytes value ++ rest) = some (value, rest) := by
  simp [bytes, Encoding.serializeBytes, List.append_assoc, bind, StateT.bind,
    size_append value.length (value ++ rest) h, takeBytes_append]

theorem readMany_append (p : Parser β) (encode : α → Bytes) (decode : α → β)
    (xs : List α) (rest : Bytes)
    (h : ∀ x ∈ xs, ∀ suffix, p (encode x ++ suffix) = some (decode x, suffix)) :
    readMany p xs.length (xs.flatMap encode ++ rest) = some (xs.map decode, rest) := by
  induction xs generalizing rest with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : ∀ x ∈ xs, ∀ suffix, p (encode x ++ suffix) = some (decode x, suffix) := by
        intro x hm; exact h x (by simp [hm])
      simp [readMany, List.append_assoc, bind, pure, StateT.bind, StateT.pure, hx, ih _ ht]

theorem length_le_flatMap (encode : α → Bytes) (xs : List α)
    (positive : ∀ x ∈ xs, 0 < (encode x).length) : xs.length ≤ (xs.flatMap encode).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := positive x (by simp)
      have ht := ih (by intro y hy; exact positive y (by simp [hy]))
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega

theorem vector_append (p : Parser β) (encode : α → Bytes) (decode : α → β)
    (xs : List α) (rest : Bytes) (bound : xs.length ≤ 0x02000000)
    (positive : ∀ x ∈ xs, 0 < (encode x).length)
    (h : ∀ x ∈ xs, ∀ suffix, p (encode x ++ suffix) = some (decode x, suffix)) :
    vector p (Encoding.compactSize xs.length ++ xs.flatMap encode ++ rest) =
      some (xs.map decode, rest) := by
  have remaining : xs.length ≤ (xs.flatMap encode ++ rest).length := by
    have := length_le_flatMap encode xs positive
    simp only [List.length_append]; omega
  have remaining' : xs.length ≤ (xs.map fun x => (encode x).length).sum + rest.length := by
    simpa using remaining
  simp [remaining', vector, List.append_assoc, bind, pure, get, getThe, MonadStateOf.get, StateT.bind, StateT.pure, StateT.get,
    size_append xs.length (xs.flatMap encode ++ rest) bound, remaining,
    readMany_append p encode decode xs rest h]

def stripWitness (i : Input) : Input := {i with witness := []}

theorem input_append (i : Input) (rest : Bytes) (bound : i.scriptSig.length ≤ 0x02000000) :
    input (Encoding.serializeInput i ++ rest) = some (stripWitness i, rest) := by
  simp [input, Encoding.serializeInput, List.append_assoc, bind, pure, StateT.bind, StateT.pure,
    digest_append, word_append, bytes_append i.scriptSig _ bound, stripWitness]

theorem output_append (o : Output) (rest : Bytes)
    (amount : o.value ≤ maxMoney) (bound : o.script.length ≤ 0x02000000) :
    output (Encoding.serializeOutput o ++ rest) = some (o, rest) := by
  have value : o.value < 256 ^ 8 := by unfold maxMoney at amount; omega
  simp [output, Encoding.serializeOutput, List.append_assoc, bind, pure, StateT.bind, StateT.pure,
    number_append 8 o.value _ value, amount, bytes_append o.script _ bound]

theorem serializeInput_positive (i : Input) : 0 < (Encoding.serializeInput i).length := by
  simp [Encoding.serializeInput, Encoding.digestBytes, littleEndian_length]

theorem serializeOutput_positive (o : Output) : 0 < (Encoding.serializeOutput o).length := by
  simp [Encoding.serializeOutput, littleEndian_length]

theorem serializeBytes_positive (bs : Bytes) : 0 < (Encoding.serializeBytes bs).length := by
  unfold Encoding.serializeBytes Encoding.compactSize
  split_ifs <;> simp [littleEndian_length]

/-- Bounds on encoded lengths, without any assumption that the decoder accepts. -/
def InputRepresentable (i : Input) : Prop :=
  i.scriptSig.length ≤ 0x02000000 ∧ i.witness.length ≤ 0x02000000 ∧
    ∀ data ∈ i.witness, data.length ≤ 0x02000000

def OutputRepresentable (o : Output) : Prop :=
  o.value ≤ maxMoney ∧ o.script.length ≤ 0x02000000

structure TransactionRepresentable (tx : Transaction) : Prop where
  nonempty : tx.inputs ≠ []
  inputCount : tx.inputs.length ≤ 0x02000000
  outputCount : tx.outputs.length ≤ 0x02000000
  inputs : ∀ i ∈ tx.inputs, InputRepresentable i
  outputs : ∀ o ∈ tx.outputs, OutputRepresentable o

theorem inputs_append (inputs : List Input) (rest : Bytes)
    (count : inputs.length ≤ 0x02000000) (bound : ∀ i ∈ inputs, InputRepresentable i) :
    vector input (Encoding.compactSize inputs.length ++ inputs.flatMap Encoding.serializeInput ++ rest) =
      some (inputs.map stripWitness, rest) :=
  vector_append input Encoding.serializeInput stripWitness inputs rest count
    (fun i _ => serializeInput_positive i) (fun i hi suffix => input_append i suffix (bound i hi).1)

theorem outputs_append (outputs : List Output) (rest : Bytes)
    (count : outputs.length ≤ 0x02000000) (bound : ∀ o ∈ outputs, OutputRepresentable o) :
    vector output (Encoding.compactSize outputs.length ++ outputs.flatMap Encoding.serializeOutput ++ rest) =
      some (outputs, rest) := by
  simpa using vector_append output Encoding.serializeOutput id outputs rest count
    (fun o _ => serializeOutput_positive o)
    (fun o ho suffix => output_append o suffix (bound o ho).1 (bound o ho).2)

theorem witness_append (i : Input) (rest : Bytes) (bound : InputRepresentable i) :
    vector bytes (Encoding.serializeWitness i ++ rest) = some (i.witness, rest) := by
  simpa [Encoding.serializeWitness] using vector_append bytes Encoding.serializeBytes id i.witness rest
    bound.2.1 (fun bs _ => serializeBytes_positive bs)
    (fun bs hb suffix => bytes_append bs suffix (bound.2.2 bs hb))

theorem witnesses_append (inputs : List Input) (rest : Bytes)
    (bound : ∀ i ∈ inputs, InputRepresentable i) :
    witnesses (inputs.map stripWitness) (inputs.flatMap Encoding.serializeWitness ++ rest) =
      some (inputs, rest) := by
  induction inputs generalizing rest with
  | nil => rfl
  | cons i inputs ih =>
      have hi := bound i (by simp)
      have ht : ∀ j ∈ inputs, InputRepresentable j := by
        intro j hj; exact bound j (by simp [hj])
      simp [witnesses, List.append_assoc, bind, pure, StateT.bind, StateT.pure,
        witness_append i _ hi, ih _ ht, stripWitness]

theorem stripWitness_eq_of_no_witness (inputs : List Input)
    (h : inputs.any (fun i => !i.witness.isEmpty) = false) : inputs.map stripWitness = inputs := by
  conv_rhs => rw [← List.map_id inputs]
  apply List.map_congr_left
  intro i hi
  have empty : i.witness = [] := by
    have := List.any_eq_false.mp h i hi
    simpa using this
  cases i
  simp_all [stripWitness]

theorem empty_inputs_prefix (rest : Bytes) : vector input (0 :: rest) = some ([], rest) := by
  simpa [Encoding.compactSize] using inputs_append [] rest (by simp) (by simp)

theorem transaction_append (tx : Transaction) (rest : Bytes) (valid : TransactionRepresentable tx) :
    transaction (Encoding.serializeTransaction true tx ++ rest) = some (tx, rest) := by
  have readInputs (suffix : Bytes) :
      vector input (Encoding.compactSize tx.inputs.length ++ (tx.inputs.flatMap Encoding.serializeInput ++ suffix)) =
        some (tx.inputs.map stripWitness, suffix) := by
    simpa only [List.append_assoc] using inputs_append tx.inputs suffix valid.inputCount valid.inputs
  have readOutputs (suffix : Bytes) :
      vector output (Encoding.compactSize tx.outputs.length ++ (tx.outputs.flatMap Encoding.serializeOutput ++ suffix)) =
        some (tx.outputs, suffix) := by
    simpa only [List.append_assoc] using outputs_append tx.outputs suffix valid.outputCount valid.outputs
  have nonempty : tx.inputs.isEmpty = false := List.isEmpty_eq_false_iff.mpr valid.nonempty
  cases hw : tx.inputs.any (fun i => !i.witness.isEmpty) with
  | false =>
      have strip := stripWitness_eq_of_no_witness tx.inputs hw
      simp [Encoding.serializeTransaction, hw, transaction, List.append_assoc, bind, pure,
        StateT.bind, StateT.pure, word_append, readInputs, readOutputs, strip, nonempty, valid.nonempty]
  | true =>
      have someWitness : ¬∀ i ∈ tx.inputs, i.witness = [] := by
        intro hempty
        have noneWitness : tx.inputs.any (fun i => !i.witness.isEmpty) = false :=
          List.any_eq_false.mpr (fun i hi => by simp [hempty i hi])
        rw [noneWitness] at hw
        contradiction
      simp [Encoding.serializeTransaction, hw, transaction, List.append_assoc, bind, pure,
        StateT.bind, StateT.pure, word_append, readInputs, readOutputs, empty_inputs_prefix,
        byte_append, nonempty, valid.nonempty, someWitness, witnesses_append tx.inputs _ valid.inputs]

theorem serializeTransaction_positive (tx : Transaction) :
    0 < (Encoding.serializeTransaction true tx).length := by
  simp [Encoding.serializeTransaction, littleEndian_length]

structure BlockRepresentable (b : Block) : Prop where
  count : b.transactions.length + 1 ≤ 0x02000000
  transactions : ∀ tx ∈ b.coinbase :: b.transactions, TransactionRepresentable tx

theorem block_append (b : Block) (rest : Bytes) (valid : BlockRepresentable b) :
    block (Encoding.blockBytes true b ++ rest) = some (b, rest) := by
  have readTransactions (suffix : Bytes) :
      vector transaction (Encoding.compactSize (b.transactions.length + 1) ++
        ((b.coinbase :: b.transactions).flatMap (Encoding.serializeTransaction true) ++ suffix)) =
        some (b.coinbase :: b.transactions, suffix) := by
    simpa only [List.length_cons, List.map_id, List.append_assoc] using
      vector_append transaction (Encoding.serializeTransaction true) id (b.coinbase :: b.transactions) suffix
        (by simpa using valid.count) (fun tx _ => serializeTransaction_positive tx)
        (fun tx ht suffix => transaction_append tx suffix (valid.transactions tx ht))
  simp only [Encoding.blockBytes, List.append_assoc, block, bind, pure, StateT.bind, StateT.pure]
  rw [header_append]
  simp only [bind, Option.bind]
  rw [readTransactions]
  rfl

theorem exact_roundtrip (p : Parser α) (encode : α → Bytes) (value : α)
    (bound : (encode value).length ≤ 4000000) (parsed : p (encode value) = some (value, [])) :
    exact p encode (encode value) = some value := by
  simp [exact, Nat.not_lt.mpr bound, parsed]

theorem decodeTransaction_roundtrip (tx : Transaction) (valid : TransactionRepresentable tx)
    (bound : (Encoding.serializeTransaction true tx).length ≤ 4000000) :
    decodeTransaction (Encoding.serializeTransaction true tx) = some tx :=
  exact_roundtrip transaction (Encoding.serializeTransaction true) tx bound
    (by simpa using transaction_append tx [] valid)

theorem decodeBlock_roundtrip (b : Block) (valid : BlockRepresentable b)
    (bound : (Encoding.blockBytes true b).length ≤ 4000000) :
    decodeBlock (Encoding.blockBytes true b) = some b :=
  exact_roundtrip block (Encoding.blockBytes true) b bound
    (by simpa using block_append b [] valid)

theorem transaction_encoding_injective (a b : Transaction)
    (ha : TransactionRepresentable a) (hb : TransactionRepresentable b)
    (encoded : Encoding.serializeTransaction true a = Encoding.serializeTransaction true b) : a = b := by
  have first := transaction_append a [] ha
  rw [encoded, transaction_append b [] hb] at first
  exact (Prod.mk.inj (Option.some.inj first)).1.symm

theorem block_encoding_injective (a b : Block) (ha : BlockRepresentable a) (hb : BlockRepresentable b)
    (encoded : Encoding.blockBytes true a = Encoding.blockBytes true b) : a = b := by
  have first := block_append a [] ha
  rw [encoded, block_append b [] hb] at first
  exact (Prod.mk.inj (Option.some.inj first)).1.symm

theorem decodeBranch_roundtrip (blocks : List Block)
    (valid : ∀ b ∈ blocks, BlockRepresentable b)
    (bound : ∀ b ∈ blocks, (Encoding.blockBytes true b).length ≤ 4000000) :
    decodeBranch (blocks.map (Encoding.blockBytes true)) = some blocks := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
      have hb := decodeBlock_roundtrip b (valid b (by simp)) (bound b (by simp))
      have ht := ih (by intro b hb; exact valid b (by simp [hb]))
        (by intro b hb; exact bound b (by simp [hb]))
      simp only [decodeBranch] at ht
      simp [decodeBranch, List.mapM_cons, hb, ht]

/-- Submitting serialized representable candidates has exactly the same state
and admission result as submitting the structured branch to the reference node. -/
theorem submit_encoded (p : Primitives) (now : ℕ) (blocks : List Block) (n : Node)
    (valid : ∀ b ∈ blocks, BlockRepresentable b)
    (bound : ∀ b ∈ blocks, (Encoding.blockBytes true b).length ≤ 4000000) :
    submit p now (blocks.map (Encoding.blockBytes true)) n = Bitcoin.submit p now blocks n := by
  simp [submit, decodeBranch_roundtrip blocks valid bound]

end Dovetail.Consensus.Bitcoin.Wire
