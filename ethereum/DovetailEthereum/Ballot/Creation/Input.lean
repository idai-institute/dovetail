import DovetailEthereum.Ballot.Creation.Cert
import DovetailEthereum.Ballot.Specification
import Blanc.BytesWrite

/-! Deployment inputs bind the exact creation bytes, constructor ABI and installed runtime. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc

set_option maxRecDepth 4096

/-- The five canonical constructor arguments, in their Solidity ABI order. -/
def arguments (config : Dovetail.Ethereum.Ballot.Config) : Bytes :=
  config.specification.val.toB256.toBytes ++
    (config.participants 0).val.toB256.toBytes ++
    (config.participants 1).val.toB256.toBytes ++
    (config.participants 2).val.toB256.toBytes ++ config.choices.toB256.toBytes

/-- Actual deployment input includes the constructor arguments after the fixed creation code. -/
def inputCode (config : Dovetail.Ethereum.Ballot.Config) : ByteArray :=
  ⟨(code.data.toList ++ arguments config).toArray⟩

/-- The constructor argument encoding occupies exactly five EVM words. -/
theorem arguments_length (config : Dovetail.Ethereum.Ballot.Config) :
    (arguments config).length = 160 := by
  simp only [arguments, List.length_append, B256.length_toBytes]

private theorem creation_length : code.data.toList.length = 2459 := by decide +kernel

/-- The complete initcode has a fixed size, including its arguments. -/
theorem inputCode_size (config : Dovetail.Ethereum.Ballot.Config) :
    (inputCode config).size = 2619 := by
  change (code.data.toList ++ arguments config).toArray.size = 2619
  rw [List.size_toArray, List.length_append, arguments_length, creation_length]

/-- The creation artifact embeds precisely the separately verified runtime. -/
theorem embedded_runtime :
    code.data.toList = code.data.toList.take 825 ++ DovetailEthereum.Ballot.code.data.toList := by
  rfl

/-- The constructor's CODECOPY reads exactly its approved configuration bytes. -/
theorem argument_window (config : Dovetail.Ethereum.Ballot.Config) :
    (inputCode config).sliceD 2459 160 0 = arguments config := by
  simp only [ByteArray.sliceD_eq, ByteArray.toList_eq_toList_data, inputCode]
  change (code.data.toList ++ arguments config).sliceD 2459 160 0 = _
  have exact := Bytes.sliceD_append_middle code.data.toList (arguments config) []
  simpa only [List.append_nil, arguments_length, creation_length] using exact

/-- The constructor's terminal CODECOPY returns exactly the proved runtime bytes. -/
theorem runtime_window (config : Dovetail.Ethereum.Ballot.Config) :
    (inputCode config).sliceD 825 1634 0 = DovetailEthereum.Ballot.code.toList := by
  simp only [ByteArray.sliceD_eq, ByteArray.toList_eq_toList_data, inputCode]
  change (code.data.toList ++ arguments config).sliceD 825 1634 0 = _
  rw [embedded_runtime]
  have exact := Bytes.sliceD_append_middle (code.data.toList.take 825)
    DovetailEthereum.Ballot.code.data.toList (arguments config)
  exact exact

/-- The approved constructor word at each of its five ABI positions. -/
def argumentWord (config : Dovetail.Ethereum.Ballot.Config) (index : Fin 5) : B256 :=
  match index.val with
  | 0 => config.specification.val.toB256
  | 1 => (config.participants 0).val.toB256
  | 2 => (config.participants 1).val.toB256
  | 3 => (config.participants 2).val.toB256
  | _ => config.choices.toB256

private theorem abi_word (pre post : Bytes) (word : B256) :
    Bytes.toB256 ((pre ++ word.toBytes ++ post).sliceD pre.length 32 0) = word := by
  rw [← B256.length_toBytes word, Bytes.sliceD_append_middle, B256.toB256_toBytes]

/-- Every constructor word decodes to the exact approved field. -/
theorem argument_word (config : Dovetail.Ethereum.Ballot.Config) (index : Fin 5) :
    Bytes.toB256 ((arguments config).sliceD (32 * index.val) 32 0) = argumentWord config index := by
  fin_cases index
  · simpa only [arguments, argumentWord, List.length_nil, B256.length_toBytes,
      List.nil_append, List.append_assoc] using
      abi_word [] ((config.participants 0).val.toB256.toBytes ++
        (config.participants 1).val.toB256.toBytes ++ (config.participants 2).val.toB256.toBytes ++
        config.choices.toB256.toBytes) config.specification.val.toB256
  · simpa only [arguments, argumentWord, B256.length_toBytes, List.append_assoc] using
      abi_word config.specification.val.toB256.toBytes
        ((config.participants 1).val.toB256.toBytes ++ (config.participants 2).val.toB256.toBytes ++
          config.choices.toB256.toBytes) (config.participants 0).val.toB256
  · simpa only [arguments, argumentWord, List.length_append, B256.length_toBytes,
      List.append_assoc] using
      abi_word (config.specification.val.toB256.toBytes ++ (config.participants 0).val.toB256.toBytes)
        ((config.participants 2).val.toB256.toBytes ++ config.choices.toB256.toBytes)
        (config.participants 1).val.toB256
  · simpa only [arguments, argumentWord, List.length_append, B256.length_toBytes,
      List.append_assoc] using
      abi_word (config.specification.val.toB256.toBytes ++ (config.participants 0).val.toB256.toBytes ++
        (config.participants 1).val.toB256.toBytes) config.choices.toB256.toBytes
        (config.participants 2).val.toB256
  · simpa only [arguments, argumentWord, List.length_append, B256.length_toBytes,
      List.append_nil, List.append_assoc] using
      abi_word (config.specification.val.toB256.toBytes ++ (config.participants 0).val.toB256.toBytes ++
        (config.participants 1).val.toB256.toBytes ++ (config.participants 2).val.toB256.toBytes) []
        config.choices.toB256

end DovetailEthereum.Ballot.Creation
