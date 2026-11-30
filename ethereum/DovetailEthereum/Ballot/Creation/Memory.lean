import DovetailEthereum.Ballot.Creation.Input
import Blanc.ForwardCall

/-! The Solidity constructor's ABI head remains readable after updating the free pointer. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc

/-- Constructor memory after copying its ABI head and advancing the free pointer. -/
def argumentMemory (config : Dovetail.Ethereum.Ballot.Config) : Mem :=
  ((Mem.empty.write 64 (128 : B256).toBytes).write 128 (arguments config)).write
    64 (288 : B256).toBytes

/-- Byte image for the actual constructor memory writes. -/
def argumentImage (config : Dovetail.Ethereum.Ballot.Config) : Bytes :=
  Bytes.writeAt (Bytes.writeAt (Bytes.writeAt [] 64 (128 : B256).toBytes)
    128 (arguments config)) 64 (288 : B256).toBytes

/-- The concrete memory writes produce the corresponding byte image. -/
theorem argumentMemory_reads (config : Dovetail.Ethereum.Ballot.Config) :
    Mem.Reads (argumentMemory config) (argumentImage config) := by
  exact ((Mem.reads_empty.write Mem.wf_empty 64 _).write
    (Mem.wf_empty.write 64 _) 128 _).write
    ((Mem.wf_empty.write 64 _).write 128 _) 64 _

/-- Copying five words at offset 128 and updating the free pointer uses 288 bytes. -/
theorem argumentMemory_size (config : Dovetail.Ethereum.Ballot.Config) :
    (argumentMemory config).size = 288 := by
  have initial : (Mem.empty.write 64 (128 : B256).toBytes).size = 96 :=
    Mem.size_write_of_size rfl (by decide) (B256.length_toBytes _)
  have copied : ((Mem.empty.write 64 (128 : B256).toBytes).write 128 (arguments config)).size = 288 :=
    Mem.size_write_of_size initial (by decide) (arguments_length config)
  exact Mem.size_write_of_size copied (by decide) (B256.length_toBytes _)

/-- Reading inside the copied ABI head returns precisely the selected argument bytes. -/
theorem argumentMemory_window (config : Dovetail.Ethereum.Ballot.Config)
    (offset length : Nat) (fits : offset + length ≤ 160) :
    ((argumentMemory config).read (128 + offset) length).1 =
      (arguments config).sliceD offset length 0 := by
  rw [(argumentMemory_reads config).read]
  unfold argumentImage
  rw [Bytes.sliceD_writeAt_after _ _ _ _ _ (by rw [B256.length_toBytes]; omega)]
  rw [Bytes.sliceD_writeAt_inside _ _ _ _ _ (by omega)
    (by rw [arguments_length]; omega)]
  simp only [Nat.add_sub_cancel_left]

/-- Reading the ABI head does not grow or otherwise change the staged memory. -/
theorem argumentMemory_read_self (config : Dovetail.Ethereum.Ballot.Config)
    (offset length : Nat) (fits : offset + length ≤ 160) :
    ((argumentMemory config).read (128 + offset) length).2 = argumentMemory config := by
  apply Mem.read_snd_eq_self
  rw [argumentMemory_size]
  exact memExtSize_of_le (by decide) (by omega)

/-- The pointer word reflects the end of the copied constructor arguments. -/
theorem argumentMemory_pointer (config : Dovetail.Ethereum.Ballot.Config) :
    Bytes.toB256 (((argumentMemory config).read 64 32).1) = 288 := by
  rw [(argumentMemory_reads config).read]
  exact Bytes.readWord_writeAt_self _ _ _

/-- Each actual memory load in the decoder recovers the corresponding approved word. -/
theorem argumentMemory_word (config : Dovetail.Ethereum.Ballot.Config) (index : Fin 5) :
    Bytes.toB256 (((argumentMemory config).read (128 + 32 * index.val) 32).1) =
      argumentWord config index := by
  rw [argumentMemory_window config _ _ (by have bound := index.isLt; omega)]
  exact argument_word config index

end DovetailEthereum.Ballot.Creation
