import Dovetail.Consensus.Bitcoin.UTXO

namespace Dovetail.Consensus.Bitcoin

/-- BIP68 tests first-valid height/time directly, avoiding the equivalent
signed Core representation as last-invalid value (which can be -1). -/
def relativeLock (height time coinTime : ℕ) (sequence : UInt32) (coin : Coin) : Bool :=
  if sequence.toNat / 2 ^ 31 % 2 = 1 then true
  else if sequence.toNat / 2 ^ 22 % 2 = 1 then
    decide (coinTime + (sequence.toNat % 65536) * 512 ≤ time)
  else decide (coin.height + sequence.toNat % 65536 ≤ height)

theorem relative_height_exact (height time coinTime : ℕ) (sequence : UInt32) (coin : Coin)
    (enabled : sequence.toNat / 2 ^ 31 % 2 ≠ 1) (byHeight : sequence.toNat / 2 ^ 22 % 2 ≠ 1) :
    relativeLock height time coinTime sequence coin = true ↔
      coin.height + sequence.toNat % 65536 ≤ height := by
  simp only [relativeLock, if_neg enabled, if_neg byHeight, decide_eq_true_eq]

theorem relative_time_exact (height time coinTime : ℕ) (sequence : UInt32) (coin : Coin)
    (enabled : sequence.toNat / 2 ^ 31 % 2 ≠ 1) (byTime : sequence.toNat / 2 ^ 22 % 2 = 1) :
    relativeLock height time coinTime sequence coin = true ↔
      coinTime + (sequence.toNat % 65536) * 512 ≤ time := by
  simp only [relativeLock, if_neg enabled, if_pos byTime, decide_eq_true_eq]

def sequenceValid (height time : ℕ) (coinTime : ℕ → ℕ) (tx : Transaction) (u : UTXO) : Bool :=
  if height < 419328 ∨ tx.version.toInt < 2 then true
  else tx.inputs.all fun i =>
    match takeCoin i.previous u with
    | none => false
    | some (coin, _) => relativeLock height time (coinTime coin.height) i.sequence coin

/-- Fixed-width little-endian integers. All callers use field-width bounds;
decoding/truncation checks for wire input remain a separate obligation. -/
def littleEndian : ℕ → ℕ → Bytes
  | 0, _ => []
  | width + 1, value => UInt8.ofNat (value % 256) :: littleEndian width (value / 256)

theorem littleEndian_length (width value : ℕ) : (littleEndian width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ w ih => simp [littleEndian, ih]

/-- Nonnegative CScriptNum encoding, with the sign-extension byte. For height
the consensus header chain is restricted to the signed 32-bit Core range. -/
def heightScript (height : ℕ) : Bytes :=
  if height = 0 then [0]
  else if height ≤ 16 then [UInt8.ofNat (80 + height)]
  else
    let width := ((List.range 5).find? (fun k => decide (height < 256 ^ k))).getD 5
    let bytes := littleEndian width height
    let bytes := if (bytes.getLastD 0).toNat ≥ 128 then bytes ++ [0] else bytes
    UInt8.ofNat bytes.length :: bytes

def checkCoinbaseHeight (height : ℕ) (script : Bytes) : Bool := (heightScript height).isPrefixOf script

end Dovetail.Consensus.Bitcoin
