import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Executable integer rules, referenced to Bitcoin Core v30.0. Natural amounts
represent already-decoded nonnegative satoshis; this is not a wire parser. -/
namespace Dovetail.Consensus.Bitcoin

def hashSpace : ℕ := 2 ^ 256
def powLimit : ℕ := 2 ^ 224 - 1
def maxMoney : ℕ := 21000000 * 100000000
def halvingInterval : ℕ := 210000
def initialSubsidy : ℕ := 5000000000
def subsidy (height : ℕ) : ℕ :=
  if height / halvingInterval ≥ 64 then 0 else initialSubsidy / 2 ^ (height / halvingInterval)

theorem subsidy_le_initial (h : ℕ) : subsidy h ≤ initialSubsidy := by
  unfold subsidy; split <;> simp [Nat.div_le_self]

theorem subsidy_eventually_zero (h : ℕ) (hh : 33 * halvingInterval ≤ h) : subsidy h = 0 := by
  unfold subsidy
  split
  · rfl
  · apply Nat.div_eq_of_lt
    have he : 33 ≤ h / halvingInterval := (Nat.le_div_iff_mul_le (by decide)).mpr hh
    have hp : 2 ^ 33 ≤ 2 ^ (h / halvingInterval) := Nat.pow_le_pow_right (by decide) he
    norm_num [initialSubsidy] at *
    omega

/-- Includes the unspendable genesis subsidy: an upper bound on issuance, not
the actual spendable supply. Integer rounding loses 2,310,000 satoshis. -/
def scheduledSupply : ℕ := halvingInterval * ((List.range 33).map (fun e => initialSubsidy / 2 ^ e)).sum

theorem scheduledSupply_exact : scheduledSupply = 2099999997690000 := by decide
theorem scheduledSupply_below_cap : scheduledSupply < maxMoney := by decide

structure CompactTarget where
  value : ℕ
  negative : Bool
  overflow : Bool
  deriving Repr, DecidableEq

/-- `SetCompact`: retain the post-shift mantissa for the sign/overflow tests,
including the small-exponent negative-zero edge case. Invalid overflows are
retained at arbitrary precision and rejected before use. -/
def decodeCompact (bits : UInt32) : CompactTarget :=
  let b := bits.toNat
  let size := b / 2 ^ 24
  let word := b % 2 ^ 23
  let w := if size ≤ 3 then word / 2 ^ (8 * (3 - size)) else word
  ⟨if size ≤ 3 then w else w * 2 ^ (8 * (size - 3)),
   decide (w ≠ 0 ∧ b / 2 ^ 23 % 2 = 1),
   decide (w ≠ 0 ∧ (size > 34 ∨ (w > 255 ∧ size > 33) ∨ (w > 65535 ∧ size > 32)))⟩

/-- Positive `GetCompact`, applied to a bounded target. -/
def encodeCompact (target : ℕ) : UInt32 :=
  let size := ((List.range 33).find? (fun k => decide (target < 256 ^ k))).getD 33
  let word := if size ≤ 3 then target * 2 ^ (8 * (3 - size)) else target / 2 ^ (8 * (size - 3))
  let (size, word) := if word ≥ 2 ^ 23 then (size + 1, word / 256) else (size, word)
  UInt32.ofNat (size * 2 ^ 24 + word)

def validTarget (limit : ℕ) (bits : UInt32) : Bool :=
  let t := decodeCompact bits
  !t.negative && !t.overflow && decide (0 < t.value ∧ t.value ≤ limit)

def checkPoW (limit : ℕ) (bits : UInt32) (hash : Fin hashSpace) : Bool :=
  validTarget limit bits && decide (hash.val ≤ (decodeCompact bits).value)

theorem checked_pow (limit : ℕ) (bits : UInt32) (hash : Fin hashSpace)
    (h : checkPoW limit bits hash = true) :
    0 < (decodeCompact bits).value ∧ (decodeCompact bits).value ≤ limit ∧
      hash.val ≤ (decodeCompact bits).value := by
  simp only [checkPoW, validTarget, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.2.1, h.1.2.2, h.2⟩

/-- Exact mathematical form of Core's `GetBlockProof` for valid targets. -/
def blockWork (target : ℕ) : ℕ := hashSpace / (target + 1)

theorem blockWork_positive (target : ℕ) (h : target < hashSpace) : 0 < blockWork target := by
  exact Nat.div_pos (by omega) (by omega)

theorem blockWork_antitone {a b : ℕ} (h : a ≤ b) : blockWork b ≤ blockWork a := by
  exact Nat.div_le_div_left (by omega) (by omega)

def targetTimespan : ℕ := 1209600
def clampTimespan (elapsed : ℤ) : ℕ :=
  (max (targetTimespan / 4 : ℕ) (min (targetTimespan * 4 : ℕ) elapsed.toNat))

theorem clamp_bounds (elapsed : ℤ) :
    targetTimespan / 4 ≤ clampTimespan elapsed ∧ clampTimespan elapsed ≤ targetTimespan * 4 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by decide) (min_le_left _ _)

def retarget (previous : UInt32) (elapsed : ℤ) : UInt32 :=
  encodeCompact (min powLimit ((decodeCompact previous).value * clampTimespan elapsed / targetTimespan))

theorem retarget_input_bounded (previous : UInt32) (elapsed : ℤ) :
    min powLimit ((decodeCompact previous).value * clampTimespan elapsed / targetTimespan) ≤ powLimit :=
  min_le_left _ _

/-- Mainnet has neither testnet minimum-difficulty exceptions nor no-retarget mode.
`firstTime` is the first block of the old 2016-block interval (2015 gaps). -/
def nextBits (nextHeight : ℕ) (previous : UInt32) (lastTime firstTime : ℕ) : UInt32 :=
  if nextHeight % 2016 = 0 then retarget previous ((lastTime : ℤ) - firstTime) else previous

theorem unchanged_between_retargets (h : ℕ) (bits : UInt32) (last first : ℕ)
    (hh : h % 2016 ≠ 0) : nextBits h bits last first = bits := by simp [nextBits, hh]

end Dovetail.Consensus.Bitcoin
