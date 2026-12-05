import Dovetail.Examples.DiningCryptographers

/-! A biased coin separates the epistemic properties from anonymity.
Coin 1, which cryptographer 0 does not see, shows `true` on three seeds out of
four; the other two coins are fair. Every combination of coins is still
possible, so the set of possible worlds is unchanged and both properties hold as before
(`formula_one`, `formula_one_hearing`). An observer who hears each announcement
nevertheless sees one transcript three times as often when the second
cryptographer paid as when the third did. With fair coins the two laws are equal
(`transcript_anonymity`). The weaker observer, who sees only the
parity, learns nothing either way: the parity does not depend on the coins
(`odd_iff_paid`). -/
namespace Dovetail.Examples.DiningCryptographers
open scoped ENNReal
set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Coins drawn from sixteen equally likely seeds: coin 1 is `true` on twelve of them. -/
def biasedCoins (seed : Fin 4 × Bool × Bool) : Coins :=
  ![seed.2.1, decide (seed.1 ≠ 0), seed.2.2]

/-- The observation of cryptographer `i`, hearing every announcement, under the biased coins. -/
def biasedTranscript (i : Fin 3) (p : Payer) (seed : Fin 4 × Bool × Bool) :
    Bool × Bool × Bool × (Fin 3 → Bool) :=
  transcriptState i p (biasedCoins seed)

/-- Both visible coins `false`, the observer did not pay, and only the third
cryptographer says "different". -/
def biasWitness : Bool × Bool × Bool × (Fin 3 → Bool) :=
  (false, false, false, ![false, false, true])

/-- The bias removes no world: every combination of coins still occurs. -/
theorem biased_coins_cover : ∀ coins : Coins, ∃ seed, biasedCoins seed = coins := by
  decide +kernel

/-- Under the biased coins, the witness observation of the first cryptographer arises from three
of the sixteen seeds when the second cryptographer paid and from one when the third paid. -/
theorem biased_counts :
    Sampling.count (biasedTranscript 0 Payer.second) biasWitness = 3 ∧
    Sampling.count (biasedTranscript 0 Payer.third) biasWitness = 1 := by
  decide +kernel

/-- Under the biased coins, the witness observation of the first cryptographer has probability
3/16 when the second cryptographer paid. -/
theorem biased_second :
    Sampling.law (biasedTranscript 0 Payer.second) biasWitness = (3 : ℝ≥0∞) / 16 := by
  rw [Sampling.law_apply, biased_counts.1]
  norm_num [Fintype.card_prod]

/-- Under the biased coins, the witness observation of the first cryptographer has probability
1/16 when the third cryptographer paid. -/
theorem biased_third :
    Sampling.law (biasedTranscript 0 Payer.third) biasWitness = (1 : ℝ≥0∞) / 16 := by
  rw [Sampling.law_apply, biased_counts.2]
  norm_num [Fintype.card_prod]

/-- The leak: with the biased coin the observer's law depends on who paid, although
both epistemic properties still hold. -/
theorem biased_laws_differ :
    Sampling.law (biasedTranscript 0 Payer.second) ≠
      Sampling.law (biasedTranscript 0 Payer.third) := by
  intro equal
  have here : Sampling.law (biasedTranscript 0 Payer.second) biasWitness =
      Sampling.law (biasedTranscript 0 Payer.third) biasWitness := by rw [equal]
  rw [biased_second, biased_third] at here
  have cross :=
    (ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)).1 here
  norm_num at cross

end Dovetail.Examples.DiningCryptographers
