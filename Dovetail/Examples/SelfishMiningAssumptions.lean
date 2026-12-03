import Dovetail.Examples.SelfishMiningCertificate
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of the selfish-mining analysis.

The certificate is about a model: each discovery goes to the pool with
probability equal to its hash share, independently of the others, and an honest
discovery in a tie extends the pool's branch with a fixed probability. Here
those are premises about a deployment, and each deployment-level conclusion
names the premises it uses.

A deployment consists of the probability of each combination of the three
discoveries and the tie-breaking draw, the chance that a discovery goes to the
pool, the chance that an honest discovery in a tie extends the pool's branch,
and the declared setting: the hash share against which the pool's blocks are
measured and the tie-breaking fraction used in the thresholds. The expected
excess of a policy is the sum over the combinations of draws of the excess of
the three-discovery play, which under the three premises on the draws is the
payoff of the certificate's game.

* With independent draws and a chance of discovery equal to the declared share,
  honest mining has expected excess zero. The tie-breaking fraction is not
  needed.
* With those two and the declared tie-breaking fraction, withholding a block
  found in the first round has expected excess equal to the cycle gain, which
  is positive exactly when the share is above `(1 - γ) / (2 - γ)`.
* With a declared share below one half and at or below `(1 - γ) / (3 - 2γ)`,
  no policy of the decision problem has a positive expected excess at any
  horizon and any cap. The decision problem takes independent discoveries at
  the declared share and fraction as part of its definition, so the premises on
  the draws are not used for this conclusion.

Four deployments show that the premises are not redundant: discoveries that all
go the same way leave withholding no gain; a pool whose chance of discovery is
below its declared share falls short under honest mining; a pool that no honest
miner supports in a tie loses by withholding; and at the certified share of two
fifths some policy of the decision problem gains.

The premises are obligations on a deployment. Nothing here shows that a network
meets them, and the tie-breaking fraction is not derived from a network model. -/
noncomputable section
namespace Dovetail.Examples.SelfishMining
open Verification
open Consensus.Bitcoin.SelfishMining
open scoped BigOperators
set_option maxRecDepth 16384

/-- Discoveries that come together: with the pool's chance all three go to the
pool, and otherwise all three go to the honest miners. Each discovery still
goes to the pool with that chance. -/
def burst (α : ℝ) : Draws → ℝ
  | (first, second, third, tie) =>
    bif first then (bif second then (bif third then (bif tie then 0 else α) else 0) else 0)
    else (bif second then 0 else bif third then 0 else bif tie then 0 else 1 - α)

/-- With discoveries that come together, withholding the first block has
expected excess zero. -/
theorem burst_withhold_sum (α : ℝ) :
    ∑ x, burst α x * tally α (withholdPool x) (withholdHonest x) = 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, burst, tally, withholdPool,
    withholdHonest, count, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  push_cast
  ring

/-- Honest mining measured against a share `β` when each discovery goes to the
pool with chance `α`: three discoveries, each off by the difference. -/
theorem publish_tally_power (α β γ : ℝ) :
    ∑ x, weight α γ x * tally β (publishPool x) (publishHonest x) = 3 * (α - β) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, tally, publishPool,
    publishHonest, count, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  push_cast
  ring

/-- The odds of the decision problem for a setting. -/
def Setting.odds (s : Setting) : Odds := ⟨s.share, s.tie, s.share_nonneg, s.share_le_one⟩

/-- A deployment. -/
structure Platform where
  /-- The probability of each combination of the three discoveries and the
  tie-breaking draw. -/
  chances : Draws → ℝ
  /-- The chance that a discovery goes to the pool. -/
  power : ℝ
  /-- The chance that an honest discovery in a tie extends the pool's branch. -/
  sway : ℝ
  /-- The declared hash share and tie-breaking fraction. -/
  setting : Setting

namespace Platform

/-- The expected excess of a policy over the three discoveries, measured
against the declared share. -/
def expected (p : Platform) (choose : Sight → Bool) : ℝ :=
  ∑ x, p.chances x * utility p.setting (play choose x)

/-- With independent draws, honest mining is off by three times the difference
between the chance of a discovery and the declared share. -/
theorem publish_expected (p : Platform)
    (independent : ∀ x, p.chances x = weight p.power p.sway x) :
    p.expected publish = 3 * (p.power - p.setting.share) := by
  have same : ∀ x ∈ (Finset.univ : Finset Draws),
      p.chances x * utility p.setting (play publish x) =
        weight p.power p.sway x * tally p.setting.share (publishPool x) (publishHonest x) :=
    fun x _ => by rw [independent x, publish_utility p.setting x]
  show ∑ x, p.chances x * utility p.setting (play publish x) =
    3 * (p.power - p.setting.share)
  rw [Finset.sum_congr rfl same]
  exact publish_tally_power p.power p.setting.share p.sway

/-- With independent draws at the declared share, withholding the first block
earns the cycle gain at the chance with which a tie goes the pool's way. -/
theorem withhold_expected (p : Platform)
    (independent : ∀ x, p.chances x = weight p.power p.sway x)
    (rated : p.power = p.setting.share) :
    p.expected withholdFirst = gain p.setting.share p.sway := by
  have same : ∀ x ∈ (Finset.univ : Finset Draws),
      p.chances x * utility p.setting (play withholdFirst x) =
        weight p.setting.share p.sway x *
          tally p.setting.share (withholdPool x) (withholdHonest x) :=
    fun x _ => by rw [independent x, rated, withhold_utility p.setting x]
  show ∑ x, p.chances x * utility p.setting (play withholdFirst x) =
    gain p.setting.share p.sway
  rw [Finset.sum_congr rfl same]
  exact withhold_tally_sum p.setting.share p.sway

end Platform

/-- A pool with one fifth of the hash power, and half of the honest miners
extending its branch in a tie. The lower threshold is one quarter. -/
def modest : Setting := ⟨1 / 5, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The modest pool's share is below one half and at or below the lower threshold for its
tie-breaking fraction. -/
theorem modest_bounded :
    modest.share < 1 / 2 ∧ modest.share * (3 - 2 * modest.tie) ≤ 1 - modest.tie := by
  refine ⟨?_, ?_⟩
  · show (1 / 5 : ℝ) < 1 / 2
    norm_num
  · show (1 / 5 : ℝ) * (3 - 2 * (1 / 2)) ≤ 1 - 1 / 2
    norm_num

/-- Independent draws at the declared odds of the modest pool. -/
def ideal : Platform := ⟨weight modest.share modest.tie, modest.share, modest.tie, modest⟩

/-- The certified setting with discoveries that come together. -/
def bursty : Platform := ⟨burst typical.share, typical.share, typical.tie, typical⟩

/-- A pool that declares two fifths and finds each block with chance one fifth. -/
def overstated : Platform := ⟨weight (1 / 5) typical.tie, 1 / 5, typical.tie, typical⟩

/-- The certified share with no honest miner extending the pool's branch. -/
def unsupported : Platform := ⟨weight typical.share 0, typical.share, 0, typical⟩

/-- On the certified setting, the cycle that withholds the first block has a positive expected
excess. -/
theorem typical_gain : 0 < gain typical.share typical.tie := by
  show (0 : ℝ) < 2 / 5 * (1 - 2 / 5) * (2 / 5 * (2 - 1 / 2) - (1 - 1 / 2))
  norm_num

/-- On the deployment whose discoveries come together instead of independently, withholding the
first block has an expected excess of zero. -/
theorem bursty_earns_nothing : bursty.expected withholdFirst = 0 := by
  have same : ∀ x ∈ (Finset.univ : Finset Draws),
      burst typical.share x * utility typical (play withholdFirst x) =
        burst typical.share x * tally typical.share (withholdPool x) (withholdHonest x) :=
    fun x _ => by rw [withhold_utility typical x]
  show ∑ x, burst typical.share x * utility typical (play withholdFirst x) = 0
  rw [Finset.sum_congr rfl same]
  exact burst_withhold_sum typical.share

/-- On the deployment whose pool declares two fifths and finds each block with chance one fifth,
honest mining has a negative expected excess against the declared share. -/
theorem overstated_falls_short : overstated.expected publish < 0 := by
  rw [overstated.publish_expected (fun _ => rfl)]
  show 3 * ((1 / 5 : ℝ) - 2 / 5) < 0
  norm_num

/-- On the deployment at the certified share in which no honest miner extends the pool's branch
in a tie, withholding the first block has a negative expected excess. -/
theorem unsupported_loses : unsupported.expected withholdFirst < 0 := by
  rw [unsupported.withhold_expected (fun _ => rfl) rfl]
  show (2 / 5 : ℝ) * (1 - 2 / 5) * (2 / 5 * (2 - 0) - (1 - 0)) < 0
  norm_num

/-- At the certified share of two fifths some policy of the decision problem
has a positive expected excess. -/
theorem typical_some_policy_gains :
    ¬ ∀ (K : ℕ) (π : (problem typical.odds K).Policy) (n : ℕ),
      (problem typical.odds K).value π n Position.start ≤ 0 := by
  intro never
  have positive : 0 < typical.odds.share := by
    show (0 : ℝ) < 2 / 5
    norm_num
  have half : typical.odds.share < 1 / 2 := by
    show (2 / 5 : ℝ) < 1 / 2
    norm_num
  have safe : (2 / 5 : ℝ) * (3 - 2 * (1 / 2)) ≤ 1 - 1 / 2 :=
    (no_gain_iff typical.odds positive half).mp never
  have wrong : ¬ ((2 / 5 : ℝ) * (3 - 2 * (1 / 2)) ≤ 1 - 1 / 2) := by norm_num
  exact wrong safe

def premises : List (Premise Platform) := [
  ⟨"discovery/independent-draws",
    "The three discoveries and the tie-breaking draw are independent: the probability of each combination is the product of the chances of its parts. Discoveries that cluster, for instance through delays or a change of difficulty, break this.",
    fun p => ∀ x, p.chances x = weight p.power p.sway x⟩,
  ⟨"pool/discovers-at-its-hash-share",
    "The chance that a discovery goes to the pool is the hash share against which its blocks are measured.",
    fun p => p.power = p.setting.share⟩,
  ⟨"network/tie-breaking-fraction",
    "The chance that an honest discovery in a tie extends the pool's branch is the declared tie-breaking fraction. The fraction summarises how blocks propagate; it is declared, not derived.",
    fun p => p.sway = p.setting.tie⟩,
  ⟨"pool/share-at-or-below-the-lower-threshold",
    "The declared share is below one half and at or below one minus the tie-breaking fraction over three minus twice that fraction. That no pool is larger is an obligation on the network.",
    fun p => p.setting.share < 1 / 2 ∧
      p.setting.share * (3 - 2 * p.setting.tie) ≤ 1 - p.setting.tie⟩]

def honestArgument : Argument Platform premises where
  name := "deployment/honest-mining-earns-a-proportional-share"
  description := "Over the three discoveries honest mining has expected excess zero. The tie-breaking fraction is not needed."
  dependencies := ["discovery/independent-draws", "pool/discovers-at-its-hash-share"]
  known := by simp [premises]
  conclusion p := p.expected publish = 0
  proof p evidence := by
    have independent : ∀ x, p.chances x = weight p.power p.sway x :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have rated : p.power = p.setting.share :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    rw [p.publish_expected independent, rated, sub_self, mul_zero]

def withholdArgument : Argument Platform premises where
  name := "deployment/withholding-the-first-block-earns-the-cycle-gain"
  description := "Over the three discoveries, withholding a block found in the first round and mining honestly afterwards has expected excess equal to the cycle gain at the declared share and tie-breaking fraction."
  dependencies := ["discovery/independent-draws", "pool/discovers-at-its-hash-share",
    "network/tie-breaking-fraction"]
  known := by simp [premises]
  conclusion p := p.expected withholdFirst = gain p.setting.share p.setting.tie
  proof p evidence := by
    have independent : ∀ x, p.chances x = weight p.power p.sway x :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have rated : p.power = p.setting.share :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have swayed : p.sway = p.setting.tie :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    rw [p.withhold_expected independent rated, swayed]

def thresholdArgument : Argument Platform premises where
  name := "deployment/withholding-pays-exactly-above-the-threshold"
  description := "For a declared share strictly between zero and one, withholding the first block has a positive expected excess exactly when the share is above one minus the tie-breaking fraction over two minus that fraction."
  dependencies := ["discovery/independent-draws", "pool/discovers-at-its-hash-share",
    "network/tie-breaking-fraction"]
  known := by simp [premises]
  conclusion p := 0 < p.setting.share → p.setting.share < 1 →
    (0 < p.expected withholdFirst ↔
      (1 - p.setting.tie) / (2 - p.setting.tie) < p.setting.share)
  proof p evidence := by
    have independent : ∀ x, p.chances x = weight p.power p.sway x :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have rated : p.power = p.setting.share :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have swayed : p.sway = p.setting.tie :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    intro positive below
    rw [p.withhold_expected independent rated, swayed]
    exact gain_pos_iff positive below p.setting.tie_le_one

def safeArgument : Argument Platform premises where
  name := "deployment/no-publishing-policy-gains-at-or-below-the-lower-threshold"
  description := "In the decision problem at the declared share and tie-breaking fraction, no policy, randomised or not, has a positive expected excess at any horizon and any cap. The decision problem takes independent discoveries at the declared odds as part of its definition, and strategies outside it are not covered."
  dependencies := ["pool/share-at-or-below-the-lower-threshold"]
  known := by simp [premises]
  conclusion p := ∀ (K : ℕ) (π : (problem p.setting.odds K).Policy) (n : ℕ),
    (problem p.setting.odds K).value π n Position.start ≤ 0
  proof p evidence := by
    have bounded : p.setting.share < 1 / 2 ∧
        p.setting.share * (3 - 2 * p.setting.tie) ≤ 1 - p.setting.tie :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    intro K π n
    exact no_policy_gains p.setting.odds bounded.1 bounded.2 K π n

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/discoveries-that-come-together-leave-withholding-no-gain",
      "At the certified share and tie-breaking fraction, with discoveries that all go to the pool or all go to the honest miners, each still going to the pool with its share, withholding the first block has expected excess zero where the cycle gain is positive. The independence premise is not redundant.",
      bursty.expected withholdFirst = 0 ∧ 0 < gain typical.share typical.tie,
      ⟨bursty_earns_nothing, typical_gain⟩⟩,
    ⟨"boundary/a-pool-below-its-declared-share-falls-short-when-honest",
      "A pool that declares two fifths of the hash power and finds each block with chance one fifth has a negative expected excess under honest mining. The premise on the chance of discovery is not redundant.",
      overstated.expected publish < 0, overstated_falls_short⟩,
    ⟨"boundary/without-support-in-a-tie-withholding-loses",
      "At the certified share, if no honest miner extends the pool's branch in a tie, withholding the first block has a negative expected excess where the cycle gain at the declared fraction is positive. The premise on the tie-breaking fraction is not redundant.",
      unsupported.expected withholdFirst < 0 ∧ 0 < gain typical.share typical.tie,
      ⟨unsupported_loses, typical_gain⟩⟩,
    ⟨"boundary/above-the-lower-threshold-some-publishing-policy-gains",
      "At the certified share of two fifths and tie-breaking fraction of one half, it is not the case that every policy of the decision problem has expected excess at most zero at every horizon and cap. The premise on the share is not redundant.",
      ¬ ∀ (K : ℕ) (π : (problem typical.odds K).Policy) (n : ℕ),
        (problem typical.odds K).value π n Position.start ≤ 0,
      typical_some_policy_gains⟩]
  arguments := [honestArgument, withholdArgument, thresholdArgument, safeArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact fun _ => rfl
    · rfl
    · rfl
    · exact modest_bounded
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def discoveryPackage : AssumptionPackage premises :=
  ⟨"proportional-discovery",
    "Discoveries are independent and each goes to the pool with its hash share.",
    ["discovery/independent-draws", "pool/discovers-at-its-hash-share"], by decide,
    by simp [premises]⟩

def tiePackage : AssumptionPackage premises :=
  ⟨"known-tie-breaking",
    "An honest discovery in a tie extends the pool's branch with the declared fraction.",
    ["network/tie-breaking-fraction"], by decide, by simp [premises]⟩

def boundPackage : AssumptionPackage premises :=
  ⟨"bounded-pool", "The pool's share is at or below the lower threshold.",
    ["pool/share-at-or-below-the-lower-threshold"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [discoveryPackage, tiePackage, boundPackage], by decide⟩

end Dovetail.Examples.SelfishMining
