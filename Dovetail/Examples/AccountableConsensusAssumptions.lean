import Dovetail.Examples.AccountableConsensus
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of accountable consensus.

The certificate is about a model: a vote is a signature that cannot be forged,
evidence reaches whoever enforces the penalty, and the stake is still there to
destroy. Here those are premises about a deployment, and each
deployment-level conclusion names the premises it uses.

A deployment has four validators. It consists of the quorum, the votes each
validator cast, the votes shown to the enforcer under each validator's
signature, the stake each validator posted, and the stake each still has
bonded when the penalty is enforced. Convictions are read off the votes shown,
and the stake destroyed is taken from what is bonded.

* If every vote shown under a validator's signature was cast by it, a
  validator that abides in the votes it cast is not convicted. Nothing about
  what reaches the enforcer or about the stake is needed.
* If every vote cast is shown, two final chains in the votes cast are one an
  extension of the other, or the votes shown convict at least `2q - 4`
  validators. Signatures and stakes are not needed for this.
* If every vote cast is shown and the stake posted is still bonded, a fork
  destroys at least `2q - 4` times the least stake posted.

Three deployments show that the premises are not redundant: with a forged
vote a validator that abides is convicted; with nothing shown, two conflicting
chains are final and nobody is convicted; with the stake withdrawn the fork
destroys nothing.

The premises are obligations on a deployment. Nothing here shows that a
signature scheme, a network or a contract meets them. -/
namespace Dovetail.Examples.AccountableConsensus
open Verification
open Consensus.Accountable
open scoped BigOperators
set_option maxRecDepth 16384

/-- The certificate's table as lists: validators zero and one vote for both
chains, validator two for the first and validator three for the second. -/
def tableRows : Fin 4 → List (Block Bool) :=
  ![[a1, a2, a3, b1, b2, b3], [a1, a2, a3, b1, b2, b3], [a1, a2, a3], [b1, b2, b3]]

/-- The same with votes for the second chain shown under validator two's
signature, which it did not cast. -/
def forgedRows : Fin 4 → List (Block Bool) :=
  ![[a1, a2, a3, b1, b2, b3], [a1, a2, a3, b1, b2, b3], [a1, a2, a3, b1, b2, b3],
    [b1, b2, b3]]

/-- Every validator votes for the first chain. -/
def agreedRows : Fin 4 → List (Block Bool) := fun _ => [a1, a2, a3]

/-- Nothing is shown. -/
def hiddenRows : Fin 4 → List (Block Bool) := fun _ => []

/-- The votes of a table given as lists. -/
def votesOf (rows : Fin 4 → List (Block Bool)) : Fin 4 → Finset (Block Bool) :=
  fun i => (rows i).toFinset

/-- The lists are the certificate's table. -/
theorem table_rows : ∀ i, votesOf tableRows i = table i := by
  decide +kernel

/-- When votes for the second chain are shown under validator two's signature, which it did not
cast, the table shown makes validator two slashable. -/
theorem forged_two_slashable : Slashable (chainClock Bool) (votesOf forgedRows) 2 :=
  Or.inl ⟨a1, by decide +kernel, b1, by decide +kernel, by decide, rfl⟩

noncomputable section

/-- A deployment with four validators. -/
structure Platform where
  /-- The number of votes that notarize a block. -/
  quorum : ℕ
  /-- The votes each validator cast. -/
  cast : Fin 4 → Finset (Block Bool)
  /-- The votes shown to the enforcer under each validator's signature. -/
  shown : Fin 4 → Finset (Block Bool)
  /-- The stake each validator posted. -/
  stake : Fin 4 → ℝ
  /-- The stake each validator still has bonded when the penalty is enforced. -/
  bonded : Fin 4 → ℝ

namespace Platform

/-- If every vote shown under a validator's signature was cast by it, a
validator that abides in the votes it cast is not convicted. -/
theorem abider_not_convicted (p : Platform) (genuine : ∀ i, p.shown i ⊆ p.cast i)
    (i : Fin 4) (abides : Abides (chainClock Bool) p.cast i) :
    ¬ Slashable (chainClock Bool) p.shown i :=
  fun convicted => abides_not_slashable (chainClock Bool) p.cast i abides
    (slashable_mono (chainClock Bool) p.shown p.cast genuine i convicted)

/-- If every vote cast is shown, two final chains are one an extension of the
other or the votes shown convict at least `2q - 4` validators. -/
theorem fork_shows (p : Platform) (delivered : ∀ i, p.cast i ⊆ p.shown i)
    (c d : Block Bool) (fc : Final p.quorum p.cast c) (fd : Final p.quorum p.cast d) :
    c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin 4), 2 * p.quorum ≤ 4 + guilty.card ∧
      ∀ i ∈ guilty, Slashable (chainClock Bool) p.shown i := by
  rcases final_chains_comparable p.quorum p.cast c d fc fd with forward | backward |
    ⟨guilty, many, convicted⟩
  · exact Or.inl forward
  · exact Or.inr (Or.inl backward)
  · exact Or.inr (Or.inr ⟨guilty, many, fun i member =>
      slashable_mono (chainClock Bool) p.cast p.shown delivered i (convicted i member)⟩)

/-- If every vote cast is shown and the stake posted is still bonded, a fork
destroys at least `2q - 4` times the least stake posted. -/
theorem fork_burns_stake (p : Platform) (delivered : ∀ i, p.cast i ⊆ p.shown i)
    (kept : ∀ i, p.bonded i = p.stake i) (least : ℝ) (each : ∀ i, least ≤ p.stake i)
    (nonneg : 0 ≤ least) (c d : Block Bool) (fc : Final p.quorum p.cast c)
    (fd : Final p.quorum p.cast d) (forward : ¬ c <:+ d) (backward : ¬ d <:+ c) :
    least * (2 * (p.quorum : ℝ) - ((4 : ℕ) : ℝ)) ≤
      burned (chainClock Bool) p.shown p.bonded := by
  have covered : ∀ i, least ≤ p.bonded i := by
    intro i
    rw [kept i]
    exact each i
  rcases p.fork_shows delivered c d fc fd with continued | extended |
    ⟨guilty, many, convicted⟩
  · exact absurd continued forward
  · exact absurd extended backward
  · have raw := convicted_loss (chainClock Bool) p.shown p.bonded least covered nonneg
      p.quorum ∅ guilty many convicted
    rw [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at raw
    exact raw

end Platform

/-- A quorum of three, every validator voting for the first chain, every vote
shown, and stakes of ten that are still bonded. -/
def ideal : Platform :=
  ⟨3, votesOf agreedRows, votesOf agreedRows, fun _ => 10, fun _ => 10⟩

/-- The certificate's table, with votes for the second chain shown under
validator two's signature. -/
def framed : Platform := ⟨3, table, votesOf forgedRows, fun _ => 10, fun _ => 10⟩

/-- The certificate's table with nothing shown to the enforcer. -/
def hidden : Platform := ⟨3, table, fun _ => ∅, fun _ => 10, fun _ => 10⟩

/-- The certificate's table with every stake withdrawn before the penalty. -/
def drained : Platform := ⟨3, table, table, fun _ => 10, fun _ => 0⟩

/-- With a forged vote, validator two abides in what it cast and is convicted. -/
theorem framed_convicts :
    Abides (chainClock Bool) framed.cast 2 ∧ Slashable (chainClock Bool) framed.shown 2 :=
  ⟨table_two_abides, forged_two_slashable⟩

/-- With nothing shown, two conflicting chains are final and nobody is convicted. -/
theorem hidden_fork :
    Final 3 hidden.cast a2 ∧ Final 3 hidden.cast b2 ∧ ¬ (a2 <:+ b2) ∧ ¬ (b2 <:+ a2) ∧
      ∀ i, ¬ Slashable (chainClock Bool) hidden.shown i := by
  refine ⟨table_first_final, table_second_final, table_conflict.1, table_conflict.2, ?_⟩
  intro i convicted
  rcases convicted with ⟨b, member, _⟩ | ⟨b, member, _⟩
  · exact absurd member (Finset.notMem_empty b)
  · exact absurd member (Finset.notMem_empty b)

/-- With the stake withdrawn, the votes of the fork destroy nothing, where the
bound for stakes of ten and a quorum of three is twenty. -/
theorem drained_burns_nothing :
    burned (chainClock Bool) drained.shown drained.bonded = 0 ∧
      (0 : ℝ) < 10 * (2 * ((3 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · show ∑ i ∈ slashed (chainClock Bool) drained.shown, drained.bonded i = 0
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  · norm_num

def premises : List (Premise Platform) := [
  ⟨"signatures/unforgeable",
    "Every vote shown under a validator's signature was cast by that validator. No signature scheme is modelled and no computational claim is made.",
    fun p => ∀ i, p.shown i ⊆ p.cast i⟩,
  ⟨"evidence/reaches-the-enforcer",
    "Every vote cast is shown to whoever enforces the penalty. Votes that are withheld from the enforcer, or that arrive after it has acted, break this.",
    fun p => ∀ i, p.cast i ⊆ p.shown i⟩,
  ⟨"stake/still-bonded",
    "When the penalty is enforced each validator still has bonded the stake it posted. A validator that has withdrawn in the meantime breaks this.",
    fun p => ∀ i, p.bonded i = p.stake i⟩]

def cleanArgument : Argument Platform premises where
  name := "deployment/a-validator-that-abides-is-not-convicted"
  description := "A validator that cast one vote for each epoch and never a vote for a shorter block than before is not convicted by the votes shown, whatever the other validators cast. Nothing about what reaches the enforcer or about the stake is needed."
  dependencies := ["signatures/unforgeable"]
  known := by simp [premises]
  conclusion p := ∀ i, Abides (chainClock Bool) p.cast i →
    ¬ Slashable (chainClock Bool) p.shown i
  proof p evidence := by
    have genuine : ∀ i, p.shown i ⊆ p.cast i :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    exact fun i abides => p.abider_not_convicted genuine i abides

def evidenceArgument : Argument Platform premises where
  name := "deployment/two-conflicting-final-chains-convict-those-responsible"
  description := "Any two chains that are final in the votes cast are one an extension of the other, or the votes shown convict a set of validators whose number together with the four validators is at least twice the quorum. Signatures and stakes are not needed for this."
  dependencies := ["evidence/reaches-the-enforcer"]
  known := by simp [premises]
  conclusion p := ∀ c d : Block Bool, Final p.quorum p.cast c → Final p.quorum p.cast d →
    c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin 4), 2 * p.quorum ≤ 4 + guilty.card ∧
      ∀ i ∈ guilty, Slashable (chainClock Bool) p.shown i
  proof p evidence := by
    have delivered : ∀ i, p.cast i ⊆ p.shown i :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    exact fun c d fc fd => p.fork_shows delivered c d fc fd

def costArgument : Argument Platform premises where
  name := "deployment/a-fork-destroys-the-stake-of-those-responsible"
  description := "If every stake posted is at least some amount, two conflicting final chains in the votes cast destroy at least twice the quorum less four, times that amount, of the stake still bonded."
  dependencies := ["evidence/reaches-the-enforcer", "stake/still-bonded"]
  known := by simp [premises]
  conclusion p := ∀ least : ℝ, (∀ i, least ≤ p.stake i) → 0 ≤ least →
    ∀ c d : Block Bool, Final p.quorum p.cast c → Final p.quorum p.cast d →
      ¬ c <:+ d → ¬ d <:+ c →
      least * (2 * (p.quorum : ℝ) - ((4 : ℕ) : ℝ)) ≤
        burned (chainClock Bool) p.shown p.bonded
  proof p evidence := by
    have delivered : ∀ i, p.cast i ⊆ p.shown i :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have kept : ∀ i, p.bonded i = p.stake i :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact fun least each nonneg c d fc fd forward backward =>
      p.fork_burns_stake delivered kept least each nonneg c d fc fd forward backward

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/a-forged-vote-convicts-a-validator-that-abides",
      "On the certificate's table, with votes for the second chain shown under validator two's signature, validator two abides in the votes it cast and the votes shown convict it. The premise on signatures is not redundant.",
      Abides (chainClock Bool) framed.cast 2 ∧ Slashable (chainClock Bool) framed.shown 2,
      framed_convicts⟩,
    ⟨"boundary/a-fork-with-nothing-shown-convicts-nobody",
      "On the certificate's table with nothing shown to the enforcer, two chains are final, neither extends the other, and no validator is convicted. The premise that evidence reaches the enforcer is not redundant.",
      Final 3 hidden.cast a2 ∧ Final 3 hidden.cast b2 ∧ ¬ (a2 <:+ b2) ∧ ¬ (b2 <:+ a2) ∧
        ∀ i, ¬ Slashable (chainClock Bool) hidden.shown i,
      hidden_fork⟩,
    ⟨"boundary/a-fork-after-the-stake-is-withdrawn-destroys-nothing",
      "On the certificate's table with every vote shown and every stake withdrawn, the stake destroyed is zero, where with stakes of ten and a quorum of three the bound is twenty. The premise that the stake is still bonded is not redundant.",
      burned (chainClock Bool) drained.shown drained.bonded = 0 ∧
        (0 : ℝ) < 10 * (2 * ((3 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)),
      drained_burns_nothing⟩]
  arguments := [cleanArgument, evidenceArgument, costArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact fun _ => Finset.Subset.refl _
    · exact fun _ => Finset.Subset.refl _
    · exact fun _ => rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def signaturePackage : AssumptionPackage premises :=
  ⟨"unforgeable-signatures", "A vote shown under a validator's signature was cast by it.",
    ["signatures/unforgeable"], by decide, by simp [premises]⟩

def evidencePackage : AssumptionPackage premises :=
  ⟨"delivered-evidence", "Every vote cast is shown to whoever enforces the penalty.",
    ["evidence/reaches-the-enforcer"], by decide, by simp [premises]⟩

def stakePackage : AssumptionPackage premises :=
  ⟨"bonded-stake", "The stake posted is still bonded when the penalty is enforced.",
    ["stake/still-bonded"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [signaturePackage, evidencePackage, stakePackage], by decide⟩

end
end Dovetail.Examples.AccountableConsensus
