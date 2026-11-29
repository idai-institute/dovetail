import Dovetail.Consensus.Randomised.Progress
import Dovetail.Protocol.Verification
import Mathlib.Data.Fin.VecNotation

/-! Certificate for randomised Byzantine agreement with a common coin.

The certified model has four processes, of which any one may deviate. Each
starts with a bit. In a round every process reports its bit to every process,
proposes a bit that more than `(n + f) / 2` processes reported to it, and then,
after a fair coin has been tossed for all, adopts a bit that at least `f + 1`
processes proposed to it, or the coin if there is none. A process that receives
proposals for a bit from more than `(n + f) / 2` processes decides it. These are
the thresholds of Ben-Or's protocol with one coin for all. The requirements
quantify over every number of processes `n` and every bound `f` with `n` more
than three times `f`.

A process that deviates may send different bits to different receivers, or
nothing, and may choose its messages from the whole history. Messages sent are
received in the same step, and the coin of a round is tossed after the
proposals of that round have been sent.

Agreement: no two processes ever decide different bits, and a decided bit is
the bit every process holds from then on.

Validity: if the followers all start with the same bit, no other bit is ever
decided, and every process has decided it when the first round ends.

Progress, for one round: from every reachable state at which proposals are due,
all processes hold the same bit after the step with probability at least a
half; and once the followers hold the same bit they keep it, and the next
proposals make every process decide it.

Nothing here adds the rounds up. That the protocol ends with probability one,
the bound on the chance of running for many rounds, and the expected number of
rounds are not certified. Nor is anything claimed about a coin that can be
predicted or biased, about messages that are delayed, or about processes that
act in their own interest. -/
noncomputable section
namespace Dovetail.Examples.RandomisedAgreement
open Consensus.Randomised

/-- The inputs of the certified model: two processes start with each bit. -/
def inputs : Fin 4 → Bool := ![true, false, true, false]

/-- Of four processes, all but any one are three. -/
theorem all_but_one (bad : Fin 4) :
    4 ≤ ((Finset.univ : Finset (Fin 4)).erase bad).card + 1 := by
  have size : ((Finset.univ : Finset (Fin 4)).erase bad).card = 4 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ, Fintype.card_fin]
  omega

abbrev model : Verification.Model 4 := ⟨arena 4 1, context 4 1 inputs, honest 4 1,
  "Byzantine agreement on a bit by Ben-Or's protocol with a common coin. Four processes, each with a bit as its input, exchange messages in rounds; every process sends a message to every process, and every message sent is received in the same step, attributed to its sender. A round is two steps. First every process reports the bit it holds. Then every process proposes the bit that more than (n + f) / 2 processes reported to it, or nothing; a fair coin is tossed for all after the proposals are sent; and each process adopts a bit that at least f + 1 processes proposed to it, or the coin if there is none, and decides a bit that more than (n + f) / 2 processes proposed to it. Here n is four and f is one. A process that follows sends the same message to every process. Any other process may send different bits to different processes, or nothing, chosen from the whole history of messages, coins and bits. The record keeps a bit and a decision for every process; for a process that does not follow they are what a follower in its place would hold and decide. There are no utilities in this model. Requirements that quantify over the number of processes and the bound f hold for all of them."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"round/no-two-receivers-propose-different-bits",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f →
      ∀ (held : Fin n → Bool) (reports : Table n), Reports H held reports →
      ∀ (j j' : Fin n) (v v' : Bool), majority f reports j = some v →
        majority f reports j' = some v' → v = v'⟩,
  ⟨"round/a-common-bit-is-decided-and-kept-by-every-receiver",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (held : Fin n → Bool) (reports proposals : Table n), Reports H held reports →
      Proposes f H reports proposals → ∀ v : Bool, (∀ i ∈ H, held i = v) →
      ∀ (j : Fin n) (coin : Bool),
        majority f proposals j = some v ∧ adopt f proposals j coin = v⟩,
  ⟨"round/a-decision-binds-every-receiver-whatever-the-coin",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (held : Fin n → Bool) (reports proposals : Table n), Reports H held reports →
      Proposes f H reports proposals → ∀ (j : Fin n) (v : Bool),
      majority f proposals j = some v → ∀ (k : Fin n) (coin : Bool),
        adopt f proposals k coin = v⟩,
  ⟨"round/without-a-proposal-every-receiver-adopts-the-coin",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f →
      ∀ (reports proposals : Table n), Proposes f H reports proposals →
      (∀ i ∈ H, majority f reports i = none) → ∀ (coin : Bool) (k : Fin n),
        adopt f proposals k coin = coin⟩,
  ⟨"round/some-value-of-the-coin-makes-every-receiver-adopt-the-same-bit",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f →
      ∀ (held : Fin n → Bool) (reports proposals : Table n), Reports H held reports →
      Proposes f H reports proposals →
        ∃ coin v : Bool, ∀ k, adopt f proposals k coin = v⟩,
  ⟨"agreement/no-two-processes-ever-decide-different-bits",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (θ : (arena n f).Types) (σ : (arena n f).Profile),
      (∀ i ∈ H, σ i = honest n f i) → ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
      ∀ (j j' : Fin n) (v v' : Bool), (History.current h).decided j = some v →
        (History.current h).decided j' = some v' → v = v'⟩,
  ⟨"agreement/a-decided-bit-is-the-bit-every-process-holds",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (θ : (arena n f).Types) (σ : (arena n f).Profile),
      (∀ i ∈ H, σ i = honest n f i) → ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
      ∀ (j : Fin n) (v : Bool), (History.current h).decided j = some v →
        ∀ k, (History.current h).held k = v⟩,
  ⟨"validity/a-common-input-is-the-only-bit-decided-and-is-decided-in-the-first-round",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (θ : (arena n f).Types) (σ : (arena n f).Profile),
      (∀ i ∈ H, σ i = honest n f i) → ∀ v : Bool, (∀ i ∈ H, θ i = v) →
      ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
        (∀ j w, (History.current h).decided j = some w → w = v) ∧
          (2 ≤ t → ∀ j, (History.current h).decided j = some v)⟩,
  ⟨"rounds/reports-and-proposals-alternate-whatever-anyone-does",
    ∀ (n f : ℕ) (θ : (arena n f).Types) (σ : (arena n f).Profile) (t : ℕ)
      (h : (arena n f).Hist), h ∈ ((arena n f).run θ σ (environment n f) t).support →
        ((History.current h).proposing = true ↔ t % 2 = 1)⟩,
  ⟨"progress/every-round-ends-in-agreement-with-probability-at-least-a-half",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (θ : (arena n f).Types) (σ : (arena n f).Profile),
      (∀ i ∈ H, σ i = honest n f i) → ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
      (History.current h).proposing = true →
        (2⁻¹ : ENNReal) ≤ ((arena n f).next θ σ (environment n f) h).toOuterMeasure
          {h' | Settled (History.current h')}⟩,
  ⟨"progress/followers-who-agree-stay-agreed-and-the-next-proposals-decide",
    ∀ (n f : ℕ) (H : Finset (Fin n)), n ≤ H.card + f → 3 * f < n →
      ∀ (θ : (arena n f).Types) (σ : (arena n f).Profile),
      (∀ i ∈ H, σ i = honest n f i) → ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
      ∀ v : Bool, (∀ i ∈ H, (History.current h).held i = v) →
      ∀ h' : (arena n f).Hist, h' ∈ ((arena n f).next θ σ (environment n f) h).support →
        (∀ i ∈ H, (History.current h').held i = v) ∧
          ((History.current h).proposing = true →
            ∀ j, (History.current h').decided j = some v)⟩,
  ⟨"instance/four-processes-whichever-one-deviates-decisions-agree",
    ∀ (bad : Fin 4) (θ : (arena 4 1).Types) (σ : (arena 4 1).Profile),
      (∀ i, i ≠ bad → σ i = honest 4 1 i) → ∀ (t : ℕ) (h : (arena 4 1).Hist),
      h ∈ ((arena 4 1).run θ σ (environment 4 1) t).support →
      ∀ (j j' : Fin 4) (v v' : Bool), (History.current h).decided j = some v →
        (History.current h).decided j' = some v' → v = v'⟩,
  ⟨"instance/a-round-of-four-processes-agrees-with-probability-a-half-whichever-one-deviates",
    ∀ (bad : Fin 4) (θ : (arena 4 1).Types) (σ : (arena 4 1).Profile),
      (∀ i, i ≠ bad → σ i = honest 4 1 i) → ∀ (t : ℕ) (h : (arena 4 1).Hist),
      h ∈ ((arena 4 1).run θ σ (environment 4 1) t).support →
      (History.current h).proposing = true →
        (2⁻¹ : ENNReal) ≤ ((arena 4 1).next θ σ (environment 4 1) h).toOuterMeasure
          {h' | Settled (History.current h')}⟩]

abbrev bundle : Verification.Bundle 4 :=
  ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ f H few held reports follow j j' v v' chose chose' =>
      proposals_agree f H few held reports follow j j' v v' chose chose'
  · exact fun _ f H few third held reports proposals follow act v all j coin =>
      unanimous_round f H few third held reports proposals follow act v all j coin
  · exact fun _ f H few third held reports proposals follow act j v decided k coin =>
      decision_binds f H few third held reports proposals follow act j v decided k coin
  · exact fun _ f H few reports proposals act silent coin k =>
      no_proposal_follows_coin f H few reports proposals act silent coin k
  · exact fun _ f H few held reports proposals follow act =>
      coin_can_agree f H few held reports proposals follow act
  · exact fun _ f H few third θ σ follow t h reached j j' v v' one other =>
      arena_agreement f H few third θ σ follow t h reached j j' v v' one other
  · exact fun _ f H few third θ σ follow t h reached j v chosen k =>
      decision_held f H few third θ σ follow t h reached j v chosen k
  · exact fun _ f H few third θ σ follow v same t h reached =>
      arena_validity f H few third θ σ follow v same t h reached
  · exact fun _ f θ σ t h reached => phase_alternates f θ σ t h reached
  · exact fun _ f H few third θ σ follow t h reached due =>
      round_agrees f H few third θ σ follow t h reached due
  · exact fun _ f H few third θ σ follow t h reached v agreed h' later =>
      agreed_step f H few third θ σ follow t h reached v agreed h' later
  · exact fun bad θ σ follow t h reached j j' v v' one other =>
      arena_agreement 1 (Finset.univ.erase bad) (all_but_one bad) (by decide) θ σ
        (fun i member => follow i (Finset.ne_of_mem_erase member)) t h reached j j' v v'
        one other
  · exact fun bad θ σ follow t h reached due =>
      round_agrees 1 (Finset.univ.erase bad) (all_but_one bad) (by decide) θ σ
        (fun i member => follow i (Finset.ne_of_mem_erase member)) t h reached due

end Dovetail.Examples.RandomisedAgreement
