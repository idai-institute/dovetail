import Dovetail.Consensus.Randomised.Arena

/-! The chance that a round of Ben-Or's agreement ends with all processes
holding the same bit.

By the time the coin of a round is tossed, the proposals of that round have
been sent. Whatever they are, some value of the coin makes every process adopt
the same bit: the bit a follower proposed if one did, and any bit otherwise.
The coin is fair and no strategy can see it before choosing its proposals, so
it takes that value with probability a half.

So from every reachable state at which proposals are due, under every profile
in which the processes of `H` follow, all processes hold the same bit after
the step with probability at least a half. Once they do, the next proposals
make every process decide; that is `agreed_step`.

This is a statement about one round. Nothing here adds the rounds up: that the
protocol ends with probability one, and how long it takes, are not shown. -/
noncomputable section
namespace Dovetail.Consensus.Randomised

/-- If an event has probability at least `r` after every first draw that can
occur, it has probability at least `r`. -/
theorem bind_event_ge {X Y : Type} (p : PMF X) (k : X → PMF Y) (E : Set Y) (r : ENNReal)
    (each : ∀ a ∈ p.support, r ≤ (k a).toOuterMeasure E) :
    r ≤ (p.bind k).toOuterMeasure E := by
  have pointwise : ∀ a, p a * r ≤ p a * (k a).toOuterMeasure E := by
    intro a
    by_cases zero : p a = 0
    · have vanish : p a * r = 0 := by rw [zero, zero_mul]
      rw [vanish]
      exact zero_le
    · exact mul_le_mul' (le_refl _) (each a ((PMF.mem_support_iff p a).mpr zero))
  have total : ∑' a, p a * r = r := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have summed : ∑' a, p a * r ≤ ∑' a, p a * (k a).toOuterMeasure E :=
    ENNReal.tsum_le_tsum pointwise
  have bound : r ≤ ∑' a, p a * (k a).toOuterMeasure E :=
    le_trans (le_of_eq total.symm) summed
  rw [PMF.toOuterMeasure_bind_apply]
  exact bound

/-- A fair coin shows each side with probability one half. -/
theorem coin_half (coin : Bool) : PMF.uniformOfFintype Bool coin = (2⁻¹ : ENNReal) := by
  have value : PMF.uniformOfFintype Bool coin = ((Fintype.card Bool : ℕ) : ENNReal)⁻¹ :=
    PMF.uniformOfFintype_apply coin
  rw [Fintype.card_bool] at value
  exact value.trans (by simp)

section Play
variable {n : ℕ}

/-- All processes hold the same bit. -/
def Settled (s : Net n) : Prop := ∃ v : Bool, ∀ k, s.held k = v

/-- From a sound state at which proposals are due, all processes hold the same
bit after the step with probability at least a half. -/
theorem step_agrees (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (h : (arena n f).Hist)
    (sound : Sound H (History.current h)) (due : (History.current h).proposing = true) :
    (2⁻¹ : ENNReal) ≤ ((arena n f).next θ σ (environment n f) h).toOuterMeasure
      {h' | Settled (History.current h')} := by
  obtain ⟨reported, _⟩ := sound
  have reports : Reports H (History.current h).held (History.current h).reports :=
    reported due
  refine bind_event_ge _ _ _ _ (fun e _ => ?_)
  refine bind_event_ge _ _ _ _ (fun a drawn => ?_)
  have proposes : Proposes f H (History.current h).reports a := by
    intro i member j
    have sent := follower_message f θ σ i (follow i member) h (a i)
      (independent_support _ a drawn i) j
    rw [due] at sent
    exact sent
  obtain ⟨coin, v, agree⟩ := coin_can_agree f H few (History.current h).held
    (History.current h).reports a reports proposes
  have target : Settled (afterProposals f (History.current h) a coin) :=
    Exists.intro v agree
  have switched : stepLaw f (History.current h) a (History.current h).proposing =
      stepLaw f (History.current h) a true :=
    congrArg (stepLaw f (History.current h) a) due
  have law : (arena n f).step (History.current h) e a =
      (PMF.uniformOfFintype Bool).map
        (fun toss => (afterProposals f (History.current h) a toss, ([] : List Unit))) :=
    switched
  have point : (PMF.uniformOfFintype Bool).toOuterMeasure {coin} = (2⁻¹ : ENNReal) :=
    (PMF.toOuterMeasure_apply_singleton _ coin).trans (coin_half coin)
  have key : (((arena n f).step (History.current h) e a).map
      (History.advance h e a)).toOuterMeasure {h' | Settled (History.current h')} =
        (PMF.uniformOfFintype Bool).toOuterMeasure
          ((History.advance h e a ∘ fun toss =>
            (afterProposals f (History.current h) a toss, ([] : List Unit))) ⁻¹'
              {h' | Settled (History.current h')}) := by
    rw [law, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (le_of_eq key.symm)
  refine le_trans (le_of_eq point.symm) (PMF.toOuterMeasure_mono _ ?_)
  intro toss member
  have same : toss = coin := member.1
  rw [same]
  exact target

/-- In every round, whatever has happened and whatever the other processes do,
the step that counts the proposals leaves all processes holding the same bit
with probability at least a half. -/
theorem round_agrees (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support)
    (due : (History.current h).proposing = true) :
    (2⁻¹ : ENNReal) ≤ ((arena n f).next θ σ (environment n f) h).toOuterMeasure
      {h' | Settled (History.current h')} :=
  step_agrees f H few θ σ follow h
    (follower_sound f H few third θ σ follow t h reached) due

end Play
end Dovetail.Consensus.Randomised
