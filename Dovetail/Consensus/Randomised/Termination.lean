import Dovetail.Consensus.Randomised.Progress

/-! Termination: the rounds added up.

`Progress` bounds one round: the step that counts the proposals leaves all
processes holding the same bit with probability at least a half. Here the
rounds are added up, for the processes of `H` that follow and against every
profile of the others.

* Once the followers hold the same bit they keep it, so being split can only
  become less likely from one step to the next.
* A step that counts proposals at most halves the probability of being split.
* So after `r` rounds, that is `2r` steps, the followers are split with
  probability at most `2⁻ʳ`.
* A round after the followers agree, every one of them has decided. So after
  `r + 1` rounds some follower is undecided with probability at most `2⁻ʳ`.

These are bounds on executions of every finite length. The statement about the
infinite execution, that the followers stay undecided for ever with
probability zero, and a bound on the expected number of rounds are not shown;
both would follow from these bounds by the library's results on infinite
executions and on tails. -/
noncomputable section
namespace Dovetail.Consensus.Randomised

/-- If an event has probability at most `r` after every first draw that can
occur, it has probability at most `r`. -/
theorem bind_event_le {X Y : Type} (p : PMF X) (k : X → PMF Y) (E : Set Y) (r : ENNReal)
    (each : ∀ a ∈ p.support, (k a).toOuterMeasure E ≤ r) :
    (p.bind k).toOuterMeasure E ≤ r := by
  have pointwise : ∀ a, p a * (k a).toOuterMeasure E ≤ p a * r := by
    intro a
    by_cases zero : p a = 0
    · have vanish : p a * (k a).toOuterMeasure E = 0 := by rw [zero, zero_mul]
      rw [vanish]
      exact zero_le
    · exact mul_le_mul' (le_refl _) (each a ((PMF.mem_support_iff p a).mpr zero))
  have total : ∑' a, p a * r = r := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have summed : ∑' a, p a * (k a).toOuterMeasure E ≤ ∑' a, p a * r :=
    ENNReal.tsum_le_tsum pointwise
  have bound : ∑' a, p a * (k a).toOuterMeasure E ≤ r := le_trans summed (le_of_eq total)
  rw [PMF.toOuterMeasure_bind_apply]
  exact bound

/-- An event has probability at most one. -/
theorem event_le_one {X : Type} (p : PMF X) (E : Set X) : p.toOuterMeasure E ≤ 1 := by
  classical
  have pointwise : ∀ x, E.indicator p x ≤ p x := by
    intro x
    by_cases inside : x ∈ E
    · exact le_of_eq (Set.indicator_of_mem inside p)
    · rw [Set.indicator_apply, if_neg inside]
      exact zero_le
  have summed : ∑' x, E.indicator p x ≤ ∑' x, p x := ENNReal.tsum_le_tsum pointwise
  have whole : ∑' x, p x = 1 := p.tsum_coe
  rw [PMF.toOuterMeasure_apply]
  exact le_trans summed (le_of_eq whole)

/-- If from outside `B` the next draw never lands in `B'`, and from inside `B`
it does so with probability at most `c`, then `B'` has probability at most `c`
times that of `B`. -/
theorem bind_event_from {X Y : Type} (p : PMF X) (k : X → PMF Y) (B : Set X) (B' : Set Y)
    (c : ENNReal) (stays : ∀ a ∈ p.support, a ∉ B → (k a).toOuterMeasure B' = 0)
    (leaves : ∀ a ∈ p.support, a ∈ B → (k a).toOuterMeasure B' ≤ c) :
    (p.bind k).toOuterMeasure B' ≤ c * p.toOuterMeasure B := by
  classical
  have pointwise : ∀ a, p a * (k a).toOuterMeasure B' ≤ c * B.indicator p a := by
    intro a
    by_cases zero : p a = 0
    · have vanish : p a * (k a).toOuterMeasure B' = 0 := by rw [zero, zero_mul]
      rw [vanish]
      exact zero_le
    · have possible := (PMF.mem_support_iff p a).mpr zero
      by_cases inside : a ∈ B
      · have value : B.indicator p a = p a := Set.indicator_of_mem inside p
        rw [value, mul_comm c (p a)]
        exact mul_le_mul' (le_refl _) (leaves a possible inside)
      · have vanish : p a * (k a).toOuterMeasure B' = 0 := by
          rw [stays a possible inside, mul_zero]
        rw [vanish]
        exact zero_le
  have source : (p.bind k).toOuterMeasure B' = ∑' a, p a * (k a).toOuterMeasure B' := by
    rw [PMF.toOuterMeasure_bind_apply]
  have target : c * p.toOuterMeasure B = ∑' a, c * B.indicator p a := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]
  rw [source, target]
  exact ENNReal.tsum_le_tsum pointwise

/-- If two booleans differ, the first is the negation of the second. -/
theorem bool_other (a b : Bool) (differ : a ≠ b) : a = !b := by
  revert differ
  cases a <;> cases b <;> decide

section Play
variable {n : ℕ}

/-- The histories at whose current state the processes of `H` do not all hold
the same bit. -/
def splitSet (f : ℕ) (H : Finset (Fin n)) : Set (arena n f).Hist :=
  {h | ¬ ∃ v : Bool, ∀ i ∈ H, (History.current h).held i = v}

/-- The histories at whose current state some process of `H` has not decided. -/
def undecidedSet (f : ℕ) (H : Finset (Fin n)) : Set (arena n f).Hist :=
  {h | ¬ ∀ i ∈ H, ∃ v : Bool, (History.current h).decided i = some v}

/-- From a sound state at which proposals are due, the processes of `H` are
split after the step with probability at most a half. -/
theorem step_splits (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (h : (arena n f).Hist)
    (sound : Sound H (History.current h)) (due : (History.current h).proposing = true) :
    ((arena n f).next θ σ (environment n f) h).toOuterMeasure (splitSet f H) ≤
      (2⁻¹ : ENNReal) := by
  obtain ⟨reported, _⟩ := sound
  have reports : Reports H (History.current h).held (History.current h).reports :=
    reported due
  refine bind_event_le _ _ _ _ (fun e _ => ?_)
  refine bind_event_le _ _ _ _ (fun a drawn => ?_)
  have proposes : Proposes f H (History.current h).reports a := by
    intro i member j
    have sent := follower_message f θ σ i (follow i member) h (a i)
      (independent_support _ a drawn i) j
    rw [due] at sent
    exact sent
  obtain ⟨coin, v, agree⟩ := coin_can_agree f H few (History.current h).held
    (History.current h).reports a reports proposes
  have switched : stepLaw f (History.current h) a (History.current h).proposing =
      stepLaw f (History.current h) a true :=
    congrArg (stepLaw f (History.current h) a) due
  have law : (arena n f).step (History.current h) e a =
      (PMF.uniformOfFintype Bool).map
        (fun toss => (afterProposals f (History.current h) a toss, ([] : List Unit))) :=
    switched
  have point : (PMF.uniformOfFintype Bool).toOuterMeasure {!coin} = (2⁻¹ : ENNReal) :=
    (PMF.toOuterMeasure_apply_singleton _ (!coin)).trans (coin_half (!coin))
  have key : (((arena n f).step (History.current h) e a).map
      (History.advance h e a)).toOuterMeasure (splitSet f H) =
        (PMF.uniformOfFintype Bool).toOuterMeasure
          ((History.advance h e a ∘ fun toss =>
            (afterProposals f (History.current h) a toss, ([] : List Unit))) ⁻¹'
              (splitSet f H)) := by
    rw [law, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine le_trans (le_of_eq key) ?_
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) (le_of_eq point)
  intro toss member
  have apart : ¬ ∃ w : Bool, ∀ i ∈ H,
      (afterProposals f (History.current h) a toss).held i = w := member.1
  show toss = !coin
  refine bool_other toss coin (fun same => ?_)
  rw [same] at apart
  exact apart ⟨v, fun i _ => agree i⟩

/-- Once the processes of `H` hold the same bit, they are never split again. -/
theorem agreed_stays (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f) (third : 3 * f < n)
    (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support)
    (agreed : h ∉ splitSet f H) :
    ((arena n f).next θ σ (environment n f) h).toOuterMeasure (splitSet f H) = 0 := by
  have found : ∃ v : Bool, ∀ i ∈ H, (History.current h).held i = v := by
    by_contra absent
    exact agreed absent
  obtain ⟨v, same⟩ := found
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  refine Set.disjoint_left.mpr (fun h' later bad => ?_)
  have kept := (agreed_step f H few third θ σ follow t h reached v same h' later).1
  exact bad ⟨v, kept⟩

/-- When the processes of `H` hold the same bit and proposals are due, every
one of them has decided after the step. -/
theorem agreed_decides (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support)
    (due : (History.current h).proposing = true) (agreed : h ∉ splitSet f H) :
    ((arena n f).next θ σ (environment n f) h).toOuterMeasure (undecidedSet f H) = 0 := by
  have found : ∃ v : Bool, ∀ i ∈ H, (History.current h).held i = v := by
    by_contra absent
    exact agreed absent
  obtain ⟨v, same⟩ := found
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  refine Set.disjoint_left.mpr (fun h' later bad => ?_)
  have all := (agreed_step f H few third θ σ follow t h reached v same h' later).2 due
  exact bad (fun i _ => ⟨v, all i⟩)

/-- Being split never becomes more likely from one step to the next. -/
theorem split_step (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f) (third : 3 * f < n)
    (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) :
    ((arena n f).run θ σ (environment n f) (t + 1)).toOuterMeasure (splitSet f H) ≤
      ((arena n f).run θ σ (environment n f) t).toOuterMeasure (splitSet f H) := by
  have raw : (((arena n f).run θ σ (environment n f) t).bind
      ((arena n f).next θ σ (environment n f))).toOuterMeasure (splitSet f H) ≤
        1 * ((arena n f).run θ σ (environment n f) t).toOuterMeasure (splitSet f H) :=
    bind_event_from _ _ (splitSet f H) (splitSet f H) 1
      (fun h reached agreed => agreed_stays f H few third θ σ follow t h reached agreed)
      (fun h _ _ => event_le_one _ _)
  rw [one_mul] at raw
  exact raw

/-- A step that counts proposals at most halves the probability of being split. -/
theorem split_coin_step (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (odd : t % 2 = 1) :
    ((arena n f).run θ σ (environment n f) (t + 1)).toOuterMeasure (splitSet f H) ≤
      (2⁻¹ : ENNReal) *
        ((arena n f).run θ σ (environment n f) t).toOuterMeasure (splitSet f H) := by
  have raw : (((arena n f).run θ σ (environment n f) t).bind
      ((arena n f).next θ σ (environment n f))).toOuterMeasure (splitSet f H) ≤
        (2⁻¹ : ENNReal) *
          ((arena n f).run θ σ (environment n f) t).toOuterMeasure (splitSet f H) :=
    bind_event_from _ _ (splitSet f H) (splitSet f H) (2⁻¹ : ENNReal)
      (fun h reached agreed => agreed_stays f H few third θ σ follow t h reached agreed)
      (fun h reached _ => step_splits f H few θ σ follow h
        (follower_sound f H few third θ σ follow t h reached)
        ((phase_alternates f θ σ t h reached).mpr odd))
  exact raw

/-- After `r` rounds the processes of `H` are split with probability at most `2⁻ʳ`. -/
theorem split_bound (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f) (third : 3 * f < n)
    (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (r : ℕ) :
    ((arena n f).run θ σ (environment n f) (2 * r)).toOuterMeasure (splitSet f H) ≤
      (2⁻¹ : ENNReal) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact event_le_one _ _
  | succ r ih =>
    have reportStep := split_step f H few third θ σ follow (2 * r)
    have coinStep := split_coin_step f H few third θ σ follow (2 * r + 1) (by omega)
    have middle := reportStep.trans ih
    have index : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [index, pow_succ]
    exact coinStep.trans (le_of_eq_of_le (mul_comm _ _) (mul_le_mul' middle (le_refl _)))

/-- After `r + 1` rounds some process of `H` is undecided with probability at
most `2⁻ʳ`. -/
theorem undecided_bound (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (r : ℕ) :
    ((arena n f).run θ σ (environment n f) (2 * r + 1 + 1)).toOuterMeasure
      (undecidedSet f H) ≤ (2⁻¹ : ENNReal) ^ r := by
  have raw : (((arena n f).run θ σ (environment n f) (2 * r + 1)).bind
      ((arena n f).next θ σ (environment n f))).toOuterMeasure (undecidedSet f H) ≤
        1 * ((arena n f).run θ σ (environment n f) (2 * r + 1)).toOuterMeasure
          (splitSet f H) :=
    bind_event_from _ _ (splitSet f H) (undecidedSet f H) 1
      (fun h reached agreed => agreed_decides f H few third θ σ follow (2 * r + 1) h reached
        ((phase_alternates f θ σ (2 * r + 1) h reached).mpr (by omega)) agreed)
      (fun h _ _ => event_le_one _ _)
  rw [one_mul] at raw
  have reportStep := split_step f H few third θ σ follow (2 * r)
  have rounds := split_bound f H few third θ σ follow r
  exact raw.trans (reportStep.trans rounds)

end Play
end Dovetail.Consensus.Randomised
