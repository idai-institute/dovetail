import Dovetail.Consensus.CommitReveal
import Dovetail.Consensus.CommitRevealConsumer
import Dovetail.TapeExpectation
import Dovetail.OperationalContext

/-! An arena for one round of a commit-and-reveal beacon, for any finite
commutative group and any number of participants.

The other participants' committed values are arbitrary and fixed. One further
honest value is uniform; it is drawn at the start and is the only randomness.
The last revealer is the single strategic player. Its committed value is its
private type, it observes the sum of every other value, and it decides whether
to withhold. A withheld value is left out of the output and costs a deposit.
Its utility is the value a consumer attaches to the output, less the deposit if
it withheld.

The payoff of every deterministic rule in the arena's own game is the average,
over the sums the last revealer may see, of the payoff computed in
`Consensus.CommitReveal`. From that: if no two outputs differ in value by more
than the deposit, no deterministic rule beats revealing; with a prize above the
deposit, always revealing is not a Nash profile; and a single target is hit
with exactly twice the fair probability.

Under an arbitrary strategy, randomised or not, the round is a mixture over the
honest value, and every history it can reach is worth no more than revealing at
the same value when the deposit covers the stake. So under that condition
always revealing is a Nash profile, and the output it produces is uniform. A
consumer whose stake the deposit covers may therefore treat the beacon as a
uniform source. -/
noncomputable section
namespace Dovetail.Examples.CommitReveal
open Consensus.CommitReveal
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The other participants' committed values, the value a consumer attaches to
each output, and the deposit forfeited on withholding. -/
structure Setting (G : Type) where
  size : ℕ
  others : Fin size → G
  value : G → ℝ
  deposit : ℝ

/-- The round: the uniform honest value, the last revealer's committed value,
and, once decided, the output and whether the last value was withheld. -/
structure Round (G : Type) where
  honest : G
  committed : G
  result : Option (G × Bool)

/-- What the last revealer sees: the sum of every other value. -/
def seen (s : Setting G) (round : Round G) : G := round.honest + ∑ i, s.others i

def opening (x a : G) : Round G := ⟨a, x, none⟩

def settle (s : Setting G) (round : Round G) (withhold : Bool) : Round G :=
  ⟨round.honest, round.committed,
    some (output (seen s round) round.committed withhold, withhold)⟩

abbrev arena (s : Setting G) : Arena 1 where
  State := Round G
  Event := Unit
  Action := fun _ => Bool
  EnvAction := Unit
  PrivateType := fun _ => G
  View := fun _ => G
  EnvView := Unit
  initial θ := (PMF.uniformOfFintype G).map (opening (θ 0))
  step round _ actions := PMF.pure (settle s round (actions 0), [])
  observe _ h := seen s (History.current h)
  envObserve _ := ()

/-- The last revealer following a deterministic rule: from its own value and
what it sees, whether to withhold. -/
def policy (s : Setting G) (rule : G → G → Bool) : (arena s).Profile :=
  fun _ x view => PMF.pure (rule x view)

def environment (s : Setting G) : (arena s).Environment := fun _ => PMF.pure ()

def said (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types) (h : (arena s).Hist) :
    Joint (arena s).Action := fun i => rule (θ i) (seen s (History.current h))

def after (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types) (h : (arena s).Hist) :
    (arena s).Hist :=
  History.advance h () (said s rule θ h)
    (settle s (History.current h) (said s rule θ h 0), [])

/-- When the last revealer follows a deterministic rule, the arena's next state from any history
is certain: the history after the round that the rule decides. -/
theorem next_policy (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types)
    (h : (arena s).Hist) :
    (arena s).next θ (policy s rule) (environment s) h = PMF.pure (after s rule θ h) := by
  have together : independent (fun i : Fin 1 => PMF.pure (said s rule θ h i)) =
      PMF.pure (said s rule θ h) := independent_pure (said s rule θ h)
  show ((PMF.pure ()).bind fun e =>
      (independent (fun i : Fin 1 => PMF.pure (said s rule θ h i))).bind fun actions =>
        (PMF.pure ((settle s (History.current h) (actions 0), ([] : List Unit)))).map
          (History.advance h e actions)) =
    PMF.pure (History.advance h () (said s rule θ h)
      (settle s (History.current h) (said s rule θ h 0), []))
  rw [together]
  simp only [PMF.pure_bind, PMF.pure_map]

/-- The executed arena: one round of a deterministic rule is a function of the
uniform honest value. -/
theorem run_policy (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types) :
    (arena s).run θ (policy s rule) (environment s) 1 =
      (PMF.uniformOfFintype G).map
        (fun a => after s rule θ (History.start (opening (θ 0) a))) := by
  have step : (arena s).next θ (policy s rule) (environment s) =
      fun h => PMF.pure (after s rule θ h) := funext (next_policy s rule θ)
  show (((PMF.uniformOfFintype G).map (opening (θ 0))).map History.start).bind
      ((arena s).next θ (policy s rule) (environment s)) = _
  rw [step]
  show (((PMF.uniformOfFintype G).map (opening (θ 0))).map History.start).map
      (after s rule θ) = _
  simp only [PMF.map_comp, Function.comp_def]

/-- The last revealer's utility from the final round. -/
def worthOf (s : Setting G) (round : Round G) : ℝ :=
  match round.result with
  | none => 0
  | some (out, withheld) => s.value out - (bif withheld then s.deposit else 0)

/-- The utility at the end of the round is the payoff at the sum seen. -/
theorem final_worth (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types) (a : G) :
    worthOf s (History.current (after s rule θ (History.start (opening (θ 0) a)))) =
      payoff s.value s.deposit (θ 0) (rule (θ 0)) (a + ∑ i, s.others i) := rfl

def ceiling (s : Setting G) : ℝ := ∑ g, |s.value g| + |s.deposit|

/-- For every setting and round, the absolute value of the last revealer's utility is at most the
arena's ceiling. -/
theorem worth_bounded (s : Setting G) (round : Round G) : |worthOf s round| ≤ ceiling s := by
  have total : ∀ g, |s.value g| ≤ ∑ g, |s.value g| := fun g =>
    Finset.single_le_sum (fun i _ => abs_nonneg (s.value i)) (Finset.mem_univ g)
  have nonneg : 0 ≤ ∑ g, |s.value g| := Finset.sum_nonneg (fun i _ => abs_nonneg (s.value i))
  rcases round with ⟨a, x, result⟩
  cases result with
  | none =>
    show |(0 : ℝ)| ≤ ∑ g, |s.value g| + |s.deposit|
    rw [abs_zero]
    linarith [abs_nonneg s.deposit]
  | some pair =>
    rcases pair with ⟨out, withheld⟩
    cases withheld with
    | true =>
      show |s.value out - s.deposit| ≤ ∑ g, |s.value g| + |s.deposit|
      have triangle := abs_sub (s.value out) s.deposit
      linarith [total out]
    | false =>
      show |s.value out - 0| ≤ ∑ g, |s.value g| + |s.deposit|
      rw [sub_zero]
      linarith [total out, abs_nonneg s.deposit]

def context (s : Setting G) : OperationalContext (arena s) where
  prior := PMF.pure (fun _ => 0)
  environments := {environment s}
  environments_nonempty := ⟨environment s, rfl⟩
  horizon := 1
  utility := fun _ h _ => worthOf s (History.current h)
  outside := fun _ _ => 0
  integrable := fun θ σ η _ _ =>
    Probability.bounded_summable ((arena s).run θ σ η 1)
      (fun h => worthOf s (History.current h)) (ceiling s)
      (fun h => worth_bounded s (History.current h))

/-- The environment of a setting is one of the environments of the setting's operational context. -/
theorem environment_mem (s : Setting G) : environment s ∈ (context s).environments := rfl

/-- One over the number of elements of the group is positive. -/
theorem weight_pos : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G))

/-- The payoff of a deterministic rule in the arena's game is the average of its
payoff over the sums the last revealer may see. -/
theorem payoff_policy (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (policy s rule) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (rule (θ 0)) h := by
  have weight : ∀ a : G, (PMF.uniformOfFintype G a).toReal = (Fintype.card G : ℝ)⁻¹ := by
    intro a
    simp [PMF.uniformOfFintype_apply]
  have each : ∀ a ∈ (Finset.univ : Finset G),
      (PMF.uniformOfFintype G a).toReal *
        worthOf s (History.current (after s rule θ (History.start (opening (θ 0) a)))) =
      (Fintype.card G : ℝ)⁻¹ *
        payoff s.value s.deposit (θ 0) (rule (θ 0)) (a + ∑ i, s.others i) := by
    intro a _
    rw [weight a, final_worth s rule θ a]
  show ∑' h, (((arena s).run θ (policy s rule) (environment s) 1) h).toReal *
      worthOf s (History.current h) = _
  rw [run_policy s rule θ]
  refine (Probability.map_fintype_hasSum (PMF.uniformOfFintype G)
    (fun a => after s rule θ (History.start (opening (θ 0) a)))
    (fun h => worthOf s (History.current h))).tsum_eq.trans ?_
  refine (Finset.sum_congr rfl each).trans ?_
  rw [← Finset.mul_sum,
    sum_translate (∑ i, s.others i) (payoff s.value s.deposit (θ 0) (rule (θ 0)))]

/-- If no two outputs differ in value by more than the deposit, no deterministic
rule does better than revealing. -/
theorem reveal_best_among_rules (s : Setting G)
    (bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit) (rule : G → G → Bool)
    (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (policy s rule) 0 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s (fun _ _ => false)) 0 := by
  have left := payoff_policy s rule θ
  have right : ((context s).game θ (environment s) (environment_mem s)).payoff
      (policy s (fun _ _ => false)) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (fun _ => false) h :=
    payoff_policy s (fun _ _ => false) θ
  rw [left, right]
  exact mul_le_mul_of_nonneg_left
    (reveal_dominates_total s.value s.deposit bounded (θ 0) (rule (θ 0))) weight_pos.le

/-- With a prize above the deposit, always revealing is not a Nash profile:
withholding when the sum seen already is the target is strictly better. -/
theorem honest_not_nash (s : Setting G) (θ : (arena s).Types) {t : G} {V : ℝ}
    (prized : s.value = prize V t) (nonzero : θ 0 ≠ 0) (cheap : s.deposit < V) :
    ¬ ((context s).game θ (environment s) (environment_mem s)).Nash
      (policy s (fun _ _ => false)) := by
  intro nash
  have same : ((context s).game θ (environment s) (environment_mem s)).change
      (policy s (fun _ _ => false)) 0 (policy s (fun _ => greedy t) 0) =
      policy s (fun _ => greedy t) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [StrategicGame.change]
  have deviating : ((context s).game θ (environment s) (environment_mem s)).payoff
      (policy s (fun _ => greedy t)) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff (prize V t) s.deposit (θ 0) (greedy t) h := by
    have computed : ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s (fun _ => greedy t)) 0 =
        (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (greedy t) h :=
      payoff_policy s (fun _ => greedy t) θ
    rw [computed, prized]
  have following : ((context s).game θ (environment s) (environment_mem s)).payoff
      (policy s (fun _ _ => false)) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff (prize V t) s.deposit (θ 0) (fun _ => false) h := by
    have computed : ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s (fun _ _ => false)) 0 =
        (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (fun _ => false) h :=
      payoff_policy s (fun _ _ => false) θ
    rw [computed, prized]
  have bound := nash 0 (policy s (fun _ => greedy t) 0)
  rw [same, deviating, following] at bound
  have gain := withholding_pays V s.deposit nonzero t cheap
  have scaled := mul_lt_mul_of_pos_left gain (weight_pos (G := G))
  linarith

/-- The bias in the arena's own terms: with a prize of one for a single target
and no deposit, the last revealer's payoff is its probability of hitting the
target. Revealing gives one in the size of the group; the greedy rule gives two. -/
theorem bias_doubles (s : Setting G) (θ : (arena s).Types) {t : G}
    (prized : s.value = prize 1 t) (free : s.deposit = 0) (nonzero : θ 0 ≠ 0) :
    ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s (fun _ _ => false)) 0 = (Fintype.card G : ℝ)⁻¹ ∧
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s (fun _ => greedy t)) 0 = 2 * (Fintype.card G : ℝ)⁻¹ := by
  have fair : ∑ h, payoff s.value s.deposit (θ 0) (fun _ => false) h = 1 := by
    rw [prized, reveal_total]
  have doubled : ∑ h, payoff s.value s.deposit (θ 0) (greedy t) h = 2 := by
    rw [prized, free, greedy_total 1 0 nonzero t]
    norm_num
  have revealing : ((context s).game θ (environment s) (environment_mem s)).payoff
      (policy s (fun _ _ => false)) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (fun _ => false) h :=
    payoff_policy s (fun _ _ => false) θ
  have withholding : ((context s).game θ (environment s) (environment_mem s)).payoff
      (policy s (fun _ => greedy t)) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (greedy t) h :=
    payoff_policy s (fun _ => greedy t) θ
  constructor
  · rw [revealing, fair, mul_one]
  · rw [withholding, doubled, mul_comm]

/-- At the end of a round, withholding is worth no more than revealing when the
deposit covers the stake. -/
theorem settle_reveal_best (s : Setting G)
    (bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit) (round : Round G)
    (withhold : Bool) :
    worthOf s (settle s round withhold) ≤ worthOf s (settle s round false) := by
  show payoff s.value s.deposit round.committed (fun _ => withhold) (seen s round) ≤
    payoff s.value s.deposit round.committed (fun _ => false) (seen s round)
  exact reveal_dominates s.value s.deposit bounded round.committed (fun _ => withhold)
    (seen s round)

/-- Every history one round can reach, under any strategy, is worth no more
than revealing from the same state. -/
theorem next_worth (s : Setting G) (bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit)
    (σ : (arena s).Profile) (θ : (arena s).Types) (h h' : (arena s).Hist)
    (reached : h' ∈ ((arena s).next θ σ (environment s) h).support) :
    worthOf s (History.current h') ≤ worthOf s (settle s (History.current h) false) := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  have settled : out ∈ (PMF.pure
      ((settle s (History.current h) (a 0), ([] : List Unit)))).support := ho
  have landed : out = (settle s (History.current h) (a 0), []) :=
    (PMF.mem_support_pure_iff _ _).mp settled
  rw [landed]
  exact settle_reveal_best s bounded (History.current h) (a 0)

/-- The round continued from the honest value `a`, under any profile. -/
def continued (s : Setting G) (σ : (arena s).Profile) (θ : (arena s).Types) (a : G) :
    PMF (arena s).Hist :=
  (arena s).next θ σ (environment s) (History.start (opening (θ 0) a))

/-- Under any profile, one round is a mixture over the uniform honest value. -/
theorem run_any (s : Setting G) (σ : (arena s).Profile) (θ : (arena s).Types) :
    (arena s).run θ σ (environment s) 1 =
      (PMF.uniformOfFintype G).bind (continued s σ θ) := by
  show (((PMF.uniformOfFintype G).map (opening (θ 0))).map History.start).bind
      ((arena s).next θ σ (environment s)) = _
  rw [PMF.map_comp, PMF.bind_map] <;> rfl

/-- If no two outputs differ in value by more than the deposit, no strategy,
randomised or not, does better than revealing. -/
theorem payoff_le_reveal (s : Setting G)
    (bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit) (σ : (arena s).Profile)
    (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 0 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s (fun _ _ => false)) 0 := by
  have each : ∀ a : G, Summable (fun h =>
      ((continued s σ θ a) h).toReal * worthOf s (History.current h)) := fun a =>
    Probability.bounded_summable (continued s σ θ a)
      (fun h => worthOf s (History.current h)) (ceiling s)
      (fun h => worth_bounded s (History.current h))
  have below : ∀ a : G, Probability.expectation (continued s σ θ a)
      (fun h => worthOf s (History.current h)) (each a) ≤
      payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i) := by
    intro a
    refine Probability.expectation_upper (continued s σ θ a)
      (fun h => worthOf s (History.current h)) (each a) _ ?_
    intro h' reached
    have step := next_worth s bounded σ θ (History.start (opening (θ 0) a)) h' reached
    have same : worthOf s (settle s (History.current
        (History.start (opening (θ 0) a) : (arena s).Hist)) false) =
        payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i) := rfl
    exact step.trans (le_of_eq same)
  have whole : Summable (fun h =>
      (((PMF.uniformOfFintype G).bind (continued s σ θ)) h).toReal *
        worthOf s (History.current h)) :=
    Probability.bounded_summable ((PMF.uniformOfFintype G).bind (continued s σ θ))
      (fun h => worthOf s (History.current h)) (ceiling s)
      (fun h => worth_bounded s (History.current h))
  have mixture := Probability.expectation_bind_fintype_le (PMF.uniformOfFintype G)
    (continued s σ θ) (fun h => worthOf s (History.current h))
    (fun a => payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i))
    whole each below
  have left : ((context s).game θ (environment s) (environment_mem s)).payoff σ 0 ≤
      ∑ a, (PMF.uniformOfFintype G a).toReal *
        payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i) := by
    show ∑' h, (((arena s).run θ σ (environment s) 1) h).toReal *
      worthOf s (History.current h) ≤ _
    rw [run_any s σ θ]
    exact mixture
  have weight : ∀ a : G, (PMF.uniformOfFintype G a).toReal = (Fintype.card G : ℝ)⁻¹ := by
    intro a
    simp [PMF.uniformOfFintype_apply]
  have spread : ∀ a ∈ (Finset.univ : Finset G),
      (PMF.uniformOfFintype G a).toReal *
        payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i) =
      (Fintype.card G : ℝ)⁻¹ *
        payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i) := by
    intro a _
    rw [weight a]
  have total : ∑ a, (PMF.uniformOfFintype G a).toReal *
        payoff s.value s.deposit (θ 0) (fun _ => false) (a + ∑ i, s.others i) =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (fun _ => false) h := by
    refine (Finset.sum_congr rfl spread).trans ?_
    rw [← Finset.mul_sum,
      sum_translate (∑ i, s.others i) (payoff s.value s.deposit (θ 0) (fun _ => false))]
  have computed : ((context s).game θ (environment s) (environment_mem s)).payoff
      (policy s (fun _ _ => false)) 0 =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (fun _ => false) h :=
    payoff_policy s (fun _ _ => false) θ
  exact left.trans (le_of_eq (total.trans computed.symm))

/-- If no two outputs differ in value by more than the deposit, always
revealing is a Nash profile, randomised strategies included. -/
theorem reveal_nash (s : Setting G) (bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit)
    (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).Nash
      (policy s (fun _ _ => false)) := by
  intro i τ
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact payoff_le_reveal s bounded _ θ

/-- The output recorded at the end of a round. -/
def outputOf (round : Round G) : Option G := round.result.map Prod.fst

/-- The output of the executed round, under a deterministic rule, has the output
law of the committed value and the rule at that value. -/
theorem output_law (s : Setting G) (rule : G → G → Bool) (θ : (arena s).Types) :
    ((arena s).run θ (policy s rule) (environment s) 1).map
        (fun h => outputOf (History.current h)) =
      (outputLaw (θ 0) (rule (θ 0))).map some := by
  rw [run_policy s rule θ, PMF.map_comp]
  have split : (PMF.uniformOfFintype G).map
      ((fun h : (arena s).Hist => outputOf (History.current h)) ∘
        (fun a => after s rule θ (History.start (opening (θ 0) a)))) =
      ((PMF.uniformOfFintype G).map (fun a => a + ∑ i, s.others i)).map
        (fun h => some (output h (θ 0) (rule (θ 0) h))) := by
    rw [PMF.map_comp] <;> rfl
  refine split.trans ?_
  rw [honest_uniform (∑ i, s.others i)]
  show (PMF.uniformOfFintype G).map (fun h => some (output h (θ 0) (rule (θ 0) h))) =
    ((PMF.uniformOfFintype G).map (fun h => output h (θ 0) (rule (θ 0) h))).map some
  rw [PMF.map_comp] <;> rfl

/-- Under revealing the output of the executed round is uniform, whatever the
other participants committed. -/
theorem reveal_output_law (s : Setting G) (θ : (arena s).Types) :
    ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
        (fun h => outputOf (History.current h)) =
      (PMF.uniformOfFintype G).map some := by
  have law : ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
      (fun h => outputOf (History.current h)) =
      (outputLaw (θ 0) (fun _ => false)).map some := output_law s (fun _ _ => false) θ
  rw [reveal_law] at law
  exact law

/-- The composition condition. If the deposit covers a consumer's stake, always
revealing is a Nash profile, and under it the consumer's outcome has the law a
uniform source would give. -/
theorem consumer_composition {Outcome : Type} (s : Setting G) (θ : (arena s).Types)
    (k : Consumer G Outcome) (staked : s.value = k.value) (covered : k.Covered s.deposit) :
    ((context s).game θ (environment s) (environment_mem s)).Nash
        (policy s (fun _ _ => false)) ∧
      ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
          (fun h => (outputOf (History.current h)).map k.use) =
        (PMF.uniformOfFintype G).map (fun g => some (k.use g)) := by
  have bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit := by
    intro g g'
    rw [staked]
    exact covered (k.use g) (k.use g')
  have law := congrArg (fun p : PMF (Option G) => p.map (Option.map k.use))
    (reveal_output_law s θ)
  have left : ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
      (fun h => (outputOf (History.current h)).map k.use) =
      (((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
        (fun h => outputOf (History.current h))).map (Option.map k.use) := by
    rw [PMF.map_comp] <;> rfl
  have right : ((PMF.uniformOfFintype G).map some).map (Option.map k.use) =
      (PMF.uniformOfFintype G).map (fun g => some (k.use g)) := by
    rw [PMF.map_comp] <;> rfl
  exact ⟨reveal_nash s bounded θ, left.trans (law.trans right)⟩

/-- An election in which the output names the leader and the last revealer wins
a prize if elected: with a prize between zero and the deposit, always revealing
is a Nash profile and the leader is uniform. -/
theorem election_fair_in_equilibrium (s : Setting G) (θ : (arena s).Types) {m : G} {V : ℝ}
    (prized : s.value = prize V m) (nonneg : 0 ≤ V) (covered : V ≤ s.deposit) :
    ((context s).game θ (environment s) (environment_mem s)).Nash
        (policy s (fun _ _ => false)) ∧
      ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
          (fun h => outputOf (History.current h)) =
        (PMF.uniformOfFintype G).map some := by
  have bounded : ∀ g g', s.value g - s.value g' ≤ s.deposit := by
    intro g g'
    rw [prized]
    exact prize_spread nonneg covered m g g'
  exact ⟨reveal_nash s bounded θ, reveal_output_law s θ⟩

end Dovetail.Examples.CommitReveal
