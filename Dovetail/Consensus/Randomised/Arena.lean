import Dovetail.Consensus.Randomised.Round
import Dovetail.OperationalContext
import Dovetail.IndependentLaws
import Mathlib.Probability.Distributions.Uniform

/-! An arena for Ben-Or's Byzantine agreement with a common coin.

There are `n` processes, each with a bit as its input. The record holds the bit
each process holds, the reports of the current round, what each process has
decided, and whether reports or proposals are due. A round is two steps. In the
first every process sends every process a report, and the reports are recorded.
In the second every process sends every process a proposal; then a fair coin is
tossed, each process adopts a bit from the proposals it received and the coin,
and a process that received proposals for one bit from more than `(n + f) / 2`
processes decides that bit. A decision is never changed. The rounds go on for
as long as the execution does.

The coin is ideal: one toss for all, uniform, made after the proposals of its
round have been sent. Every message sent is received in the same step.

A strategy sees the whole history: every message sent to anyone, every coin
tossed, every bit held. A process that follows the protocol reports the bit it
holds and proposes what the reports give it, the same to every receiver. A
process that does not may send different messages to different receivers, or
nothing, and may choose them from everything that has happened. The record
keeps a bit and a decision for every process; for a process that does not
follow, they are what a follower in its place would hold and decide.

All results are for every profile in which the processes of a set `H` follow,
where all but at most `f` processes are in `H` and `n` is more than three times
`f`, at every state the execution can reach after any number of steps.

* Agreement. No two processes decide different bits, and a decided bit is the
  bit every process holds from then on.
* Validity. If the followers all start with the same bit, no other bit is ever
  decided, and every process has decided it when the first round ends.
* Once the followers hold the same bit they keep it, and the next proposals
  make every process decide it. -/
noncomputable section
namespace Dovetail.Consensus.Randomised

/-- The record of an execution. -/
structure Net (n : ℕ) where
  /-- Whether the reports of the round are in and its proposals are due. -/
  proposing : Bool
  /-- The bit each process holds. -/
  held : Fin n → Bool
  /-- The reports of the current round. -/
  reports : Table n
  /-- What each process has decided, if anything. -/
  decided : Fin n → Option Bool

section Play
variable {n : ℕ}

/-- The record at the start: each process holds its input. -/
def opening (inputs : Fin n → Bool) : Net n :=
  ⟨false, inputs, fun _ _ => none, fun _ => none⟩

/-- A decision already made stands; otherwise the new one is recorded. -/
def keep : Option Bool → Option Bool → Option Bool
  | some a, _ => some a
  | none, b => b

/-- If any decision already made is for the bit `v`, recording a decision for `v` leaves `v`
decided. -/
theorem keep_decision (old : Option Bool) (v : Bool) (sole : ∀ w, old = some w → w = v) :
    keep old (some v) = some v := by
  cases old with
  | none => rfl
  | some w => exact congrArg some (sole w rfl)

/-- The reports of a round are recorded. -/
def afterReports (s : Net n) (acts : Table n) : Net n :=
  ⟨true, s.held, acts, s.decided⟩

/-- The proposals of a round are counted against the coin. -/
def afterProposals (f : ℕ) (s : Net n) (acts : Table n) (coin : Bool) : Net n :=
  ⟨false, fun k => adopt f acts k coin, s.reports,
    fun j => keep (s.decided j) (majority f acts j)⟩

/-- One step, by whether proposals are due. The coin is tossed in the step
that counts the proposals. -/
def stepLaw (f : ℕ) (s : Net n) (acts : Table n) : Bool → PMF (Net n × List Unit)
  | false => PMF.pure (afterReports s acts, [])
  | true => (PMF.uniformOfFintype Bool).map (fun coin => (afterProposals f s acts coin, []))

/-- What a follower sends to every process: its bit when reports are due, and
what the reports give it when proposals are due. -/
def message (f : ℕ) (s : Net n) (i : Fin n) : Bool → Option Bool
  | false => some (s.held i)
  | true => majority f s.reports i

/-- A boolean is false or true. -/
theorem phase_cases (b : Bool) : b = false ∨ b = true := by
  cases b with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

/-- An optional bit is either absent or some bit. -/
theorem option_cases (o : Option Bool) : o = none ∨ ∃ w, o = some w := by
  cases o with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w, rfl⟩

abbrev arena (n f : ℕ) : Arena n where
  State := Net n
  Event := Unit
  Action := fun _ => Fin n → Option Bool
  EnvAction := Unit
  PrivateType := fun _ => Bool
  View := fun _ => History (Net n) Unit (Table n) Unit
  EnvView := Unit
  initial θ := PMF.pure (opening θ)
  step s _ acts := stepLaw f s acts s.proposing
  observe _ h := h
  envObserve _ := ()

def environment (n f : ℕ) : (arena n f).Environment :=
  fun _ => PMF.pure ()

/-- The honest strategy: the same message to every process, the bit held when
reports are due and the proposal the reports give when proposals are due. -/
def honest (n f : ℕ) : (arena n f).Profile :=
  fun i _ (past : History (Net n) Unit (Table n) Unit) =>
    PMF.pure (fun _ : Fin n =>
      message f (History.current past) i (History.current past).proposing)

def context (n f : ℕ) (inputs : Fin n → Bool) : OperationalContext (arena n f) where
  prior := PMF.pure inputs
  environments := {environment n f}
  environments_nonempty := ⟨environment n f, rfl⟩
  horizon := 8
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using
      (summable_zero : Summable (fun _ : (arena n f).Hist => (0 : ℝ)))

/-- One step under any profile. The messages are ones the strategies can send.
If reports were due they are recorded; if proposals were due they are counted
against some value of the coin. -/
theorem step_support (f : ℕ) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (h h' : (arena n f).Hist)
    (reached : h' ∈ ((arena n f).next θ σ (environment n f) h).support) :
    ∃ acts : Table n,
      (∀ j, acts j ∈ (σ j (θ j) h).support) ∧
        (((History.current h).proposing = false ∧
            History.current h' = afterReports (History.current h) acts) ∨
          ((History.current h).proposing = true ∧
            ∃ coin : Bool,
              History.current h' = afterProposals f (History.current h) acts coin)) := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, ha, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  have drawn : out ∈
      (stepLaw f (History.current h) a (History.current h).proposing).support := ho
  refine ⟨a, fun j => independent_support _ a ha j, ?_⟩
  rcases phase_cases (History.current h).proposing with idle | due
  · rw [idle] at drawn
    have settled : out ∈ (PMF.pure
        ((afterReports (History.current h) a, ([] : List Unit)))).support := drawn
    have landed : out = (afterReports (History.current h) a, []) :=
      (PMF.mem_support_pure_iff _ _).mp settled
    refine Or.inl ⟨idle, ?_⟩
    rw [landed] <;> rfl
  · rw [due] at drawn
    have mapped : out ∈ ((PMF.uniformOfFintype Bool).map
        (fun coin => (afterProposals f (History.current h) a coin, ([] : List Unit)))).support :=
      drawn
    obtain ⟨coin, _, landed⟩ := (PMF.mem_support_map_iff _ _ _).mp mapped
    refine Or.inr ⟨due, coin, ?_⟩
    rw [← landed] <;> rfl

/-- What a follower sends. -/
theorem follower_message (f : ℕ) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (i : Fin n) (follow : σ i = honest n f i) (h : (arena n f).Hist)
    (act : Fin n → Option Bool) (possible : act ∈ (σ i (θ i) h).support) (j : Fin n) :
    act j = message f (History.current h) i (History.current h).proposing := by
  rw [follow] at possible
  have own : act = fun _ : Fin n =>
      message f (History.current h) i (History.current h).proposing :=
    (PMF.mem_support_pure_iff _ _).mp possible
  exact congrFun own j

/-- One step when the processes of `H` follow. Either reports were due and each
of them reported the bit it holds, or proposals were due and each of them
proposed what the reports give it. -/
theorem follower_step (f : ℕ) (H : Finset (Fin n)) (θ : (arena n f).Types)
    (σ : (arena n f).Profile) (follow : ∀ i ∈ H, σ i = honest n f i)
    (h h' : (arena n f).Hist)
    (later : h' ∈ ((arena n f).next θ σ (environment n f) h).support) :
    ∃ acts : Table n,
      ((History.current h).proposing = false ∧
          (∀ i ∈ H, ∀ j, acts i j = some ((History.current h).held i)) ∧
            History.current h' = afterReports (History.current h) acts) ∨
        ((History.current h).proposing = true ∧
          Proposes f H (History.current h).reports acts ∧
            ∃ coin : Bool,
              History.current h' = afterProposals f (History.current h) acts coin) := by
  obtain ⟨acts, support, moved⟩ := step_support f θ σ h h' later
  have own : ∀ i ∈ H, ∀ j, acts i j =
      message f (History.current h) i (History.current h).proposing :=
    fun i member j =>
      follower_message f θ σ i (follow i member) h (acts i) (support i) j
  refine ⟨acts, ?_⟩
  rcases moved with ⟨idle, final⟩ | ⟨due, coin, final⟩
  · have reported : ∀ i ∈ H, ∀ j, acts i j = some ((History.current h).held i) := by
      intro i member j
      have sent := own i member j
      rw [idle] at sent
      exact sent
    exact Or.inl ⟨idle, reported, final⟩
  · have proposes : Proposes f H (History.current h).reports acts := by
      intro i member j
      have sent := own i member j
      rw [due] at sent
      exact sent
    exact Or.inr ⟨due, proposes, coin, final⟩

/-- What holds at every state when the processes of `H` follow. When proposals
are due, the reports on record are the bits those processes hold. And a bit
that any process has decided is the bit every process holds. -/
def Sound (H : Finset (Fin n)) (s : Net n) : Prop :=
  (s.proposing = true → Reports H s.held s.reports) ∧
    ∀ j v, s.decided j = some v → ∀ k, s.held k = v

/-- For any set of followers and any inputs, the record at the start satisfies the invariant. -/
theorem sound_opening (H : Finset (Fin n)) (inputs : Fin n → Bool) :
    Sound H (opening inputs) := by
  refine And.intro ?_ ?_
  · intro contra
    have clash : false = true := contra
    cases clash
  · intro j v chosen
    have clash : (none : Option Bool) = some v := chosen
    cases clash

/-- If the followers report the bits they hold, the same to every receiver, recording the reports
of a round preserves the invariant. -/
theorem sound_reports (H : Finset (Fin n)) (s : Net n) (acts : Table n)
    (own : ∀ i ∈ H, ∀ j, acts i j = some (s.held i)) (sound : Sound H s) :
    Sound H (afterReports s acts) := by
  obtain ⟨_, bound⟩ := sound
  refine And.intro ?_ ?_
  · intro _
    exact own
  · exact bound

/-- With all but at most `f` processes following and `n` more than three times `f`, if proposals
are due and the followers send the proposals their reports give them, counting the proposals
against any coin preserves the invariant. -/
theorem sound_proposals (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (s : Net n) (acts : Table n) (coin : Bool)
    (due : s.proposing = true) (own : Proposes f H s.reports acts) (sound : Sound H s) :
    Sound H (afterProposals f s acts coin) := by
  obtain ⟨reported, bound⟩ := sound
  have follow : Reports H s.held s.reports := reported due
  refine And.intro ?_ ?_
  · intro contra
    have clash : false = true := contra
    cases clash
  · intro j v chosen k
    show adopt f acts k coin = v
    have kept : keep (s.decided j) (majority f acts j) = some v := chosen
    rcases option_cases (s.decided j) with old | ⟨w, old⟩
    · rw [old] at kept
      have fresh : majority f acts j = some v := kept
      exact decision_binds f H few third s.held s.reports acts follow own j v fresh k coin
    · rw [old] at kept
      have same : some w = some v := kept
      have equal : w = v := Option.some.inj same
      have all : ∀ i ∈ H, s.held i = w := fun i _ => bound j w old i
      exact (unanimous_round f H few third s.held s.reports acts follow own w all k coin).2.trans
        equal

/-- The record is sound at every state any profile can reach in which the
processes of `H` follow. -/
theorem follower_sound (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) :
    ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support → Sound H (History.current h) := by
  intro t
  induction t with
  | zero =>
    intro h reached
    have began : h ∈ ((PMF.pure (opening θ)).map History.start).support := reached
    obtain ⟨s, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
    have origin : s = opening θ := (PMF.mem_support_pure_iff _ _).mp opened
    subst origin
    exact sound_opening H θ
  | succ t ih =>
    intro h reached
    have outer : h ∈ (((arena n f).run θ σ (environment n f) t).bind
        ((arena n f).next θ σ (environment n f))).support := reached
    obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
    obtain ⟨acts, moved⟩ := follower_step f H θ σ follow h0 h later
    rcases moved with ⟨_, own, final⟩ | ⟨due, proposes, coin, final⟩
    · rw [final]
      exact sound_reports H (History.current h0) acts own (ih h0 reached0)
    · rw [final]
      exact sound_proposals f H few third (History.current h0) acts coin due proposes
        (ih h0 reached0)

/-- The processes of `H` hold the bit `v`, and no other bit has been decided. -/
def Unanimous (H : Finset (Fin n)) (v : Bool) (s : Net n) : Prop :=
  (∀ i ∈ H, s.held i = v) ∧ ∀ j w, s.decided j = some w → w = v

/-- If every follower's input is the bit `v`, then at the start the followers hold `v` and no
other bit has been decided. -/
theorem unanimous_opening (H : Finset (Fin n)) (v : Bool) (inputs : Fin n → Bool)
    (same : ∀ i ∈ H, inputs i = v) : Unanimous H v (opening inputs) := by
  refine And.intro ?_ ?_
  · exact same
  · intro j w chosen
    have clash : (none : Option Bool) = some w := chosen
    cases clash

/-- Recording the reports of a round, whatever they are, preserves that the followers hold `v`
and no other bit has been decided. -/
theorem unanimous_reports (H : Finset (Fin n)) (v : Bool) (s : Net n) (acts : Table n)
    (unanimous : Unanimous H v s) : Unanimous H v (afterReports s acts) := by
  obtain ⟨holds, sole⟩ := unanimous
  refine And.intro ?_ ?_
  · exact holds
  · exact sole

/-- Proposals counted while the processes of `H` hold the same bit: they still
hold it, and every process has decided it. -/
theorem unanimous_proposals (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (v : Bool) (s : Net n) (acts : Table n) (coin : Bool)
    (due : s.proposing = true) (own : Proposes f H s.reports acts) (sound : Sound H s)
    (unanimous : Unanimous H v s) :
    Unanimous H v (afterProposals f s acts coin) ∧
      ∀ j, (afterProposals f s acts coin).decided j = some v := by
  obtain ⟨reported, _⟩ := sound
  obtain ⟨holds, sole⟩ := unanimous
  have follow : Reports H s.held s.reports := reported due
  have round : ∀ j, majority f acts j = some v ∧ adopt f acts j coin = v :=
    fun j => unanimous_round f H few third s.held s.reports acts follow own v holds j coin
  have record : ∀ j, keep (s.decided j) (majority f acts j) = some v := fun j =>
    (congrArg (keep (s.decided j)) (round j).1).trans
      (keep_decision (s.decided j) v (fun w old => sole j w old))
  have still : Unanimous H v (afterProposals f s acts coin) := by
    refine And.intro ?_ ?_
    · intro i _
      exact (round i).2
    · intro j w chosen
      have kept : keep (s.decided j) (majority f acts j) = some w := chosen
      exact Option.some.inj (kept.symm.trans (record j))
  exact And.intro still record

/-- If the record is sound and the processes of `H` hold the same bit, no other
bit has been decided. -/
theorem sound_unanimous (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (v : Bool) (s : Net n) (sound : Sound H s)
    (agreed : ∀ i ∈ H, s.held i = v) : Unanimous H v s := by
  obtain ⟨_, bound⟩ := sound
  have positive : 0 < H.card := by omega
  obtain ⟨witness, member⟩ := Finset.card_pos.mp positive
  refine And.intro ?_ ?_
  · exact agreed
  · intro j w chosen
    exact (bound j w chosen witness).symm.trans (agreed witness member)

/-- Reports and proposals alternate, whatever anyone does: proposals are due
exactly after an odd number of steps. -/
theorem phase_alternates (f : ℕ) (θ : (arena n f).Types) (σ : (arena n f).Profile) :
    ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
        ((History.current h).proposing = true ↔ t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro h reached
    have began : h ∈ ((PMF.pure (opening θ)).map History.start).support := reached
    obtain ⟨s, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
    have origin : s = opening θ := (PMF.mem_support_pure_iff _ _).mp opened
    subst origin
    refine Iff.intro (fun contra => ?_) (fun impossible => ?_)
    · have clash : false = true := contra
      cases clash
    · exact absurd impossible (by decide)
  | succ t ih =>
    intro h reached
    have outer : h ∈ (((arena n f).run θ σ (environment n f) t).bind
        ((arena n f).next θ σ (environment n f))).support := reached
    obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
    obtain ⟨acts, _, moved⟩ := step_support f θ σ h0 h later
    have before := ih h0 reached0
    rcases moved with ⟨idle, final⟩ | ⟨due, coin, final⟩
    · have even : ¬ t % 2 = 1 := by
        intro odd
        have clash : (History.current h0).proposing = true := before.mpr odd
        rw [idle] at clash
        cases clash
      rw [final]
      refine Iff.intro (fun _ => ?_) (fun _ => rfl)
      omega
    · have odd : t % 2 = 1 := before.mp due
      rw [final]
      refine Iff.intro (fun contra => ?_) (fun late => ?_)
      · have clash : false = true := contra
        cases clash
      · exact absurd late (by omega)

/-- If the processes of `H` start with the same bit, they hold it at every
reachable state, no other bit is decided, and from the second step on every
process has decided it. -/
theorem follower_unanimous (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (v : Bool) (inputs : ∀ i ∈ H, θ i = v) :
    ∀ (t : ℕ) (h : (arena n f).Hist),
      h ∈ ((arena n f).run θ σ (environment n f) t).support →
        Unanimous H v (History.current h) ∧
          (2 ≤ t → ∀ j, (History.current h).decided j = some v) := by
  intro t
  induction t with
  | zero =>
    intro h reached
    have began : h ∈ ((PMF.pure (opening θ)).map History.start).support := reached
    obtain ⟨s, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
    have origin : s = opening θ := (PMF.mem_support_pure_iff _ _).mp opened
    subst origin
    refine And.intro (unanimous_opening H v θ inputs) (fun impossible => ?_)
    exact absurd impossible (by decide)
  | succ t ih =>
    intro h reached
    have outer : h ∈ (((arena n f).run θ σ (environment n f) t).bind
        ((arena n f).next θ σ (environment n f))).support := reached
    obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
    have sound := follower_sound f H few third θ σ follow t h0 reached0
    obtain ⟨unanimous, settled⟩ := ih h0 reached0
    obtain ⟨acts, moved⟩ := follower_step f H θ σ follow h0 h later
    rcases moved with ⟨idle, _, final⟩ | ⟨due, proposes, coin, final⟩
    · rw [final]
      refine And.intro (unanimous_reports H v (History.current h0) acts unanimous)
        (fun late j => ?_)
      by_cases two : 2 ≤ t
      · exact settled two j
      · have odd : t % 2 = 1 := by omega
        have clash : (History.current h0).proposing = true :=
          (phase_alternates f θ σ t h0 reached0).mpr odd
        rw [idle] at clash
        cases clash
    · rw [final]
      obtain ⟨still, record⟩ := unanimous_proposals f H few third v (History.current h0) acts
        coin due proposes sound unanimous
      exact And.intro still (fun _ => record)

/-- Agreement. If the processes of `H` follow, no two processes decide
different bits, at any state any profile of the others can reach. -/
theorem arena_agreement (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support) (j j' : Fin n)
    (v v' : Bool) (one : (History.current h).decided j = some v)
    (other : (History.current h).decided j' = some v') : v = v' := by
  obtain ⟨_, bound⟩ := follower_sound f H few third θ σ follow t h reached
  exact (bound j v one j).symm.trans (bound j' v' other j)

/-- A decided bit is the bit every process holds. -/
theorem decision_held (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support) (j : Fin n) (v : Bool)
    (chosen : (History.current h).decided j = some v) (k : Fin n) :
    (History.current h).held k = v := by
  obtain ⟨_, bound⟩ := follower_sound f H few third θ σ follow t h reached
  exact bound j v chosen k

/-- Validity. If the processes of `H` follow and start with the same bit, no
other bit is ever decided, and from the end of the first round on every process
has decided it. -/
theorem arena_validity (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (v : Bool) (inputs : ∀ i ∈ H, θ i = v) (t : ℕ)
    (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support) :
    (∀ j w, (History.current h).decided j = some w → w = v) ∧
      (2 ≤ t → ∀ j, (History.current h).decided j = some v) := by
  obtain ⟨unanimous, settled⟩ :=
    follower_unanimous f H few third θ σ follow v inputs t h reached
  obtain ⟨_, sole⟩ := unanimous
  exact And.intro sole settled

/-- Once the processes of `H` hold the same bit they keep it, and the next
proposals make every process decide it. -/
theorem agreed_step (f : ℕ) (H : Finset (Fin n)) (few : n ≤ H.card + f)
    (third : 3 * f < n) (θ : (arena n f).Types) (σ : (arena n f).Profile)
    (follow : ∀ i ∈ H, σ i = honest n f i) (t : ℕ) (h : (arena n f).Hist)
    (reached : h ∈ ((arena n f).run θ σ (environment n f) t).support) (v : Bool)
    (agreed : ∀ i ∈ H, (History.current h).held i = v) (h' : (arena n f).Hist)
    (later : h' ∈ ((arena n f).next θ σ (environment n f) h).support) :
    (∀ i ∈ H, (History.current h').held i = v) ∧
      ((History.current h).proposing = true →
        ∀ j, (History.current h').decided j = some v) := by
  have sound := follower_sound f H few third θ σ follow t h reached
  have unanimous : Unanimous H v (History.current h) :=
    sound_unanimous f H few third v (History.current h) sound agreed
  obtain ⟨acts, moved⟩ := follower_step f H θ σ follow h h' later
  rcases moved with ⟨idle, _, final⟩ | ⟨due, proposes, coin, final⟩
  · rw [final]
    refine And.intro ?_ ?_
    · exact agreed
    · intro contra
      rw [idle] at contra
      cases contra
  · rw [final]
    obtain ⟨still, record⟩ := unanimous_proposals f H few third v (History.current h) acts
      coin due proposes sound unanimous
    obtain ⟨holds, _⟩ := still
    exact And.intro holds (fun _ => record)

end Play
end Dovetail.Consensus.Randomised
