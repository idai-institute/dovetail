import Dovetail.Examples.CommitRevealCertificate
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of the commit-and-reveal beacon.

The certificate is about a model: commitments hide and bind, one honest value
is uniform, and a withheld value forfeits the deposit. Here those are premises
about a deployment, each stated as a property of what is installed, and each
deployment-level conclusion names the premises it uses.

A deployment is over the group with three elements. It consists of the law of
the sum of the other participants' values and of what is installed for the
last revealer: the value it commits, which may depend on that sum only if
commitments leak; the value it can open, which may differ from what it
committed only if commitments do not bind; the deposit posted; and what is in
fact forfeited when it withholds.

* With a uniform sum and commitments that hide and bind, no withholding rule
  makes any event more than twice as likely as under a uniform source, and
  revealing gives a uniform output. The deposit is not needed.
* With the deposit forfeited as posted, revealing is at least as good as any
  rule for a last revealer whose values for the outputs differ by no more than
  the deposit. Nothing about the commitments or the other values is needed.

Three installations show that the premises are not redundant: with commitments
that leak, or that do not bind, the last revealer fixes the output without
withholding; with a deposit that is not collected, withholding pays.

Two further premises are about the rule that drops a withholder and runs the
round again: the round run again has a uniform output, and a participant that
withholds takes no part in it, so that it causes one rerun and no more.

* With those two, a uniform sum and commitments that hide and bind, no rule
  gives a set of outputs a probability above the bound for one rerun, and with
  nothing withheld the output is uniform.
* With the deposit forfeited as posted, no rule for withholding beats revealing
  when the deposit posted covers the amount by which the average value exceeds
  the value of any output.

Three more installations show that these premises are not redundant: a
withholder that is not dropped reaches the target more often than the bound
allows, a round run again whose output is known gives the target with
certainty, and with a deposit that is not collected rerunning pays.

The premises are obligations on a deployment. Nothing here shows that a
commitment scheme or a contract meets them. -/
namespace Dovetail.Examples.CommitReveal
open Verification
open scoped BigOperators
set_option maxRecDepth 16384

/-- What is installed for the last revealer. -/
structure Installation where
  /-- The value it commits, given the sum of the other values. -/
  committed : ZMod 3 → ZMod 3
  /-- The value it can open, given that sum and the value it committed. -/
  opened : ZMod 3 → ZMod 3 → ZMod 3
  /-- The deposit posted. -/
  posted : ℕ
  /-- What is forfeited when the value is withheld. -/
  forfeited : ℕ

namespace Installation

/-- The output at a sum of the other values, under a rule for withholding. -/
def emit (s : Installation) (rule : ZMod 3 → Bool) (h : ZMod 3) : ZMod 3 :=
  if rule h then h else h + s.opened h (s.committed h)

/-- The output when a withholder is dropped and the round run again. The rule
is applied to the output that revealing would give, and `fresh` is the output
of the round run again. -/
def rerunEmit (s : Installation) (rule : ZMod 3 → Bool) (h fresh : ZMod 3) : ZMod 3 :=
  if rule (s.emit (fun _ => false) h) then fresh else s.emit (fun _ => false) h

/-- The same when the withholder is not dropped and can withhold once more;
`last` is the output of the second round run again. -/
def rerunEmitTwice (s : Installation) (rule : ZMod 3 → Bool) (h fresh last : ZMod 3) :
    ZMod 3 :=
  if rule (s.emit (fun _ => false) h) then (if rule fresh then last else fresh)
  else s.emit (fun _ => false) h

end Installation

/-- The value one is committed before anything is seen and is the value opened;
a deposit of two is posted and forfeited. -/
def specified : Installation := ⟨fun _ => 1, fun _ c => c, 2, 2⟩

/-- Commitments leak: the last revealer commits the value that makes the output zero. -/
def leaky : Installation := ⟨fun h => -h, fun _ c => c, 2, 2⟩

/-- Commitments do not bind: the last revealer opens the value that makes the output zero. -/
def unbound : Installation := ⟨fun _ => 1, fun h _ => -h, 2, 2⟩

/-- The deposit is posted and not collected. -/
def unenforced : Installation := ⟨fun _ => 1, fun _ c => c, 2, 0⟩

/-- A deposit of one, half the prize of two, posted and forfeited. -/
def modest : Installation := ⟨fun _ => 1, fun _ c => c, 1, 1⟩

/-- On the installation whose commitments leak, the output when nothing is withheld is zero at
every sum of the other values. -/
theorem leaky_fixes : ∀ h : ZMod 3, leaky.emit (fun _ => false) h = 0 := by
  decide +kernel

/-- On the installation whose commitments do not bind, the output when nothing is withheld is
zero at every sum of the other values. -/
theorem unbound_fixes : ∀ h : ZMod 3, unbound.emit (fun _ => false) h = 0 := by
  decide +kernel

/-- Withhold when the output would miss the target zero. -/
def missRule : ZMod 3 → Bool := fun g => decide (g ≠ 0)

/-- With one rerun, withholding on a miss reaches the target in five of the
nine pairs of a sum and a fresh output. -/
theorem rerun_hits :
    (Finset.univ.filter
      (fun d : ZMod 3 × ZMod 3 => specified.rerunEmit missRule d.1 d.2 = 0)).card = 5 := by
  decide +kernel

/-- With two reruns it reaches the target in nineteen of twenty-seven. -/
theorem rerun_twice_hits :
    (Finset.univ.filter (fun d : ZMod 3 × ZMod 3 × ZMod 3 =>
      specified.rerunEmitTwice missRule d.1 d.2.1 d.2.2 = 0)).card = 19 := by
  decide +kernel

/-- With commitments that hide and bind, the installation emits the model's output. -/
theorem Installation.emit_eq (s : Installation) (x : ZMod 3)
    (hides : ∀ h, s.committed h = x) (binds : ∀ h c, s.opened h c = c)
    (rule : ZMod 3 → Bool) (h : ZMod 3) :
    s.emit rule h = Consensus.CommitReveal.output h x (rule h) := by
  show (if rule h then h else h + s.opened h (s.committed h)) =
    (bif rule h then h else h + x)
  rw [binds, hides]
  cases rule h <;> rfl

noncomputable section

/-- A deployment: the law of the sum of the other values, what is installed,
the law of the output of a round run again, and the number of reruns one
withholding participant can cause. -/
structure Platform where
  others : PMF (ZMod 3)
  installed : Installation
  again : PMF (ZMod 3)
  reruns : ℕ

/-- A uniform sum, the specified installation, a uniform output in a round run
again, and one rerun for a withholder. -/
def ideal : Platform :=
  ⟨PMF.uniformOfFintype (ZMod 3), specified, PMF.uniformOfFintype (ZMod 3), 1⟩

/-- The law of the output under a rule for withholding. -/
def Platform.output (p : Platform) (rule : ZMod 3 → Bool) : PMF (ZMod 3) :=
  p.others.map (p.installed.emit rule)

/-- Under the three premises on the values, the output of the platform has the
law of the model's output. -/
theorem Platform.output_eq (p : Platform)
    (uniform : p.others = PMF.uniformOfFintype (ZMod 3))
    (hides : ∀ h h', p.installed.committed h = p.installed.committed h')
    (binds : ∀ h c, p.installed.opened h c = c) (rule : ZMod 3 → Bool) :
    p.output rule = Consensus.CommitReveal.outputLaw (p.installed.committed 0) rule := by
  have same : p.installed.emit rule =
      fun h => Consensus.CommitReveal.output h (p.installed.committed 0) (rule h) :=
    funext (fun h => p.installed.emit_eq (p.installed.committed 0)
      (fun h' => hides h' 0) binds rule h)
  show p.others.map (p.installed.emit rule) = (PMF.uniformOfFintype (ZMod 3)).map
    (fun h => Consensus.CommitReveal.output h (p.installed.committed 0) (rule h))
  rw [uniform, same]

/-- The law of the output of a round run again when at most `k` further reruns
are possible. -/
def later (again : PMF (ZMod 3)) (rule : ℕ → ZMod 3 → Bool) : ℕ → PMF (ZMod 3)
  | 0 => again
  | k + 1 => again.bind (fun g => bif rule k g then later again rule k else PMF.pure g)

/-- The law of the output when the first round has the law `first` and at most
`k` reruns are possible. -/
def rerunFrom (first again : PMF (ZMod 3)) (rule : ℕ → ZMod 3 → Bool) : ℕ → PMF (ZMod 3)
  | 0 => first
  | k + 1 => first.bind (fun g => bif rule k g then later again rule k else PMF.pure g)

/-- When a round run again has a uniform output, the law of the output with at most `k` further
reruns is the model's rerun law, for every rule. -/
theorem later_uniform (rule : ℕ → ZMod 3 → Bool) (k : ℕ) :
    later (PMF.uniformOfFintype (ZMod 3)) rule k =
      Consensus.CommitReveal.rerunLaw rule k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (PMF.uniformOfFintype (ZMod 3)).bind
        (fun g => bif rule k g then later (PMF.uniformOfFintype (ZMod 3)) rule k
          else PMF.pure g) =
      (PMF.uniformOfFintype (ZMod 3)).bind
        (fun g => bif rule k g then Consensus.CommitReveal.rerunLaw rule k else PMF.pure g)
    rw [ih]

/-- When the first round and every round run again have a uniform output, the law of the output
with at most `k` reruns is the model's rerun law, for every rule. -/
theorem rerunFrom_uniform (rule : ℕ → ZMod 3 → Bool) (k : ℕ) :
    rerunFrom (PMF.uniformOfFintype (ZMod 3)) (PMF.uniformOfFintype (ZMod 3)) rule k =
      Consensus.CommitReveal.rerunLaw rule k := by
  cases k with
  | zero => rfl
  | succ k =>
    show (PMF.uniformOfFintype (ZMod 3)).bind
        (fun g => bif rule k g then later (PMF.uniformOfFintype (ZMod 3)) rule k
          else PMF.pure g) =
      (PMF.uniformOfFintype (ZMod 3)).bind
        (fun g => bif rule k g then Consensus.CommitReveal.rerunLaw rule k else PMF.pure g)
    rw [later_uniform]

/-- The law of the platform's output when a withholder is dropped and the round
run again. The rule is applied to the output that revealing would give. -/
def Platform.rerunOutput (p : Platform) (rule : ℕ → ZMod 3 → Bool) : PMF (ZMod 3) :=
  rerunFrom (p.output (fun _ => false)) p.again rule p.reruns

/-- Under the premises on the values and a uniform output in a round run again,
the platform's output has the law of the model with the platform's number of
reruns. -/
theorem Platform.rerunOutput_eq (p : Platform)
    (uniform : p.others = PMF.uniformOfFintype (ZMod 3))
    (hides : ∀ h h', p.installed.committed h = p.installed.committed h')
    (binds : ∀ h c, p.installed.opened h c = c)
    (fresh : p.again = PMF.uniformOfFintype (ZMod 3)) (rule : ℕ → ZMod 3 → Bool) :
    p.rerunOutput rule = Consensus.CommitReveal.rerunLaw rule p.reruns := by
  have first : p.output (fun _ => false) = PMF.uniformOfFintype (ZMod 3) := by
    rw [p.output_eq uniform hides binds (fun _ => false)]
    exact Consensus.CommitReveal.reveal_law _
  show rerunFrom (p.output (fun _ => false)) p.again rule p.reruns =
    Consensus.CommitReveal.rerunLaw rule p.reruns
  rw [first, fresh]
  exact rerunFrom_uniform rule p.reruns

/-- The withholder is not dropped: it can cause a second rerun. -/
def undropped : Platform :=
  ⟨PMF.uniformOfFintype (ZMod 3), specified, PMF.uniformOfFintype (ZMod 3), 2⟩

/-- The output of a round run again is known in advance to be zero. -/
def stale : Platform := ⟨PMF.uniformOfFintype (ZMod 3), specified, PMF.pure 0, 1⟩

/-- A withholder that is not dropped reaches the target with probability
nineteen in twenty-seven, above the five in nine that one rerun allows. -/
theorem undropped_reaches :
    (undropped.rerunOutput
      (Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3))) 0).toReal = 19 / 27 := by
  have size : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have cube : ((1 : ℝ) - 3⁻¹) ^ (2 + 1) = 8 / 27 := by norm_num
  have miss := Consensus.CommitReveal.rerunLaw_retry_miss ({0} : Finset (ZMod 3)) 2
  rw [Finset.sum_singleton, Consensus.CommitReveal.density_singleton, size, cube] at miss
  rw [undropped.rerunOutput_eq rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl]
  show (Consensus.CommitReveal.rerunLaw
    (Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3))) 2 0).toReal = 19 / 27
  linarith [miss]

/-- When the output of a round run again is known to be the target, withholding
on a miss gives the target with certainty. -/
theorem stale_fixes :
    stale.rerunOutput (Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3))) =
      PMF.pure 0 := by
  have each : (fun g : ZMod 3 =>
      bif Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3)) 0 g then
        (PMF.pure 0 : PMF (ZMod 3)) else PMF.pure g) = fun _ => PMF.pure 0 := by
    funext g
    show (bif Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3)) 0 g then
      (PMF.pure 0 : PMF (ZMod 3)) else PMF.pure g) = PMF.pure 0
    by_cases same : g = 0
    · rw [same]
      cases Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3)) 0 0 <;> rfl
    · have decision :
          Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3)) 0 g = true :=
        decide_eq_true (fun member => same (Finset.mem_singleton.mp member))
      rw [decision] <;> rfl
  show (stale.output (fun _ => false)).bind (fun g : ZMod 3 =>
      bif Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3)) 0 g then
        (PMF.pure 0 : PMF (ZMod 3)) else PMF.pure g) = PMF.pure 0
  rw [each]
  exact PMF.bind_const _ _

/-- With a deposit that is not collected, rerunning on a miss pays for a prize
of two. -/
theorem unenforced_rerun_pays :
    Consensus.CommitReveal.restartValue (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
        (unenforced.forfeited : ℝ) (fun _ => false) 1 <
      Consensus.CommitReveal.restartValue (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
        (unenforced.forfeited : ℝ) (Consensus.CommitReveal.retry 0) 1 := by
  have size : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  refine Consensus.CommitReveal.restart_pays 2 (unenforced.forfeited : ℝ) (0 : ZMod 3) ?_ ?_
  · simp [ZMod.card]
  · show ((0 : ℕ) : ℝ) < (Fintype.card (ZMod 3) : ℝ)⁻¹ * 2
    rw [size]
    norm_num

/-- A deposit of one for a prize of two. When a withheld value is left out,
withholding pays. When the withholder is dropped and the round run again, no
rule for withholding does better than revealing, with any number of reruns. -/
theorem modest_deposit :
    (∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (modest.forfeited : ℝ) 1 (fun _ => false) h <
        ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (modest.forfeited : ℝ) 1 (Consensus.CommitReveal.greedy 0) h) ∧
      ∀ (rule : ℕ → ZMod 3 → Bool) (k : ℕ),
        Consensus.CommitReveal.rerunValue (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
            (modest.forfeited : ℝ) rule k ≤
          Consensus.CommitReveal.average (Consensus.CommitReveal.prize 2 (0 : ZMod 3)) := by
  have size : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  refine ⟨?_, fun rule k => ?_⟩
  · exact Consensus.CommitReveal.withholding_pays 2 (modest.forfeited : ℝ)
      (x := (1 : ZMod 3)) (by decide +kernel) 0 (by
        show ((1 : ℕ) : ℝ) < 2
        norm_num)
  · refine Consensus.CommitReveal.rerun_reveal_best _ _ (fun g => ?_) rule k
    refine Consensus.CommitReveal.prize_restart_covered (by norm_num) ?_ 0 g
    show (Fintype.card (ZMod 3) : ℝ)⁻¹ * 2 ≤ ((1 : ℕ) : ℝ)
    rw [size]
    norm_num

/-- With a deposit that is not collected, withholding pays for a prize of two. -/
theorem unenforced_pays :
    ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
        (unenforced.forfeited : ℝ) 1 (fun _ => false) h <
      ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
        (unenforced.forfeited : ℝ) 1 (Consensus.CommitReveal.greedy 0) h :=
  Consensus.CommitReveal.withholding_pays 2 (unenforced.forfeited : ℝ) (x := (1 : ZMod 3))
    (by decide +kernel) 0 (by
      show ((0 : ℕ) : ℝ) < 2
      norm_num)

def premises : List (Premise Platform) := [
  ⟨"others/sum-of-the-other-values-uniform",
    "The sum of the other participants' values is uniform. One honest participant whose value is uniform and independent of the rest is the intended means; how values are generated is not modelled.",
    fun p => p.others = PMF.uniformOfFintype (ZMod 3)⟩,
  ⟨"commitment/hiding",
    "The value the last revealer commits does not depend on the other values. This is the hiding of the other commitments; no commitment scheme is modelled and no computational claim is made.",
    fun p => ∀ h h', p.installed.committed h = p.installed.committed h'⟩,
  ⟨"commitment/binding",
    "The value the last revealer can open is the value it committed. This is the binding of its own commitment.",
    fun p => ∀ h c, p.installed.opened h c = c⟩,
  ⟨"deposit/forfeited-as-posted",
    "A last revealer that withholds forfeits exactly the deposit posted. That the deposit is collected is an obligation on the surrounding system.",
    fun p => p.installed.forfeited = p.installed.posted⟩,
  ⟨"rerun/fresh-values-in-a-round-run-again",
    "The output of a round run again is uniform: the remaining participants commit fresh values and one honest value among them is uniform. How values are generated is not modelled.",
    fun p => p.again = PMF.uniformOfFintype (ZMod 3)⟩,
  ⟨"rerun/withholder-is-dropped",
    "A participant that withholds takes no part in the round run again, so it can cause one rerun and no more. That it is identified and excluded is an obligation on the surrounding system.",
    fun p => p.reruns = 1⟩]

def biasArgument : Argument Platform premises where
  name := "deployment/no-withholding-rule-more-than-doubles-any-event"
  description := "Under every rule for withholding, every event on the output is at most twice as likely as under a uniform source. The deposit is not needed."
  dependencies := ["others/sum-of-the-other-values-uniform", "commitment/hiding",
    "commitment/binding"]
  known := by simp [premises]
  conclusion p := ∀ (rule : ZMod 3 → Bool) (B : Set (ZMod 3)),
    (p.output rule).toOuterMeasure B ≤ 2 * (PMF.uniformOfFintype (ZMod 3)).toOuterMeasure B
  proof p evidence := by
    have uniform : p.others = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have hides : ∀ h h', p.installed.committed h = p.installed.committed h' :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have binds : ∀ h c, p.installed.opened h c = c :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    intro rule B
    rw [p.output_eq uniform hides binds rule]
    exact Consensus.CommitReveal.event_at_most_doubles _ rule B

def uniformArgument : Argument Platform premises where
  name := "deployment/revealing-gives-a-uniform-output"
  description := "When the last revealer always reveals, the output is uniform. The deposit is not needed."
  dependencies := ["others/sum-of-the-other-values-uniform", "commitment/hiding",
    "commitment/binding"]
  known := by simp [premises]
  conclusion p := p.output (fun _ => false) = PMF.uniformOfFintype (ZMod 3)
  proof p evidence := by
    have uniform : p.others = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have hides : ∀ h h', p.installed.committed h = p.installed.committed h' :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have binds : ∀ h c, p.installed.opened h c = c :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    rw [p.output_eq uniform hides binds (fun _ => false)]
    exact Consensus.CommitReveal.reveal_law _

def incentiveArgument : Argument Platform premises where
  name := "deployment/revealing-is-best-when-the-posted-deposit-covers-the-stake"
  description := "For a last revealer whose values for the outputs differ by no more than the deposit posted, revealing is at least as good as any rule for withholding, at every sum of the other values. Nothing about the commitments or the other values is needed."
  dependencies := ["deposit/forfeited-as-posted"]
  known := by simp [premises]
  conclusion p := ∀ (u : ZMod 3 → ℝ), (∀ g g', u g - u g' ≤ (p.installed.posted : ℝ)) →
    ∀ (x : ZMod 3) (rule : ZMod 3 → Bool) (h : ZMod 3),
      Consensus.CommitReveal.payoff u (p.installed.forfeited : ℝ) x rule h ≤
        Consensus.CommitReveal.payoff u (p.installed.forfeited : ℝ) x (fun _ => false) h
  proof p evidence := by
    have enforced : p.installed.forfeited = p.installed.posted :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    intro u bounded x rule h
    rw [enforced]
    exact Consensus.CommitReveal.reveal_dominates u _ bounded x rule h

def rerunBiasArgument : Argument Platform premises where
  name := "deployment/one-rerun-bounds-the-probability-of-every-set-of-outputs"
  description := "When a withholder is dropped and the round run again, no rule for withholding gives a set of outputs a probability above one less the square of the share of the outputs outside it. The deposit is not needed."
  dependencies := ["others/sum-of-the-other-values-uniform", "commitment/hiding",
    "commitment/binding", "rerun/fresh-values-in-a-round-run-again",
    "rerun/withholder-is-dropped"]
  known := by simp [premises]
  conclusion p := ∀ (rule : ℕ → ZMod 3 → Bool) (W : Finset (ZMod 3)),
    ∑ g ∈ W, (p.rerunOutput rule g).toReal ≤
      1 - (1 - Consensus.CommitReveal.density W) ^ 2
  proof p evidence := by
    have uniform : p.others = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have hides : ∀ h h', p.installed.committed h = p.installed.committed h' :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have binds : ∀ h c, p.installed.opened h c = c :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have fresh : p.again = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    have dropped : p.reruns = 1 :=
      evidence (premises[5]) (by simp [premises]) (by simp [premises])
    intro rule W
    have bound := Consensus.CommitReveal.rerunLaw_event_le W rule 1
    have same : (1 - Consensus.CommitReveal.density W) ^ (1 + 1) =
        (1 - Consensus.CommitReveal.density W) ^ 2 := by
      norm_num
    rw [same] at bound
    rw [p.rerunOutput_eq uniform hides binds fresh rule, dropped]
    exact bound

def rerunQuietArgument : Argument Platform premises where
  name := "deployment/with-nothing-withheld-the-rerun-beacon-is-uniform"
  description := "When a withholder would be dropped and the round run again, and nothing is withheld, the output is uniform, whatever number of reruns a withholder could cause. The deposit is not needed."
  dependencies := ["others/sum-of-the-other-values-uniform", "commitment/hiding",
    "commitment/binding", "rerun/fresh-values-in-a-round-run-again"]
  known := by simp [premises]
  conclusion p := p.rerunOutput (fun _ _ => false) = PMF.uniformOfFintype (ZMod 3)
  proof p evidence := by
    have uniform : p.others = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have hides : ∀ h h', p.installed.committed h = p.installed.committed h' :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have binds : ∀ h c, p.installed.opened h c = c :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    have fresh : p.again = PMF.uniformOfFintype (ZMod 3) :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    rw [p.rerunOutput_eq uniform hides binds fresh (fun _ _ => false)]
    exact Consensus.CommitReveal.rerunLaw_never p.reruns

def rerunIncentiveArgument : Argument Platform premises where
  name := "deployment/no-rerun-pays-when-the-posted-deposit-covers-the-average-gain"
  description := "When a withholder is dropped and the round run again, for a last revealer whose average value for the outputs exceeds its value for any output by no more than the deposit posted, no rule for withholding does better than revealing, with any number of reruns. Nothing about the commitments, the other values or the round run again is needed."
  dependencies := ["deposit/forfeited-as-posted"]
  known := by simp [premises]
  conclusion p := ∀ (u : ZMod 3 → ℝ),
    (∀ g, Consensus.CommitReveal.average u - u g ≤ (p.installed.posted : ℝ)) →
    ∀ (rule : ℕ → ZMod 3 → Bool) (k : ℕ),
      Consensus.CommitReveal.rerunValue u (p.installed.forfeited : ℝ) rule k ≤
        Consensus.CommitReveal.average u
  proof p evidence := by
    have enforced : p.installed.forfeited = p.installed.posted :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    intro u covered rule k
    rw [enforced]
    exact Consensus.CommitReveal.rerun_reveal_best u _ covered rule k

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/commitments-that-leak-fix-the-output",
      "On an installation whose last revealer commits a value that depends on the other values, the output is zero at every sum, with nothing withheld. The hiding premise is not redundant.",
      ∀ h : ZMod 3, leaky.emit (fun _ => false) h = 0, leaky_fixes⟩,
    ⟨"boundary/commitments-that-do-not-bind-fix-the-output",
      "On an installation whose last revealer can open a value other than the one it committed, the output is zero at every sum, with nothing withheld. The binding premise is not redundant.",
      ∀ h : ZMod 3, unbound.emit (fun _ => false) h = 0, unbound_fixes⟩,
    ⟨"boundary/uncollected-deposit-makes-withholding-pay",
      "On an installation whose deposit is posted and not collected, withholding when the sum already is the target is strictly better in total than revealing, for a prize of two. The deposit premise is not redundant.",
      ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (unenforced.forfeited : ℝ) 1 (fun _ => false) h <
        ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (unenforced.forfeited : ℝ) 1 (Consensus.CommitReveal.greedy 0) h,
      unenforced_pays⟩,
    ⟨"boundary/a-withholder-that-is-not-dropped-exceeds-the-bound-for-one-rerun",
      "On a deployment where a withholder is not dropped and can cause a second rerun, withholding on every miss reaches the target with probability nineteen in twenty-seven, above the five in nine that one rerun allows. The premise that the withholder is dropped is not redundant.",
      (undropped.rerunOutput
        (Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3))) 0).toReal = 19 / 27,
      undropped_reaches⟩,
    ⟨"boundary/a-round-run-again-with-a-known-output-gives-the-target-with-certainty",
      "On a deployment where the output of a round run again is known in advance to be the target, withholding on every miss gives the target with certainty. The premise that the round run again is fresh is not redundant.",
      stale.rerunOutput (Consensus.CommitReveal.retryRule ({0} : Finset (ZMod 3))) =
        PMF.pure 0,
      stale_fixes⟩,
    ⟨"boundary/uncollected-deposit-makes-rerunning-pay",
      "On an installation whose deposit is posted and not collected, withholding on every miss with one rerun is strictly better than never withholding, for a prize of two. The deposit premise is not redundant under the rerun rule either.",
      Consensus.CommitReveal.restartValue (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (unenforced.forfeited : ℝ) (fun _ => false) 1 <
        Consensus.CommitReveal.restartValue (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
          (unenforced.forfeited : ℝ) (Consensus.CommitReveal.retry 0) 1,
      unenforced_rerun_pays⟩,
    ⟨"instance/a-deposit-of-half-the-prize-deters-rerunning-and-not-leaving-out",
      "On an installation whose deposit of one is posted and forfeited, for a prize of two: when a withheld value is left out, withholding when the sum already is the target is strictly better in total than revealing; when the withholder is dropped and the round run again, no rule for withholding does better than revealing, with any number of reruns. The rerun rule needs the smaller deposit.",
      (∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
            (modest.forfeited : ℝ) 1 (fun _ => false) h <
          ∑ h, Consensus.CommitReveal.payoff (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
            (modest.forfeited : ℝ) 1 (Consensus.CommitReveal.greedy 0) h) ∧
        ∀ (rule : ℕ → ZMod 3 → Bool) (k : ℕ),
          Consensus.CommitReveal.rerunValue (Consensus.CommitReveal.prize 2 (0 : ZMod 3))
              (modest.forfeited : ℝ) rule k ≤
            Consensus.CommitReveal.average (Consensus.CommitReveal.prize 2 (0 : ZMod 3)),
      modest_deposit⟩]
  arguments := [biasArgument, uniformArgument, incentiveArgument, rerunBiasArgument,
    rerunQuietArgument, rerunIncentiveArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · rfl
    · rfl
    · rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def commitmentPackage : AssumptionPackage premises :=
  ⟨"sound-commitments",
    "Commitments hide and bind: the last revealer commits before it can see the other values and opens what it committed. Nothing is assumed about how the values are drawn or about the deposit.",
    ["commitment/hiding", "commitment/binding"], by decide, by simp [premises]⟩

def entropyPackage : AssumptionPackage premises :=
  ⟨"honest-entropy", "The sum of the other participants' values is uniform.",
    ["others/sum-of-the-other-values-uniform"], by decide, by simp [premises]⟩

def depositPackage : AssumptionPackage premises :=
  ⟨"enforced-deposit", "A last revealer that withholds forfeits the deposit posted.",
    ["deposit/forfeited-as-posted"], by decide, by simp [premises]⟩

def rerunPackage : AssumptionPackage premises :=
  ⟨"dropped-withholder",
    "A participant that withholds takes no part in the round run again, and that round has a uniform output.",
    ["rerun/withholder-is-dropped", "rerun/fresh-values-in-a-round-run-again"], by decide,
    by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [commitmentPackage, entropyPackage, depositPackage, rerunPackage], by decide⟩

end
end Dovetail.Examples.CommitReveal
